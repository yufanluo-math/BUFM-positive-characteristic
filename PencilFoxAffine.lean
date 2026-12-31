import PencilFoxRegular

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 2800
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PoleProof.Fox
universe u v w
open scoped Classical
open Function Finset Matrix PadicInt
variable {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R]
    {σ : G →* G}
variable {X : Type w} [Group X] [TopologicalSpace X] {J : Type u} [Fintype J]
    {τ : J → X}

def Free (τ : J → X) : Prop :=
  ∀ (D : Type u) [Group D] [Finite D] (d : J → D),
    ∃! (ψ : X →* D), IsLocallyConstant ψ ∧ ∀ i, ψ (τ i) = d i

variable {M : Type v} [AddCommGroup M]

structure Action (G : Type u) [Group G] (M : Type v) [AddCommGroup M] where
  run : M → G → M
  unital : ∀ x, run x 1 = x
  assoc : ∀ x g h, run (run x g) h = run x (g*h)
  add : ∀ x y g, run (x+y) g = run x g + run y g

namespace Action
variable (α : Action G M)

theorem zero (g : G) : α.run 0 g = 0 := by
  have h := α.add 0 0 g
  rw [zero_add] at h
  exact (add_left_cancel (show α.run 0 g + α.run 0 g = α.run 0 g + 0 from
    h.symm.trans (add_zero _).symm))

theorem neg (x : M) (g : G) : α.run (-x) g = -α.run x g :=
  eq_neg_of_add_eq_zero_left (by rw [←α.add,neg_add_cancel,α.zero])

structure Affine (α : Action G M) where
  first : G
  offset : M

namespace Affine
instance [Finite M] : Finite (Affine α) :=
  Finite.of_injective (fun u => (u.first,u.offset))
    (by rintro ⟨x,y⟩ ⟨a,b⟩ h; simp at h; simp [h])

instance : Mul (Affine α) where
  mul x y := ⟨x.first*y.first,α.run x.offset y.first + y.offset⟩
instance : One (Affine α) where
  one := ⟨1,0⟩
instance : Inv (Affine α) where
  inv x := ⟨x.first⁻¹,-α.run x.offset x.first⁻¹⟩
@[ext] theorem ext {x y : Affine α} (h : x.first = y.first) (h' : x.offset = y.offset) : x = y :=
  by cases x; cases y; congr
@[simp] theorem mul_f (x y : Affine α) : (x*y).first = x.first*y.first := rfl
@[simp] theorem mul_o (x y : Affine α) : (x*y).offset = α.run x.offset y.first + y.offset := rfl
@[simp] theorem one_f : (1:Affine α).first = 1 := rfl
@[simp] theorem one_o : (1:Affine α).offset = 0 := rfl
@[simp] theorem inv_f (x : Affine α) : (x⁻¹).first = x.first⁻¹ := rfl
@[simp] theorem inv_o (x : Affine α) : (x⁻¹).offset = -α.run x.offset x.first⁻¹ := rfl
instance : Group (Affine α) where
  one_mul := by rintro ⟨x,y⟩; apply ext <;> simp [α.zero]
  mul_one := by rintro ⟨x,y⟩; apply ext <;> simp [α.unital]
  mul_assoc := by
    rintro ⟨x,y⟩ ⟨a,b⟩ ⟨r,t⟩
    apply ext <;> simp [α.add,α.assoc,mul_assoc,add_assoc]
  inv_mul_cancel := by rintro ⟨x,y⟩; apply ext <;> simp [α.neg, α.assoc, α.unital]

def linear : Affine α →* G where
  toFun := first
  map_one' := rfl
  map_mul' _ _ := rfl

end Affine
end Action


end BUFM.PoleProof.Fox
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 2800
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PoleProof.Fox
universe u v w
open scoped Classical
open Function Finset Matrix PadicInt
variable {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R]
    {σ : G →* G}
variable {X : Type w} [Group X] [TopologicalSpace X] {J : Type u} [Fintype J]
    {τ : J → X}

variable {M : Type u} [AddCommGroup M]
    (A : Action G M) (π : X →* G) (a : J → M)

structure Derivation (τ : J → X) (A : Action G M) (π : X →* G) (a : J → M)
    (f : X → M) : Prop where
  locally : IsLocallyConstant f
  slope : ∀ x y, f (x*y) = A.run (f x) (π y) + f y
  initial : ∀ i, f (τ i) = a i

variable [Finite M]

theorem deriv_unique (F : Free τ) (hπ : IsLocallyConstant π) :
    ∃! f, Derivation τ A π a f := by
  let d (i : J) : A.Affine := ⟨π (τ i),a i⟩
  obtain ⟨μ,⟨hμ,e⟩,hu⟩ := F A.Affine d
  have hf (x) : (μ x).first = π x := by
    have h := (F G (π ∘ τ)).unique (y₁ := (Action.Affine.linear A).comp μ)
      (y₂ := π) ⟨hμ.comp Action.Affine.first,fun i => congrArg Action.Affine.first (e i)⟩
        ⟨hπ,fun _ => rfl⟩
    exact DFunLike.congr_fun h x
  refine ⟨fun x => (μ x).offset,
    ⟨hμ.comp Action.Affine.offset,?_,fun i => congrArg Action.Affine.offset (e i)⟩,?_⟩
  · intro x y
    rw [map_mul,Action.Affine.mul_o,hf]
  intro g hg
  have hg₀ : g 1 = 0 := by
    have h := hg.slope 1 1
    rw [mul_one,map_one,A.unital] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  let θ : X →* A.Affine := {
    toFun := fun x => ⟨π x,g x⟩
    map_one' := by apply Action.Affine.ext <;> simp [hg₀]
    map_mul' := by intro x y; apply Action.Affine.ext <;> simp [hg.slope] }
  have hθ : IsLocallyConstant θ :=
    (hπ.prodMk hg.locally).comp (fun x => (⟨x.1,x.2⟩:A.Affine))
  have ht := hu θ ⟨hθ,fun i => Action.Affine.ext A rfl (hg.initial i)⟩
  exact funext fun x => congrArg Action.Affine.offset (DFunLike.congr_fun ht x)


end BUFM.PoleProof.Fox
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 2800
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PoleProof.Fox
universe u v w
open scoped Classical
open Function Finset Matrix PadicInt
variable {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R]
    {σ : G →* G}
variable {X : Type w} [Group X] [TopologicalSpace X] {J : Type u} [Fintype J]
    {τ : J → X}

variable (F : Free τ) {π : X →* G} (hπ : IsLocallyConstant π)

def shift (G : Type u) [Group G] (R : Type v) [CommRing R] : Action G (G → R) where
  run a g k := a (k*g⁻¹)
  unital a := by simp
  assoc a g h := by funext k; simp [_root_.mul_inv_rev,mul_assoc]
  add x y g := rfl

def basis (R : Type v) [CommRing R] (i j : J) (g : G) : R :=
  if i=j ∧ g=1 then 1 else 0

def atLevel (p : ℕ) [Fact p.Prime] (n : ℕ) (i : J) : X → G → ZMod (p^n) :=
  (deriv_unique (shift G (ZMod (p^n))) π (basis _ i) F hπ).choose

theorem level (n : ℕ) (i : J) :
    Derivation τ (shift G (ZMod (p^n))) π (basis _ i) (atLevel F hπ p n i) :=
  (deriv_unique (shift G (ZMod (p^n))) π (basis _ i) F hπ).choose_spec.1

theorem lower (i : J) (a b : ℕ) (h : a≤b) (x : X) (g : G) :
    (atLevel F hπ p b i x g).cast = atLevel F hπ p a i x g := by
  let φ := ZMod.castHom (pow_dvd_pow p h) (ZMod (p^a))
  let u := fun x => φ ∘ atLevel F hπ p b i x
  have he := level (p:=p) F hπ b i
  have hu : Derivation τ (shift G (ZMod (p^a))) π (basis _ i) u := by
    refine ⟨he.locally.comp (fun y => φ ∘ y),?_,?_⟩
    · intro y z
      funext g
      simp only [u,Function.comp_apply,he.slope,Pi.add_apply,map_add]
      rfl
    · intro j
      funext g
      simp only [u,Function.comp_apply,he.initial,basis,apply_ite φ,map_one,map_zero]
  have hm := (deriv_unique _ _ _ F hπ).unique hu (level F hπ a i)
  exact congrFun (congrFun hm x) g


end BUFM.PoleProof.Fox
end

#print axioms BUFM.PoleProof.Fox.lower
