import DyadTorus
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.GroupTheory.Transfer
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse


-- DyadDickson
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}
open Matrix
variable {k : Type v} [Field k] [CharP k 2]
    {X Y Z : M₂ k}
namespace BasisPair
variable {ρ : Rep G k} (p : BasisPair ρ) [Finite G]

def slope (ρ : Rep G k) (g : G) : Option k :=
  if ρ.a g 1 0 = 0 then none else some (ρ.a g 0 0 / ρ.a g 1 0)

theorem slope_fixed (g : G) {n : G} (hn : n ∈ (cen p.x).normalizer) :
    slope ρ (g*n) = slope ρ g := by
  obtain ⟨nz,_⟩ := p.diag_scale hn
  simp only [slope,map_mul,mul_apply,Fin.sum_univ_two,p.norm_iff.mp hn,
    mul_zero,add_zero,mul_eq_zero,nz,or_false,mul_div_mul_right _ _ nz]

theorem reps (i : Option p.field) :
    ∃ g, slope ρ g = i.map Subtype.val := by
  cases i with
  | none => exact ⟨1,by simp [slope]⟩
  | some a =>
    obtain ⟨g,hg⟩ := (show upper ρ a from a.property)
    obtain ⟨j,z,hz,hj⟩ := p.anti_exists
    refine ⟨g*j,?_⟩
    simp [slope,map_mul,hg,hj,U,J,mul_apply,Fin.sum_univ_two,hz]

theorem dickson [Finite k] (h : 4 ≤ Nat.card p.field) : p.b ∈ p.field := by
  let N := (cen p.x).normalizer
  choose r hr using p.reps
  let f : Option p.field × N → G := fun a ↦ r a.1*a.2.val
  have im (i n) : slope ρ (f (i,n)) = i.map Subtype.val :=
    (p.slope_fixed _ n.property).trans (hr i)
  have hi : Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    obtain rfl : i=j := Option.map_injective Subtype.val_injective
      ((im i a).symm.trans ((congrArg _ e).trans (im j b)))
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  have d : Nat.card (Option p.field × N) =
      (Nat.card p.field+1)*(Nat.card p.field*(Nat.card p.field-1)) := by
    letI := Fintype.ofFinite p.field
    have e : Nat.card (Option p.field)=Nat.card p.field+1 := by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]
    rw [Nat.card_prod,e,← p.norm_size]
  have big : 2*(Nat.card p.field*(Nat.card p.field-1)) < Nat.card G := by
    apply lt_of_lt_of_le _ (Nat.card_le_card_of_injective _ hi)
    rw [d]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨g,hg,cg,ng⟩ := p.split_exists h
  have ord := exact_order ρ.transitive h p.first_ne (ρ.regular hg)
    (ρ.reg_out p.first_squared p.first_ne hg) p.cen_size p.norm_size cg ng big
    (ρ.residual p.first_squared)
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,d.trans ord.symm⟩).2
  obtain ⟨⟨i,n⟩,e⟩ := surj p.y
  have b := im i n
  rw [e] at b
  cases i with
  | none => simp [slope,p.second,V,p.ne] at b
  | some t =>
    have u : p.b⁻¹=t.val := by simpa [slope,p.second,V,p.ne] using b
    simpa only [← u,inv_inv] using p.field.inv_mem t.property

#print axioms dickson
end BasisPair

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadFrame
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]


def shear (x : E) (f : Dual k E) (a : k) : Module.End k E :=
  1 + a • f.smulRight x

theorem shear_apply (x : E) (f : Dual k E) (a : k) (z : E) :
    shear x f a z = z + (a*f z) • x := by
  rw [shear,LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_smul]

structure Frame (I : Type w) (k : Type v) (E : Type u) [Field k] [AddCommGroup E] [Module k E] where
  push : (I → k) →ₗ[k] E
  pull : E →ₗ[k] (I → k)
  split : ∀ a, pull (push a) = a

namespace Frame
variable (P : Frame I k E)

abbrev Mat (I : Type w) (k : Type v) [Field k] [Fintype I] [DecidableEq I] :=
  Matrix.SpecialLinearGroup I k

def lift (X : Matrix I I k) : Module.End k E :=
  1 + P.push.comp ((toLin' X - 1).comp P.pull)

theorem lift_apply (X : Matrix I I k) (z : E) :
    P.lift X z = z + P.push (X *ᵥ P.pull z - P.pull z) := rfl

@[simp] theorem lift_one : P.lift 1 = 1 := by
  apply LinearMap.ext
  intro z
  rw [lift_apply,one_mulVec,sub_self,map_zero,add_zero]
  rfl

theorem lift_mul (X Y : Matrix I I k) : P.lift (X*Y) = P.lift X * P.lift Y := by
  apply LinearMap.ext
  intro z
  rw [Module.End.mul_apply,lift_apply,lift_apply,lift_apply,map_add P.pull,P.split,
    add_sub_cancel,add_assoc,← map_add,Matrix.mulVec_mulVec]
  congr 2
  abel

variable [Finite k]

def localGroup (H : Submonoid (Module.End k E)) : Subgroup (Mat I k) where
  carrier := {g | P.lift g.val ∈ H}
  one_mem' := by change P.lift 1 ∈ H;rw [P.lift_one];exact H.one_mem
  mul_mem' := fun {x y} h g ↦ by
    change P.lift (x.val*y.val) ∈ H
    rw [P.lift_mul]
    exact H.mul_mem h g
  inv_mem' := by
    intro x hx
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos x).ne'
    have h : x⁻¹=x^n := by
      have h := pow_orderOf_eq_one x
      rw [e,pow_succ] at h
      exact (eq_inv_of_mul_eq_one_left h).symm
    rw [h]
    clear h e
    induction n with
    | zero => rw [pow_zero];change P.lift 1 ∈ H;rw [P.lift_one];exact H.one_mem
    | succ n ih =>
      rw [pow_succ]
      change P.lift ((x^n).val*x.val) ∈ H
      rw [P.lift_mul]
      exact H.mul_mem ih hx

theorem mem_group {H : Submonoid (Module.End k E)} {X : Mat I k} :
    X ∈ P.localGroup H ↔ P.lift X.val ∈ H := Iff.rfl

end Frame

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadPair
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]


structure Link (x y : E) (f g : Dual k E) : Prop where
  fx : f x=0
  gy : g y=0
  fy : f y≠0
  gx : g x≠0

namespace Link
variable {x y : E} {f g : Dual k E} (p : Link x y f g)

def plane : Frame (Fin 2) k E where
  push := {toFun := fun t ↦ t 0 • x + (t 1/f y) • y
           map_add' := fun a b ↦ by
             simp [add_div,add_smul]
             abel
           map_smul' := fun a b ↦ by
             simp [smul_add,smul_smul,mul_div_assoc]}
  pull := {toFun := fun z ↦ ![g z/g x, f z]
           map_add' := fun a b ↦ by ext i;fin_cases i <;> simp [add_div]
           map_smul' := fun a b ↦ by ext i;fin_cases i <;> simp [mul_div_assoc]}
  split := by
    intro a
    change ![g _ / g x,f _] = a
    ext i
    fin_cases i <;> simp [map_add,map_smul,p.fx,p.gy,p.fy,p.gx]

theorem apply2 (M : M₂ k) (z : E) : p.plane.lift M z = z +
    ((M 0 0 * (g z / g x) + M 0 1 * f z - g z / g x) • x +
      ((M 1 0 * (g z / g x) + M 1 1 * f z - f z) / f y) • y) := by
  rw [Frame.lift_apply]
  change z + (((∑ i : Fin 2, M 0 i * p.plane.pull z i) - _) • _ +
    (((∑ i : Fin 2, M 1 i * p.plane.pull z i) - _) / _) • _) = _
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  rfl

theorem upper_lift (a : k) : p.plane.lift (U a) = shear x f a := by
  apply LinearMap.ext
  intro z
  rw [p.apply2,shear_apply]
  simp [plane,mulVec,U,dotProduct,Fin.sum_univ_two]

theorem lower_lift : p.plane.lift (V (f y*g x)) = shear y g 1 := by
  apply LinearMap.ext
  intro z
  rw [p.apply2,shear_apply]
  simp [plane,mulVec,V,dotProduct,Fin.sum_univ_two]
  rw [mul_assoc,mul_div_cancel₀ _ p.gx,mul_div_cancel_left₀ _ p.fy]

theorem lift_anti (a : k) (ne : a ≠ 0) (e : a^2*(f y*g x)=1) :
    let A := p.plane.lift (J a)
    A x = (g x*a) • y ∧ ∀ z, g (A z) = (g x*a)*f z := by
  have r : a⁻¹/f y=g x*a := by
    apply (div_eq_iff p.fy).mpr
    exact (eq_inv_of_mul_eq_one_left (by convert e using 1;ring)).symm
  constructor
  · rw [p.apply2]
    simp [J,p.fx,p.gx,r]
  intro z
  rw [p.apply2]
  simp [J,p.gy]
  rw [sub_mul,div_mul_cancel₀ _ p.gx]
  ring

variable [Finite k] {H : Submonoid (Module.End k E)}

def pair (h : shear x f 1 ∈ H) (h' : shear y g 1 ∈ H) :
    BasisPair (sub (p.plane.localGroup H)) where
  x := ⟨⟨U 1,by simp [U,det_fin_two]⟩,
    (p.plane.mem_group).mpr ((p.upper_lift 1).symm ▸ h)⟩
  y := ⟨⟨V (f y*g x),by simp [V,det_fin_two]⟩,
    (p.plane.mem_group).mpr (p.lower_lift.symm ▸ h')⟩
  b := f y*g x
  ne := mul_ne_zero p.fy p.gx
  first := rfl
  second := rfl

theorem available (h : shear x f 1 ∈ H) (h' : shear y g 1 ∈ H) (a : k) :
    a ∈ (p.pair h h').field ↔ shear x f a ∈ H := by
  change upper (sub (p.plane.localGroup H)) a ↔ _
  constructor
  · rintro ⟨b,e⟩
    have t := p.plane.mem_group.mp b.property
    change b.val.val = U a at e
    rwa [e,p.upper_lift] at t
  intro ha
  refine ⟨⟨⟨U a,by simp [U,det_fin_two]⟩,?_⟩,rfl⟩
  change p.plane.lift (U a) ∈ H
  rw [p.upper_lift]
  exact ha

include p in
theorem field (h : shear x f 1 ∈ H) (h' : shear y g 1 ∈ H) :
    ∃ L : Subfield k, (∀ t, t ∈ L ↔ shear x f t ∈ H) ∧
      (4 ≤ Nat.card L → f y*g x ∈ L) :=
  ⟨_,p.available h h', (p.pair h h').dickson⟩

include p in
theorem exchange (h : shear x f 1 ∈ H) (h' : shear y g 1 ∈ H) :
    ∃ (A : Module.End k E) (r : k), A ∈ H ∧ r ≠ 0 ∧ r^2*f y=g x ∧
      A x = r • y ∧ ∀ z, g (A z) = r*f z := by
  obtain ⟨a,b,ne,u,e⟩ := (p.pair h h').duality ⟨_,(p.pair h h').first⟩ one_ne_zero
  have t := p.plane.mem_group.mp b.property
  change b.val.val = J a at u
  rw [u] at t
  refine ⟨_,g x*a,t,mul_ne_zero p.gx ne,?_,p.lift_anti a ne e⟩
  change a^2*(f y*g x)=1 at e
  calc
    (g x*a)^2*f y = g x * (a^2*(f y*g x)) := by ring
    _ = _ := by rw [e,mul_one]

end Link

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadComplement
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}

/-- A transvection with no other 2-elements in its centralizer has a
normal odd complement to its order-two subgroup. -/
theorem square_group [Finite G] (t : G) (ne : t ≠ 1) (sq : t*t=1)
    (c : ∀ a : G, a*t=t*a → (∃ n : ℕ, a^(2^n)=1) → a=1 ∨ a=t) :
    ∃ K : Subgroup G, Odd (Nat.card K) ∧ ∀ a : G, a*a ∈ K := by
  have e : orderOf t = 2 := orderOf_eq_prime ((_root_.sq _).trans sq) ne
  have ht := IsPGroup.of_card (((Nat.card_zpowers t).trans e).trans (pow_one _).symm)
  obtain ⟨P,hP⟩ := ht.exists_le_sylow
  let H : Subgroup G := P
  have m : t ∈ H := hP (Subgroup.mem_zpowers t)
  haveI : Nontrivial H := nontrivial_of_ne ⟨t,m⟩ 1
    (fun h ↦ ne (congrArg Subtype.val h))
  have hx : IsPGroup 2 H := P.isPGroup'
  haveI : Nontrivial (Subgroup.center H) := hx.center_nontrivial
  have power (a : H) : ∃ n : ℕ, a.val^(2^n)=1 := by
    obtain ⟨n,hn⟩ := hx a
    exact ⟨n,congrArg Subtype.val hn⟩
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center H)
  have comm : ∀ a : H, a.val*z.val.val=z.val.val*a.val :=
    fun a ↦ congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property a)
  have zt := (c z.val.val (comm ⟨t,m⟩).symm (power z.val)).resolve_left
    (fun h ↦ hz (Subtype.ext (Subtype.ext h)))
  have unique (a : G) (ha : a ∈ H) : a=1 ∨ a=t := by
    have h := comm ⟨a,ha⟩
    rw [zt] at h
    exact c a h (power ⟨a,ha⟩)
  have hN : H.normalizer ≤ Subgroup.centralizer (H : Set G) := by
    intro a ha
    have f := (unique _ ((Subgroup.mem_normalizer_iff.mp ha t).mp m)).resolve_left
      (conj_ne a ne)
    exact Subgroup.mem_centralizer_iff.mpr fun b hb ↦ by
      rcases unique b hb with rfl|rfl
      · simp
      exact (mul_inv_eq_iff_eq_mul.mp f).symm
  let v := MonoidHom.transferSylow P hN
  refine ⟨v.ker, Nat.not_even_iff_odd.mp (fun h ↦
    MonoidHom.not_dvd_card_ker_transferSylow P hN (even_iff_two_dvd.mp h)),fun a ↦ ?_⟩
  rw [MonoidHom.mem_ker,map_mul]
  apply Subtype.ext
  change (v a).val * (v a).val = (1:G)
  rcases unique _ (v a).property with h|h <;> rw [h]
  · exact one_mul _
  exact sq

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadPlane
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]


variable {G : Type w} [Group G] [Finite G]
    {ρ : G →* Module.End k E} {j : (Fin 2 → k) →ₗ[k] E}

def PlaneMap (ρ : G →* Module.End k E) (j : (Fin 2 → k) →ₗ[k] E)
    (g : G) (M : M₂ k) : Prop :=
  ∀ v : Fin 2 → k, ρ g (j v) = j (M *ᵥ v)

theorem PlaneMap.mul {g h : G} {M N : M₂ k}
    (a : PlaneMap ρ j g M) (b : PlaneMap ρ j h N) :
    PlaneMap ρ j (g*h) (M*N) := by
  intro v
  rw [map_mul,Module.End.mul_apply,b,a,Matrix.mulVec_mulVec]

theorem PlaneMap.unique (i : Injective j) {g : G} {M N : M₂ k}
    (a : PlaneMap ρ j g M) (b : PlaneMap ρ j g N) : M=N :=
  toLin'.injective (LinearMap.ext fun v ↦ i ((a v).symm.trans (b v)))

theorem PlaneMap.one : PlaneMap ρ j 1 1 := by
  intro v
  rw [map_one,one_mulVec]
  rfl

def stabilizerGroup (K : Subgroup G) (ρ : G →* Module.End k E) (j : (Fin 2 → k) →ₗ[k] E) :
    Subgroup G where
  carrier := {g | g ∈ K ∧ ∃ M, PlaneMap ρ j g M}
  one_mem' := ⟨K.one_mem,1,PlaneMap.one⟩
  mul_mem' := by
    rintro g h ⟨hg,A,a⟩ ⟨hh,B,b⟩
    exact ⟨K.mul_mem hg hh,_, a.mul b⟩
  inv_mem' := by
    rintro g ⟨hg,M,h⟩
    refine ⟨K.inv_mem hg,?_⟩
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
    have a : g⁻¹=g^n := by
      have l := pow_orderOf_eq_one g
      rw [e,pow_succ] at l
      exact (eq_inv_of_mul_eq_one_left l).symm
    rw [a]
    refine ⟨M^n,?_⟩
    clear e a
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact PlaneMap.one
    | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem PlaneMap.comm {K : Subgroup G} (odd : Odd (Nat.card K)) (i : Injective j)
    {g h : G} {M N : M₂ k}
    (a : PlaneMap ρ j g M) (b : PlaneMap ρ j h N) (hg : g ∈ K) (hh : h ∈ K) :
    M*N=N*M := by
  let P := stabilizerGroup K ρ j
  choose X hX using fun x : P ↦ x.property.2
  let p : P →* M₂ k := {
    toFun := X
    map_one' := (hX 1).unique i PlaneMap.one
    map_mul' := fun x y ↦ (hX _).unique i ((hX x).mul (hX y)) }
  let A : P := ⟨g,hg,M,a⟩
  let B : P := ⟨h,hh,N,b⟩
  have o := odd_dvd odd (Subgroup.card_dvd_of_le (show P ≤ K from fun _ h ↦ h.1))
  have e₁ : M=p A := a.unique i (hX A)
  have e₂ : N=p B := b.unique i (hX B)
  exact e₁.symm ▸ e₂.symm ▸ odd_matrix o p A B

theorem PlaneMap.compat {K : Subgroup G} (odd : Odd (Nat.card K)) (i : Injective j)
    {g h : G} {M N : M₂ k}
    (a : PlaneMap ρ j g M) (b : PlaneMap ρ j h N) (hg : g ∈ K) (hh : h ∈ K)
    (v : Fin 2 → k) : ρ g (ρ h (j v)) = ρ h (ρ g (j v)) := by
  rw [b,a,a,b,mulVec_mulVec,mulVec_mulVec,a.comm odd i b hg hh]

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadLine
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]


variable {G : Type w} [Group G] [Finite G] (ρ : G →* Module.End k E)

def coordinate (x y : E) : (Fin 2 → k) →ₗ[k] E where
  toFun := fun a ↦ a 0 • x + a 1 • y
  map_add' := fun a b ↦ by simp [add_smul];abel
  map_smul' := fun a b ↦ by simp [smul_add,smul_smul]

theorem coordinate_inj {x y : E} (nx : x ≠ 0) (h : ¬ ∃ c : k, y = c • x) :
    Injective (coordinate (k:=k) x y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a e
  change a 0 • x + a 1 • y = 0 at e
  have h₁ : a 1 = 0 := by
    apply Classical.byContradiction
    intro h₁
    exact h ⟨(a 1)⁻¹ * (-a 0),by
      rw [MulAction.mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right e,inv_smul_smul₀ h₁]⟩
  have h₀ : a 0 = 0 := (smul_eq_zero.mp (by simpa only [h₁,zero_smul,add_zero] using e :
    a 0 • x = 0)).resolve_right nx
  ext i
  fin_cases i <;> assumption

theorem left_plane {x : E} {L : Dual k E} {μ d : k} {g : G}
    (m : ∀ z, ρ g z = μ • z + (d*L z) • x) (e : L x=1) (y : E) :
    PlaneMap ρ (coordinate x y) g !![μ+d,d*L y;0,μ] := by
  intro v
  rw [m]
  change μ • (v 0 • x + v 1 • y) + (d*L (v 0 • x + v 1 • y)) • x =
    ((∑ i, !![μ+d,d*L y;0,μ] 0 i*v i) • x + (∑ i, !![μ+d,d*L y;0,μ] 1 i*v i) • y)
  simp [Fin.sum_univ_two,e,smul_add,smul_smul,mul_add,add_mul,add_smul]
  rw [mul_comm (v 1),mul_assoc d (L y)]
  abel

theorem right_plane {y : E} {L : Dual k E} {μ d : k} {g : G}
    (m : ∀ z, ρ g z = μ • z + (d*L z) • y) (e : L y=1) (x : E) :
    PlaneMap ρ (coordinate x y) g !![μ,0;d*L x,μ+d] := by
  intro v
  rw [m]
  change μ • (v 0 • x + v 1 • y) + (d*L (v 0 • x + v 1 • y)) • y =
    ((∑ i, !![μ,0;d*L x,μ+d] 0 i*v i) • x + (∑ i, !![μ,0;d*L x,μ+d] 1 i*v i) • y)
  simp [Fin.sum_univ_two,e,smul_add,smul_smul,mul_add,add_mul,add_smul]
  rw [mul_comm (v 0),mul_assoc d (L x)]
  abel

theorem orbit_line {x : E} {L : Dual k E} {μ d : k} {g : G}
    (K : Subgroup G) (o : Odd (Nat.card K)) (s : ∀ h : G, h*h ∈ K)
    (m : ∀ z, ρ (g*g) z = μ • z + (d*L z) • x) (e : L x=1) (nd : d ≠ 0)
    (a : G) (ha : L (ρ a x) ≠ 0) : ∃ c : k, ρ a x = c • x := by
  by_contra bad
  let w := ρ a x
  let b := a*g*a⁻¹
  let F := L.comp (ρ a⁻¹)
  have nx : x ≠ 0 := fun h ↦ by rw [h,map_zero] at e;exact zero_ne_one e
  have i := coordinate_inj nx bad
  have u (z) : ρ a (ρ a⁻¹ z) = z := by
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
  have f : F w = 1 := by
    rw [show F w = L (ρ a⁻¹ (ρ a x)) from rfl,
      ← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
    exact e
  have n (z) : ρ (b*b) z = μ • z + (d*F z) • w := by
    rw [show b*b=a*(g*g)*a⁻¹ by unfold b;group,map_mul,map_mul,Module.End.mul_apply,
      Module.End.mul_apply,m,map_add,map_smul,map_smul,u]
    rfl
  have c := (left_plane ρ m e w).comm o i (right_plane ρ n f x) (s _) (s _)
  have h := congrArg (fun A : M₂ k ↦ A 0 1) c
  simp [mul_apply,Fin.sum_univ_two,mul_add,mul_comm,mul_assoc,mul_left_comm] at h
  have z : d*d*L w=0 := by linear_combination h
  exact mul_ne_zero (mul_ne_zero nd nd) ha z

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadPin
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]


variable {x y z u v : E} {f g h L : Dual k E} {H : Submonoid (Module.End k E)}

def t (x : E) (f : Dual k E) : Module.End k E := shear x f 1

theorem t_apply (x : E) (f : Dual k E) (v : E) : t x f v = v + f v • x := by
  simp only [t,shear_apply,one_mul]

theorem t_twice (fx : f x = 0) (v : E) : t x f (t x f v) = v := by
  rw [t_apply,t_apply,map_add,map_smul,fx,smul_zero,add_zero,add_assoc,← add_smul,
    CharTwo.add_self_eq_zero,zero_smul,add_zero]

structure Pin (H : Submonoid (Module.End k E)) (u : E) (L : Dual k E) : Prop where
  val : L u=1
  pin : ∀ A ∈ H, L (A u) ≠ 0 → ∃ c : k, A u=c • u

namespace Pin

theorem ne (e : Pin H u L) : u ≠ 0 := by
  intro h
  have l := e.val
  rw [h,map_zero] at l
  exact zero_ne_one l

theorem swapped (e : Pin H u L) (T : t x f ∈ H) (fx : f x=0) :
    Pin H (t x f u) (L.comp (t x f)) := by
  constructor
  · rw [LinearMap.comp_apply,t_twice fx,e.val]
  intro A hA a
  obtain ⟨c,hc⟩ := e.pin _ (H.mul_mem T (H.mul_mem hA T)) a
  refine ⟨c,?_⟩
  have m := congrArg (t x f) hc
  rw [Module.End.mul_apply,Module.End.mul_apply,t_twice fx,map_smul] at m
  exact m

theorem vanish (e : Pin H u L) (T : t x f ∈ H) (fx : f x=0) (nx : x ≠ 0)
    (fu : f u ≠ 0) : L (t x f u)=0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := e.pin _ T hn
  have h : a^2=1 := by
    have m := t_twice fx u
    rw [ha] at m
    rw [map_smul,ha,smul_smul] at m
    rw [sq]
    exact (smul_left_injective k e.ne) (m.trans (one_smul k u).symm)
  have a1 : a=1 := sq_eq (h.trans (one_pow _).symm)
  rw [a1,one_smul,t_apply,add_eq_left] at ha
  exact (smul_ne_zero fu nx) ha

theorem detects (e : Pin H u L) (T : t x f ∈ H) (fx : f x=0) (nx : x ≠ 0)
    (fu : f u ≠ 0) : L x ≠ 0 := by
  intro h
  have z := e.vanish T fx nx fu
  rw [t_apply,map_add,map_smul,h,smul_zero,add_zero,e.val] at z
  exact one_ne_zero z

theorem weight_one (e : Pin H u L) (T : t x f ∈ H) (R : t y g ∈ H)
    (p : Link x y f g) (fu : f u ≠ 0) (gu : g u ≠ 0) (gv : g (t x f u)=0) :
    f y*g x=1 := by
  have nx : x ≠ 0 := fun h ↦ p.gx (by rw [h,map_zero])
  have ny : y ≠ 0 := fun h ↦ p.fy (by rw [h,map_zero])
  have a := e.vanish R p.gy ny gu
  have b : L (t x f (t y g u))=0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨c,hc⟩ := e.pin _ (H.mul_mem T R) h
    have m := congrArg (fun z ↦ g (t x f z)) hc
    dsimp only [Module.End.mul_apply] at m
    rw [t_twice p.fx,map_smul,map_smul,gv,smul_zero,t_apply,map_add,map_smul,p.gy,smul_zero,
      add_zero] at m
    exact gu m
  have d := e.detects T p.fx nx fu
  rw [t_apply,map_add,a,zero_add,map_smul,smul_eq_mul] at b
  have q := (mul_eq_zero.mp b).resolve_right d
  rw [t_apply,map_add,map_smul,smul_eq_mul] at q gv
  have z : g u * (f y*g x-1)=0 := by
    linear_combination g x * q - gv
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left gu)

theorem moving_both (e : Pin H u L) (T : t x f ∈ H) (R : t y g ∈ H)
    (p : Link x y f g) (fu : f u ≠ 0) (w : f y*g x ≠ 1) :
    g u ≠ 0 ∧ g (t x f u) ≠ 0 := by
  have both (m : E) (h₁ : g m=0) (h₂ : g (t x f m)=0) (fm : f m≠0) : False := by
    rw [t_apply,map_add,h₁,zero_add,map_smul,smul_eq_mul] at h₂
    exact mul_ne_zero fm p.gx h₂
  by_cases a : g u=0
  · have b : g (t x f u) ≠ 0 := fun b ↦ both u a b fu
    have f' : f (t x f u) ≠ 0 := by rw [t_apply,map_add,map_smul,p.fx,smul_zero,add_zero];exact fu
    exact (w ((e.swapped T p.fx).weight_one T R p f' b (by rw [t_twice p.fx];exact a))).elim
  exact ⟨a,fun b ↦ w (e.weight_one T R p fu a b)⟩

theorem in_plane (e : Pin H u L) (T : t x f ∈ H) (R : t y g ∈ H)
    (p : Link x y f g) (fu : f u ≠ 0) (w : f y*g x ≠ 1) :
    y ∈ Submodule.span k ({u,t x f u} : Set E) := by
  obtain ⟨a,b⟩ := e.moving_both T R p fu w
  have nx : x ≠ 0 := fun h ↦ p.gx (by rw [h,map_zero])
  have ny : y ≠ 0 := fun h ↦ p.fy (by rw [h,map_zero])
  have l := (e.swapped T p.fx).detects R p.gy ny b
  have d : L (t x f (t y g u)) ≠ 0 := by
    rw [t_apply y,map_add,map_smul,map_add,e.vanish T p.fx nx fu,zero_add,map_smul,smul_eq_mul]
    exact mul_ne_zero a l
  obtain ⟨r,hr⟩ := e.pin _ (H.mul_mem T R) d
  have m := congrArg (t x f) hr
  rw [Module.End.mul_apply,t_twice p.fx,map_smul,t_apply y] at m
  let W := Submodule.span k ({u,t x f u} : Set E)
  have s : g u • y ∈ W := by
    rw [show g u • y = r • t x f u-u from eq_sub_of_add_eq (by rw [add_comm];exact m)]
    exact W.sub_mem (W.smul_mem _ (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
  simpa only [inv_smul_smul₀ a] using W.smul_mem (g u)⁻¹ s

end Pin

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadTriangle
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]

variable {x y z u v : E} {f g h L : Dual k E} {H : Submonoid (Module.End k E)}

structure Triangle (x y z : E) (f g h : Dual k E) : Prop where
  xy : Link x y f g
  yz : Link y z g h
  zx : Link z x h f
  wxy : f y*g x ≠ 1
  wyz : g z*h y ≠ 1
  wzx : h x*f z ≠ 1
  mixed : (f y*g z*h x)^9 ≠ (g x*h y*f z)^9

structure Triple (H : Submonoid (Module.End k E)) (x y z : E) (f g h : Dual k E)
    : Prop extends Triangle x y z f g h where
  X : t x f ∈ H
  Y : t y g ∈ H
  Z : t z h ∈ H
  span : ∀ W : Submodule k E, x ∈ W → y ∈ W → z ∈ W → W=⊤
  detect : ∀ a, f a=0 → g a=0 → h a=0 → a=0

theorem Link.symm (p : Link x y f g) : Link y x g f := ⟨p.gy,p.fx,p.gx,p.fy⟩

namespace Triple
variable (p : Triple H x y z f g h)

include p in
theorem rotate : Triple H y z x g h f where
  xy := p.yz
  yz := p.zx
  zx := p.xy
  wxy := p.wyz
  wyz := p.wzx
  wzx := p.wxy
  mixed := by
    rw [mul_comm _ (f y),mul_comm _ (g x),← mul_assoc,← mul_assoc]
    exact p.mixed
  X := p.Y
  Y := p.Z
  Z := p.X
  span := fun W hy hz hx ↦ p.span W hx hy hz
  detect := fun a i j l ↦ p.detect a l i j

include p in
theorem no_pin_at (n : 3 ≤ finrank k E) (r : Pin H u L) (m : f u ≠ 0) : False := by
  let W := Submodule.span k ({u,t x f u} : Set E)
  have a : x ∈ W := by
    have e : f u • x ∈ W := by
      rw [show f u • x = t x f u-u by rw [t_apply,add_sub_cancel_left]]
      exact W.sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    simpa only [inv_smul_smul₀ m] using W.smul_mem (f u)⁻¹ e
  have e := p.span W a (r.in_plane p.X p.Y p.xy m p.wxy)
    (r.in_plane p.X p.Z p.zx.symm m (by rw [mul_comm];exact p.wzx))
  have bound := finrank_span_le_card (R:=k) ({u,t x f u} : Set E)
  change finrank k W ≤ _ at bound
  rw [e,finrank_top] at bound
  have d := Set.ncard_insert_le u ({t x f u}: Set E)
  rw [Set.ncard_singleton,Set.ncard_eq_toFinset_card' ({u,t x f u} : Set E)] at d
  omega

include p in
theorem no_pin (n : 3 ≤ finrank k E) (r : Pin H u L) : False := by
  by_cases hf : f u=0
  · by_cases hg : g u=0
    · exact p.rotate.rotate.no_pin_at n r (fun l ↦ r.ne (p.detect u hf hg l))
    exact p.rotate.no_pin_at n r hg
  exact p.no_pin_at n r hf

include p in
theorem loop [Finite k] :
    ∃ (A : Module.End k E) (a : k), A ∈ H ∧ a ≠ 0 ∧ a^9 ≠ 1 ∧
      A x=a • x ∧ ∀ v, f (A v)=a*f v := by
  obtain ⟨P,i,hP,ni,ei,pi,fi⟩ := p.xy.exchange p.X p.Y
  obtain ⟨Q,j,hQ,nj,ej,pj,fj⟩ := p.yz.exchange p.Y p.Z
  obtain ⟨R,l,hR,nl,el,pl,fl⟩ := p.zx.exchange p.Z p.X
  refine ⟨_,i*j*l,H.mul_mem hR (H.mul_mem hQ hP),mul_ne_zero (mul_ne_zero ni nj) nl,
    ?_,?_,?_⟩
  · have e : (i*j*l)^2 * (f y*g z*h x) = g x*h y*f z := by
      rw [← ei,← ej,← el]
      ring
    intro m
    apply p.mixed
    rw [← e,mul_pow ((i*j*l)^2),← pow_mul,mul_comm (2:ℕ),pow_mul,m,one_pow,one_mul]
  · rw [Module.End.mul_apply,Module.End.mul_apply,pi,map_smul,pj,map_smul,map_smul,
      pl,smul_smul,smul_smul,mul_assoc]
  · intro v
    rw [Module.End.mul_apply,Module.End.mul_apply,fl,fj,fi]
    ring

end Triple

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadThin
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]

variable {x y z u v : E} {f g h L : Dual k E} {H : Submonoid (Module.End k E)}

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}

def Thin (H : Submonoid (Module.End k E)) (x : E) (f : Dual k E) : Prop :=
  ∀ a : k, shear x f a ∈ H → a=0 ∨ a=1

theorem intertwine {A : Module.End k E} {r : k}
    (hx : A x=r • y) (he : ∀ z, g (A z)=r*f z) (s : k) :
    A * shear x f s = shear y g s * A := by
  apply LinearMap.ext
  intro z
  rw [Module.End.mul_apply,Module.End.mul_apply,shear_apply,shear_apply,map_add,map_smul,
    he,hx,smul_smul,mul_comm r,mul_assoc]

variable [Finite k]

theorem Link.transport (p : Link x y f g)
    (a : t x f ∈ (MonoidHom.mrange ρ)) (b : t y g ∈ (MonoidHom.mrange ρ)) {s : k}
    (m : shear x f s ∈ (MonoidHom.mrange ρ)) : shear y g s ∈ (MonoidHom.mrange ρ) := by
  obtain ⟨A,r,⟨h,eh⟩,_,_,hx,he⟩ := p.exchange a b
  have v := intertwine hx he s
  have i : A * ρ h⁻¹ = 1 := by rw [← eh,← map_mul,mul_inv_cancel,map_one]
  have j := (MonoidHom.mrange ρ).mul_mem ((MonoidHom.mrange ρ).mul_mem (show A∈(MonoidHom.mrange ρ) from ⟨h,eh⟩) m)
    (show ρ h⁻¹ ∈ (MonoidHom.mrange ρ) from ⟨_,rfl⟩)
  rwa [v,mul_assoc,i,mul_one] at j

theorem Thin.pass (h : Thin (MonoidHom.mrange ρ) x f) (p : Link x y f g)
    (a : t x f ∈ (MonoidHom.mrange ρ)) (b : t y g ∈ (MonoidHom.mrange ρ)) :
    Thin (MonoidHom.mrange ρ) y g := fun _ he ↦ h _ (p.symm.transport b a he)

namespace Triple
variable (p : Triple (MonoidHom.mrange ρ) x y z f g h)

include p in
theorem thin_form (small : Thin (MonoidHom.mrange ρ) x f) (n : L ≠ 0) (hx : L x=0)
    (m : t x L ∈ (MonoidHom.mrange ρ)) : Thin (MonoidHom.mrange ρ) x L := by
  by_cases b : L y=0
  · have c : L z ≠ 0 := by
      intro c
      have e := p.span (LinearMap.ker L) hx b c
      exact n (LinearMap.ker_eq_top.mp e)
    exact (small.pass p.zx.symm p.X p.Z).pass ⟨p.zx.fx,hx,p.zx.fy,c⟩ p.Z m
  exact (small.pass p.xy p.X p.Y).pass ⟨p.xy.gy,hx,p.xy.gx,b⟩ p.Y m

include p in
theorem thin_center (small : Thin (MonoidHom.mrange ρ) x f) (n : u ≠ 0) (hx : f u=0)
    (m : t u f ∈ (MonoidHom.mrange ρ)) : Thin (MonoidHom.mrange ρ) u f := by
  by_cases b : g u=0
  · have c : h u ≠ 0 := fun c ↦ n (p.detect _ hx b c)
    exact (small.pass p.zx.symm p.X p.Z).pass ⟨p.zx.fx,hx,c,p.zx.gx⟩ p.Z m
  exact (small.pass p.xy p.X p.Y).pass ⟨p.xy.gy,hx,b,p.xy.fy⟩ p.Y m

end Triple

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadThree
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2] {G : Type u} [Group G]

abbrev M₃ (k : Type v) := Matrix (Fin 3) (Fin 3) k
abbrev V₃ (k : Type v) := Fin 3 → k

structure Rep3 (G : Type u) (k : Type v) [Group G] [Field k] where
  a : G →* M₃ k
  inj : Injective a
  det : ∀ x, (a x).det = 1

namespace Rep3

def run (ρ : Rep3 G k) : G →* Module.End k (V₃ k) where
  toFun g := toLin' (ρ.a g)
  map_one' := by rw [map_one,toLin'_one];rfl
  map_mul' g h := by rw [map_mul,toLin'_mul];rfl

def R (a b c d : k) : M₃ k := !![a,b,c;0,(a⁻¹)^2,d;0,0,a]
def W (u v w : k) : M₃ k := !![1,u,w;0,1,v;0,0,1]
def e (k : Type v) [Field k] : V₃ k := ![1,0,0]
def F (k : Type v) [Field k] : Dual k (V₃ k) := LinearMap.proj 2

theorem entry (M : M₃ k) (v : V₃ k) (i : Fin 3) :
    (M *ᵥ v) i = M i 0*v 0+M i 1*v 1+M i 2*v 2 :=
  Fin.sum_univ_three (fun j ↦ M i j * v j)

theorem F_apply (v : V₃ k) : F k v = v 2 := rfl

theorem W_mul (u v w r s t : k) :
    W u v w * W r s t = W (u+r) (v+s) (w+t+u*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W,mul_apply,Fin.sum_univ_three] <;> ring

theorem W_sq (u v w : k) : W u v w * W u v w = W 0 0 (u*v) := by
  rw [W_mul,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]

theorem W_one : W (k:=k) 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W,one_apply]

theorem W_shear (a : k) : toLin' (W 0 0 a) = shear (e k) (F k) a := by
  apply LinearMap.ext
  intro v
  funext i
  rw [toLin'_apply,shear_apply,F_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,entry]
  fin_cases i <;> simp [e,W]

theorem R_W {a : k} (ha : a≠0) (b c d u v w : k) :
    R a b c d * W u v w = W (a^3*u) ((a⁻¹)^3*v) (w + b*a⁻¹*v - a^2*d*u) * R a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R,W,mul_apply,Fin.sum_univ_three] <;> field_simp <;> ring

theorem R_e (a b c d : k) : R a b c d *ᵥ e k = a • e k := by
  funext i
  rw [entry,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [e,R]

theorem shape {M : M₃ k} {a : k} (D : M.det=1)
    (p : M 0 0=a) (q : M 1 0=0) (r : M 2 0=0) (s : M 2 1=0) (t : M 2 2=a) :
    a ≠ 0 ∧ ∃ b c d, M=R a b c d := by
  rw [det_fin_three,p,q,r,s,t] at D
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at D
  have n : a≠0 := by intro h; rw [h,zero_mul,zero_mul] at D;exact zero_ne_one D
  have m : M 1 1=(a⁻¹)^2 := by field_simp;linear_combination D
  refine ⟨n,M 0 1,M 0 2,M 1 2,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R,p,q,r,s,t,m]

theorem shape_of_comm {M : M₃ k} (D : M.det=1)
    (c : M * W 0 0 1=W 0 0 1*M) :
    ∃ a b c d, a≠0 ∧ M=R a b c d := by
  have p (i j : Fin 3) := congrArg (fun X : M₃ k ↦ X i j) c
  have h := p 0 2
  have q := p 1 2
  have r := p 2 2
  have s := p 0 1
  simp [W,mul_apply,Fin.sum_univ_three] at h q r s
  rw [add_comm _ (M 2 2),add_left_inj] at h
  obtain ⟨n,b,c,d,e⟩ := shape D rfl q r s h.symm
  exact ⟨_,b,c,d,n,e⟩

theorem shape_of_flag {M : M₃ k} {a : k} (D : M.det=1)
    (x : M *ᵥ e k=a • e k) (f : ∀ v, F k (M *ᵥ v)=a*F k v) :
    ∃ b c d, M=R a b c d := by
  have p := congrFun x 0
  have q := congrFun x 1
  have r := congrFun x 2
  have s := f ![0,1,0]
  have t := f ![0,0,1]
  simp only [F_apply,entry,Pi.smul_apply,smul_eq_mul] at p q r s t
  simp [e] at p q r s t
  exact (shape D p q r s t).2

end Rep3

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadUnip
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2] {G : Type u} [Group G]
namespace Rep3
variable {ρ : Rep3 G k} {a b c d u v w : k}

abbrev mats (ρ : Rep3 G k) := MonoidHom.mrange ρ.a
abbrev acts (ρ : Rep3 G k) := MonoidHom.mrange ρ.run

theorem mem_iff {M : M₃ k} : M ∈ ρ.mats ↔ toLin' M ∈ ρ.acts := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g,rfl⟩
  rintro ⟨g,h⟩
  exact ⟨g,toLin'.injective h⟩

theorem conjugated (ha : a ≠ 0) (r : R a b c d ∈ ρ.mats) (m : W u v w ∈ ρ.mats) :
    W (a^3*u) ((a⁻¹)^3*v) (w + b*a⁻¹*v - a^2*d*u) ∈ ρ.mats := by
  obtain ⟨g,e⟩ := r
  have e' := R_W ha b c d u v w
  rw [← e] at e'
  have j := ρ.mats.mul_mem (ρ.mats.mul_mem (show ρ.a g ∈ ρ.mats from ⟨_,rfl⟩) m)
    (show ρ.a g⁻¹ ∈ ρ.mats from ⟨_,rfl⟩)
  rwa [e',mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] at j

theorem power_one {a : k} {n : ℕ} (h : a^(2^n)=1) : a=1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,pow_mul] at h
    exact ih (sq_eq (by rw [h,one_pow]))

theorem unip {M : M₃ k} (det : M.det=1) (h : M * W 0 0 1=W 0 0 1*M)
    {n : ℕ} (p : M^(2^n)=1) : ∃ u v w, M=W u v w := by
  obtain ⟨a,b,c,d,_,rfl⟩ := shape_of_comm det h
  have eig (l : ℕ) : (R a b c d)^l *ᵥ e k = a^l • e k := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,← mulVec_mulVec,R_e,mulVec_smul,ih,smul_smul,pow_succ,mul_comm a]
  have j := congrFun (eig (2^n)) 0
  rw [p,one_mulVec,Pi.smul_apply,smul_eq_mul,show e k 0=1 by rfl,mul_one] at j
  rw [power_one j.symm]
  refine ⟨b,d,c,?_⟩
  simp [R,W]

theorem cube (l : a^9 ≠ 1) : a^3 ≠ 1 := by
  intro h
  exact l (by rw [show (9:ℕ)=3*3 by decide,pow_mul,h,one_pow])

theorem no_prod (n : a ≠ 0) (l : a^9 ≠ 1) :
    (1+a^3)*(1+(a⁻¹)^3) ≠ 0 ∧ (1+a^3)*(1+(a⁻¹)^3) ≠ 1 := by
  have p : ∀ t : k, t^9 ≠ 1 → 1+t^3 ≠ 0 := by
    intro t h
    rw [add_comm,← CharTwo.sub_eq_add,sub_ne_zero]
    exact cube h
  refine ⟨mul_ne_zero (p a l) (p a⁻¹ (by rw [inv_pow,ne_eq,inv_eq_one];exact l)),?_⟩
  intro h
  field_simp at h
  apply l
  apply sub_eq_zero.mp
  have e : a^6+a^3+1=0 := by linear_combination h
  linear_combination (a^3-1)*e

theorem sq_small (small : Thin ρ.acts (e k) (F k)) (m : W u v w ∈ ρ.mats) :
    u*v=0 ∨ u*v=1 := by
  apply small
  rw [← W_shear,← mem_iff,← W_sq u v w]
  exact ρ.mats.mul_mem m m

theorem no_pair (small : Thin ρ.acts (e k) (F k))
    (n : a ≠ 0) (l : a^9 ≠ 1) (r : R a b c d ∈ ρ.mats) (m : W u v w ∈ ρ.mats) :
    u=0 ∨ v=0 := by
  apply mul_eq_zero.mp
  rcases sq_small small m with h|h
  · exact h
  have j := ρ.mats.mul_mem m (conjugated n r m)
  rw [W_mul] at j
  have z := sq_small small j
  rw [show u + a^3*u=(1+a^3)*u by ring,show v+(a⁻¹)^3*v=(1+(a⁻¹)^3)*v by ring,
    mul_mul_mul_comm,h,mul_one] at z
  exact False.elim ((no_prod n l).2 (z.resolve_left (no_prod n l).1))

end Rep3
end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadScale
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2] {G : Type u} [Group G]
namespace Rep3
variable {ρ : Rep3 G k} {a b c d u v w : k}

def form (u w : k) : Dual k (V₃ k) := u • (LinearMap.proj 1 : Dual k (V₃ k)) + w • F k

theorem form_apply (q : V₃ k) : form u w q = u*q 1 + w*q 2 := rfl

theorem first (s : k) :
    toLin' (W (s*u) 0 (s*w)) = shear (e k) (form u w) s := by
  apply LinearMap.ext
  intro q
  funext i
  rw [toLin'_apply,entry,shear_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,form_apply]
  fin_cases i <;> simp [W,e]
  ring

theorem second (s : k) :
    toLin' (W 0 (s*v) (s*w)) = shear ![w,v,0] (F k) s := by
  apply LinearMap.ext
  intro q
  funext i
  rw [toLin'_apply,entry,shear_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,F_apply]
  fin_cases i <;> simp [W] <;> ring

variable [Finite k] {y z : V₃ k} {g h : Dual k (V₃ k)}
  (p : Triple ρ.acts (e k) y z (F k) g h)
  (small : Thin ρ.acts (e k) (F k))

include p small

theorem no_first {s : k} (ns : s≠0) (ls : s≠1)
    (m : W u 0 w ∈ ρ.mats) (m' : W (s*u) 0 (s*w) ∈ ρ.mats) : u=0 := by
  by_contra n
  have nf : form u w ≠ 0 := by
    intro E
    have j := DFunLike.congr_fun E ![0,1,0]
    simp [form_apply] at j
    exact n j
  have hx : form u w (e k)=0 := by simp [form_apply,e]
  have l : t (e k) (form u w) ∈ ρ.acts := by
    rw [t,← first,one_mul,one_mul,← mem_iff]
    exact m
  exact ls ((p.thin_form small nf hx l s (by rw [← first,← mem_iff]; exact m')).resolve_left ns)

theorem no_second {s : k} (ns : s≠0) (ls : s≠1)
    (m : W 0 v w ∈ ρ.mats) (m' : W 0 (s*v) (s*w) ∈ ρ.mats) : v=0 := by
  by_contra n
  have nx : (![w,v,0] : V₃ k) ≠ 0 := fun e ↦ n (congrFun e 1)
  have hx : F k ![w,v,0]=0 := rfl
  have l : t ![w,v,0] (F k) ∈ ρ.acts := by
    rw [t,← second,one_mul,one_mul,← mem_iff]
    exact m
  exact ls ((p.thin_center small nx hx l s (by rw [← second,← mem_iff]; exact m')).resolve_left ns)

theorem eliminate_first (n : a ≠ 0) (l : a^9 ≠ 1) (r : R a b c d ∈ ρ.mats)
    (m : W u 0 w ∈ ρ.mats) : u = 0 := by
  have j := ρ.mats.mul_mem m (conjugated n r m)
  rw [W_mul,mul_zero,zero_add,mul_zero,mul_zero,add_zero,add_zero,
    ← add_sub_assoc,CharTwo.add_self_eq_zero] at j
  have j' := conjugated n r j
  rw [mul_zero,mul_zero,add_zero,show (0-a^2*d*u)-a^2*d*(u+a^3*u)=a^3*(0-a^2*d*u) by
    simp only [CharTwo.sub_eq_add,zero_add]; rw [mul_add _ u,← add_assoc,CharTwo.add_self_eq_zero]; ring] at j'
  have e := no_first p small (pow_ne_zero 3 n) (cube l) j j'
  rw [← CharTwo.sub_eq_add,sub_eq_zero] at e
  exact Classical.byContradiction fun nu ↦ cube l (mul_right_cancel₀ nu (e.symm.trans (one_mul _).symm))

theorem eliminate_second (n : a ≠ 0) (l : a^9 ≠ 1) (r : R a b c d ∈ ρ.mats)
    (m : W 0 v w ∈ ρ.mats) : v = 0 := by
  have j := ρ.mats.mul_mem m (conjugated n r m)
  rw [W_mul,mul_zero,zero_add,mul_zero,sub_zero,zero_mul,add_zero,
    ← add_assoc,CharTwo.add_self_eq_zero,zero_add] at j
  have j' := conjugated n r j
  rw [mul_zero,mul_zero,sub_zero,show b*a⁻¹*v+b*a⁻¹*(v+(a⁻¹)^3*v)=(a⁻¹)^3*(b*a⁻¹*v) by
    rw [mul_add _ v,← add_assoc,CharTwo.add_self_eq_zero]; ring] at j'
  have e := no_second p small (pow_ne_zero 3 (inv_ne_zero n))
    (cube (by rw [inv_pow,ne_eq,inv_eq_one];exact l)) j j'
  rw [← CharTwo.sub_eq_add,sub_eq_zero] at e
  by_contra nv
  exact cube l (by rw [← inv_eq_one,← inv_pow]; exact mul_right_cancel₀ nv (e.symm.trans (one_mul _).symm))

end Rep3
end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadLoop
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2] {G : Type u} [Group G]
namespace Rep3
variable {ρ : Rep3 G k} {a b c d u v w : k}

theorem not_scalar (n : a ≠ 0) (l : a^9 ≠ 1) : (a⁻¹)^2-a ≠ 0 := by
  intro e
  apply cube l
  have e' := sub_eq_zero.mp e
  field_simp at e'
  rw [pow_succ,mul_comm];exact e'.symm

theorem reflection (n : a ≠ 0) (l : a^9 ≠ 1) (b c d : k) :
    ∃ (x : V₃ k) (L : Dual k (V₃ k)) (δ : k), L x=1 ∧ δ≠0 ∧
    ∀ q : V₃ k, R a b c d *ᵥ (R a b c d *ᵥ q) = a^2 • q + (δ*L q) • x := by
  let D := (a⁻¹)^2-a
  have nd : D ≠ 0 := not_scalar n l
  refine ⟨![b/D,1,0],form 1 (d/D),D^2,by simp [form_apply],pow_ne_zero 2 nd,?_⟩
  intro q
  funext i
  simp only [entry,Pi.add_apply,Pi.smul_apply,smul_eq_mul,form_apply]
  have z2 : (2:k)=0 := CharTwo.two_eq_zero
  rw [one_mul,show D^2*(q 1+d/D*q 2) = D*(D*q 1+d*q 2) by field_simp;ring]
  fin_cases i <;> simp [R]
  · rw [show D*(D*q 1+d*q 2)*(b/D) = (D*q 1+d*q 2)*b by field_simp;ring]
    unfold D
    linear_combination (a*b*q 1+a*c*q 2) * z2
  · unfold D
    linear_combination (a*(a⁻¹)^2*q 1-a^2*q 1+a*d*q 2) * z2
  · ring

variable [Finite k] {y z : V₃ k} {g h : Dual k (V₃ k)}
  (p : Triple ρ.acts (e k) y z (F k) g h)
  (small : Thin ρ.acts (e k) (F k))
include p small

theorem central (n : a ≠ 0) (l : a^9 ≠ 1) (r : R a b c d ∈ ρ.mats)
    (m : W u v w ∈ ρ.mats) : W u v w = 1 ∨ W u v w=W 0 0 1 := by
  have h0 : u=0 ∧ v=0 := by
    rcases no_pair small n l r m with rfl|rfl
    · exact ⟨rfl,eliminate_second p small n l r m⟩
    exact ⟨eliminate_first p small n l r m,rfl⟩
  rw [h0.1,h0.2] at m ⊢
  rcases small w (by rw [← W_shear,← mem_iff];exact m) with rfl|rfl
  · exact .inl W_one
  exact .inr rfl

variable [Finite G]

theorem impossible (p0 : G) (e0 : ρ.a p0 = R a b c d) (n : a ≠ 0) (l : a^9 ≠ 1) : False := by
  have m : W 0 0 (1:k) ∈ ρ.mats := by
    rw [mem_iff,W_shear]
    exact p.X
  obtain ⟨t,et⟩ := m
  have nt : t ≠ 1 := by
    intro eq
    rw [eq,map_one] at et
    have j := congrArg (fun X : M₃ k ↦ X 0 2) et
    simp [W,one_apply] at j
  have st : t*t=1 := by
    apply ρ.inj
    rw [map_mul,et,W_sq,zero_mul,W_one,map_one]
  have ct (q : G) (eq : q*t=t*q) (pow : ∃ n : ℕ, q^(2^n)=1) : q=1 ∨ q=t := by
    have j := congrArg ρ.a eq
    rw [map_mul,map_mul,et] at j
    obtain ⟨i,hi⟩ := pow
    obtain ⟨u,v,w,he⟩ := unip (ρ.det q) j (n:=i) (by rw [← map_pow,hi,map_one])
    rw [← ρ.inj.eq_iff,← ρ.inj.eq_iff (a:=q) (b:=t),map_one,he,et]
    exact central p small n l ⟨p0,e0⟩ ⟨q,he⟩
  obtain ⟨K,odd,sq⟩ := square_group t nt st ct
  obtain ⟨x,L,δ,v,nd,re⟩ := reflection n l b c d
  have e1 (q) : ρ.run (p0*p0) q = a^2 • q + (δ*L q) • x := by
    change toLin' (ρ.a (p0*p0)) q = _
    rw [map_mul,e0,toLin'_apply,← mulVec_mulVec,re]
  apply p.no_pin (by simp [V₃]) (u:=x) (L:=L)
  refine ⟨v,?_⟩
  rintro _ ⟨z,rfl⟩
  exact orbit_line ρ.run K odd sq e1 v nd z

theorem not_thin : False := by
  obtain ⟨A,a,⟨j,ej⟩,n,l,x,L⟩ := p.loop
  rw [← ej] at x L
  obtain ⟨b,c,d,E⟩ := shape_of_flag (ρ.det j) (a:=a) x L
  exact impossible p small j E n l

end Rep3
end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadAdapt
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]

variable {x y z u v : E} {f g h L : Dual k E} {H : Submonoid (Module.End k E)}

namespace Triangle

def combine (k : Type v) [Field k] [Module k E] (x y z : E) : V₃ k →ₗ[k] E :=
  (LinearMap.proj 0 : Dual k (V₃ k)).smulRight x +
  (LinearMap.proj 1 : Dual k (V₃ k)).smulRight y +
  (LinearMap.proj 2 : Dual k (V₃ k)).smulRight z

theorem combine_apply (q : V₃ k) : combine k x y z q = q 0 • x + q 1 • y + q 2 • z := rfl

def tests (f g h : Dual k E) : E →ₗ[k] V₃ k := LinearMap.pi ![f,g,h]

def coeff (x y z : E) (f g h : Dual k E) : M₃ k :=
  !![f x,f y,f z;g x,g y,g z;h x,h y,h z]

theorem tests_apply (q : V₃ k) : tests f g h (combine k x y z q) = coeff x y z f g h *ᵥ q := by
  funext i
  rw [Rep3.entry,combine_apply,tests,LinearMap.pi_apply]
  fin_cases i <;> simp [coeff] <;> ring

def adjust (x y z : E) (f : Dual k E) := combine k x (z-(f z/f y) • y) ((f y)⁻¹ • y)

def C (x y z : E) (f g h : Dual k E) :=
  coeff x (z-(f z/f y) • y) ((f y)⁻¹ • y) f g h

variable (p : Triangle x y z f g h)
include p

theorem det : IsUnit (C x y z f g h).det := by
  apply IsUnit.mk0
  rw [det_fin_three]
  simp [C,coeff,p.xy.fx,p.xy.gy,p.yz.gy,p.xy.fy]
  intro e
  apply p.mixed
  congr 1
  have := p.xy.fy
  field_simp at e
  have two : (2:k)=0 := CharTwo.two_eq_zero
  linear_combination e + (f y*g z*h x)*two

def frame : Frame (Fin 3) k E where
  push := adjust x y z f
  pull := (toLin' (C x y z f g h)⁻¹).comp (tests f g h)
  split q := by
    rw [LinearMap.comp_apply,toLin'_apply,adjust,tests_apply,mulVec_mulVec]
    change ((C x y z f g h)⁻¹ * C x y z f g h) *ᵥ q=q
    rw [nonsing_inv_mul _ p.det,one_mulVec]

theorem tests_eq (a : E) : tests f g h (p.frame.push (p.frame.pull a))=tests f g h a := by
  change tests f g h (adjust x y z f (toLin' (C x y z f g h)⁻¹ (tests f g h a)))=_
  rw [adjust,tests_apply,toLin'_apply,mulVec_mulVec]
  change (C x y z f g h * (C x y z f g h)⁻¹) *ᵥ tests f g h a=_
  rw [mul_nonsing_inv _ p.det,one_mulVec]

theorem push_apply (q : V₃ k) : p.frame.push q =
    q 0 • x + q 1 • (z-(f z/f y) • y) + q 2 • ((f y)⁻¹ • y) := rfl

theorem push_x : p.frame.push (Rep3.e k) = x := by simp [push_apply,Rep3.e]

theorem push_y : p.frame.push ![0,0,f y] = y := by simp [push_apply,smul_inv_smul₀ p.xy.fy]

theorem push_z : p.frame.push ![0,1,f z] = z := by
  simp [push_apply,smul_smul,div_eq_mul_inv]

theorem push_pull_x : p.frame.push (p.frame.pull x) = x := by
  conv_lhs => arg 2; arg 2; rw [← p.push_x]
  rw [p.frame.split,p.push_x]

theorem push_pull_y : p.frame.push (p.frame.pull y) = y := by
  conv_lhs => arg 2; arg 2; rw [← p.push_y]
  rw [p.frame.split,p.push_y]

theorem push_pull_z : p.frame.push (p.frame.pull z) = z := by
  conv_lhs => arg 2; arg 2; rw [← p.push_z]
  rw [p.frame.split,p.push_z]

theorem f_eq : f.comp p.frame.push = Rep3.F k := by
  apply LinearMap.ext
  intro q
  rw [LinearMap.comp_apply,p.push_apply,Rep3.F_apply]
  simp [p.xy.fx,p.xy.fy]

end Triangle

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadLocal
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]

variable {x y z u v : E} {f g h L : Dual k E} {H : Submonoid (Module.End k E)}

namespace Frame
variable [Finite k] (P : Frame (Fin 3) k E)

def rep3 (H : Submonoid (Module.End k E)) : Rep3 (P.localGroup H) k where
  a := {
    toFun := fun x ↦ x.val.val
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  inj := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  det := fun x ↦ x.val.property

theorem lift_shear {M : M₃ k} (s : k)
    (hx : P.push (P.pull x)=x) (hf : ∀ a, f (P.push (P.pull a))=f a)
    (h : toLin' M = shear (P.pull x) (f.comp P.push) s) :
    P.lift M = shear x f s := by
  apply LinearMap.ext
  intro a
  rw [lift_apply,← toLin'_apply,h,shear_apply,LinearMap.comp_apply,hf,add_sub_cancel_left,
    map_smul,hx,shear_apply]

theorem local_mem (s : k) (fx : f x=0)
    (hx : P.push (P.pull x)=x) (hf : ∀ a, f (P.push (P.pull a))=f a) :
    shear (P.pull x) (f.comp P.push) s ∈ (P.rep3 H).acts ↔ shear x f s ∈ H := by
  constructor
  · rintro ⟨a,ha⟩
    have m := (P.mem_group).mp a.property
    rwa [P.lift_shear (M:=a.val.val) s hx hf ha] at m
  intro m
  let T := shear (P.pull x) (f.comp P.push) s
  let M := LinearMap.toMatrix' T
  have h : toLin' M = T := toLin'_toMatrix' _
  have h2 : M*M=1 := by
    apply toLin'.injective
    rw [toLin'_mul,toLin'_one,h]
    apply LinearMap.ext
    intro q
    rw [LinearMap.comp_apply,LinearMap.id_apply]
    simp only [T,shear_apply,LinearMap.comp_apply,map_add,map_smul,hx,fx,mul_zero,zero_smul,smul_zero,add_zero]
    rw [add_assoc,← add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero]
  have d : M.det=1 := sq_eq (by rw [sq,← det_mul,h2,det_one,one_pow])
  have j : (⟨M,d⟩ : Mat (Fin 3) k) ∈ P.localGroup H := by
    change P.lift M ∈ H
    rwa [P.lift_shear s hx hf h]
  exact ⟨⟨_,j⟩,h⟩

end Frame

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadThick
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
variable {k : Type v} [Field k] [CharP k 2]
    {E : Type u} [AddCommGroup E] [Module k E]
    {I : Type w} [Fintype I] [DecidableEq I]

variable {x y z u v : E} {f g h L : Dual k E} {H : Submonoid (Module.End k E)}

namespace Triangle
variable (p : Triangle x y z f g h)
include p

theorem induced : Triangle (p.frame.pull x) (p.frame.pull y) (p.frame.pull z)
    (f.comp p.frame.push) (g.comp p.frame.push) (h.comp p.frame.push) := by
  constructor <;> try simp only [LinearMap.comp_apply,p.push_pull_x,p.push_pull_y,p.push_pull_z]
  · constructor <;> simp only [LinearMap.comp_apply,p.push_pull_x,p.push_pull_y,
      p.xy.fx,p.xy.gy,p.xy.fy,p.xy.gx,ne_eq,not_false_eq_true]
  · constructor <;> simp only [LinearMap.comp_apply,p.push_pull_y,p.push_pull_z,
      p.yz.fx,p.yz.gy,p.yz.fy,p.yz.gx,ne_eq,not_false_eq_true]
  · constructor <;> simp only [LinearMap.comp_apply,p.push_pull_z,p.push_pull_x,
      p.zx.fx,p.zx.gy,p.zx.fy,p.zx.gx,ne_eq,not_false_eq_true]
  · exact p.wxy
  · exact p.wyz
  · exact p.wzx
  exact p.mixed

theorem span (W : Submodule k (V₃ k)) (X : p.frame.pull x ∈ W) (Y : p.frame.pull y ∈ W)
    (Z : p.frame.pull z ∈ W) : W=⊤ := by
  refine top_unique fun q _ ↦ ?_
  rw [← p.frame.split q,p.push_apply]
  simp only [map_add,map_sub,map_smul]
  exact W.add_mem (W.add_mem (W.smul_mem _ X) (W.smul_mem _ (W.sub_mem Z (W.smul_mem _ Y))))
    (W.smul_mem _ (W.smul_mem _ Y))

theorem detects (a : V₃ k) (hf : f (p.frame.push a)=0) (hg : g (p.frame.push a)=0)
    (hh : h (p.frame.push a)=0) : a=0 := by
  have l : tests f g h (p.frame.push a)=0 := by
    funext i
    fin_cases i <;> simp [tests,hf,hg,hh]
  have e := p.frame.split a
  change toLin' (C x y z f g h)⁻¹ (tests f g h (p.frame.push a))=a at e
  rw [l,map_zero] at e
  exact e.symm

variable [Finite k]
theorem mem_iff (a : k) :
    shear (p.frame.pull x) (f.comp p.frame.push) a ∈ (p.frame.rep3 H).acts ↔
    shear x f a ∈ H :=
  p.frame.local_mem a p.xy.fx p.push_pull_x (fun q ↦ congrFun (p.tests_eq q) 0)

theorem local_triple (X : t x f ∈ H) (Y : t y g ∈ H) (Z : t z h ∈ H) :
    Triple (p.frame.rep3 H).acts (p.frame.pull x) (p.frame.pull y) (p.frame.pull z)
      (f.comp p.frame.push) (g.comp p.frame.push) (h.comp p.frame.push) where
  toTriangle := p.induced
  X := (p.mem_iff 1).mpr X
  Y := (p.frame.local_mem 1 p.xy.gy p.push_pull_y (fun q ↦ congrFun (p.tests_eq q) 1)).mpr Y
  Z := (p.frame.local_mem 1 p.yz.gy p.push_pull_z (fun q ↦ congrFun (p.tests_eq q) 2)).mpr Z
  span := p.span
  detect := p.detects

theorem not_thin (X : t x f ∈ H) (Y : t y g ∈ H) (Z : t z h ∈ H) : ¬ Thin H x f := by
  intro s
  have un : Thin (p.frame.rep3 H).acts (p.frame.pull x) (f.comp p.frame.push) :=
    fun a q ↦ s a ((p.mem_iff a).mp q)
  have triple := p.local_triple X Y Z
  have e : p.frame.pull x=Rep3.e k := (congrArg p.frame.pull p.push_x.symm).trans (p.frame.split _)
  rw [e,p.f_eq] at un triple
  exact Rep3.not_thin triple un

end Triangle

end BUFM.Dwork.Pencils.Dyad
end


end
