import CoreBatch10546
import CoreBatch00110
import CoreBatch10536
import Mathlib.LinearAlgebra.Eigenspace.Basic


-- DyadCurve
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}

def Quad (U : L → k) : Prop := ∃ a b c : k, ∀ s : L, U s = a+b*s+c*(s:k)^2

namespace Quad

variable {U V : L → k}

theorem prod (a b c d e : k) :
    Quad (L:=L) (fun s ↦ (a+b*s)*c*(d+e*s)) :=
  ⟨a*c*d,b*c*d+a*c*e,b*c*e,fun _ ↦ by ring⟩

theorem sub (q : Quad U) (q' : Quad V) : Quad (fun s ↦ U s-V s) := by
  obtain ⟨a,b,c,h⟩ := q
  obtain ⟨d,e,f,i⟩ := q'
  exact ⟨a-d,b-e,c-f,fun s ↦ by dsimp;rw [h,i];ring⟩

theorem map (q : Quad U) (fix : ∀ s ∈ L, σ s=s) : Quad (fun s ↦ σ (U s)) := by
  obtain ⟨a,b,c,h⟩ := q
  refine ⟨σ a,σ b,σ c,fun s ↦ ?_⟩
  dsimp
  rw [h,map_add,map_add,map_mul,map_mul,map_pow,fix _ s.property]

theorem slope {a b c x y : k} (h : a+b*x+c*x^2=0)
    (i : a+b*y+c*y^2=0) (n : x ≠ y) : b+c*(x+y)=0 := by
  apply (mul_eq_zero.mp (show (x-y)*(b+c*(x+y))=0 by linear_combination h-i)).resolve_left
  exact sub_ne_zero.mpr n

theorem roots [Fintype L] (q : Quad U) (u : ∃ s, U s≠0) :
    (Finset.univ.filter (fun s ↦ U s=0)).card ≤ 2 := by
  by_contra! j
  obtain ⟨a,b,c,h⟩ := q
  obtain ⟨s,ds⟩ := u
  obtain ⟨x,y,z,X,Y,Z,p,r,t⟩ := Finset.two_lt_card_iff.mp j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,h] at X Y Z
  have d := slope X Y (fun e ↦ p (Subtype.ext e))
  have e := slope X Z (fun e ↦ r (Subtype.ext e))
  have n : c=0 := (mul_eq_zero.mp (show c*((y:k)-z)=0 by linear_combination d-e)).resolve_right
    (sub_ne_zero.mpr (fun w ↦ t (Subtype.ext w)))
  rw [n,zero_mul,add_zero] at d
  rw [n,d,zero_mul,zero_mul,add_zero,add_zero] at X
  exact ds (by rw [h,d,n,X,zero_mul,zero_mul,add_zero,add_zero])

theorem cover [Finite k] (large : 4 < Nat.card L)
    (a : Quad U) (b : Quad V) (cover : ∀ s, U s=0 ∨ V s=0) :
    U 0=0 ∨ V 1=0 := by
  by_contra! bad
  letI := Fintype.ofFinite L
  have m := a.roots ⟨0,bad.1⟩
  have n := b.roots ⟨1,bad.2⟩
  have s := Finset.card_union_le (Finset.univ.filter (fun s ↦ U s=0))
    (Finset.univ.filter (fun s ↦ V s=0))
  rw [← Finset.filter_or,Finset.filter_true_of_mem (fun s _ ↦ cover s),Finset.card_univ] at s
  rw [Nat.card_eq_fintype_card] at large
  omega

end Quad

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadOrbit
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}

structure Orbit (ρ : G →* Module.End k E) where
  x : E
  f : Dual k E
  fx : f x = 0
  gen : t x f ∈ MonoidHom.mrange ρ

namespace Orbit
variable (o : Orbit ρ)

def X (i : G) := ρ i o.x
def F (i : G) := o.f.comp (ρ i⁻¹)
def a (i j : G) := o.F i (o.X j)
def w (i j : G) := o.a i j * o.a j i
def c (i j l : G) := o.a i j * o.a j l * o.a l i
def Over (L : Subfield k) : Prop :=
  ∀ s : k, s ∈ L ↔ shear o.x o.f s ∈ MonoidHom.mrange ρ

theorem X_one : o.X 1 = o.x := by rw [X,map_one];rfl
theorem F_one : o.F 1 = o.f := by rw [F,inv_one,map_one];rfl

theorem edge (i j : G) : o.a i j = o.f (ρ (i⁻¹*j) o.x) := by
  rw [a,F,X,LinearMap.comp_apply,map_mul,Module.End.mul_apply]

theorem diag (i : G) : o.F i (o.X i) = 0 := by
  change o.a i i=0
  rw [o.edge,inv_mul_cancel,map_one,Module.End.one_apply,o.fx]

theorem X_mul (i j : G) : o.X (i*j)=ρ i (o.X j) := by
  rw [X,X,map_mul,Module.End.mul_apply]

theorem F_mul (i j : G) (v : E) : o.F (i*j) v=o.F j (ρ i⁻¹ v) := by
  simp only [F,_root_.mul_inv_rev,map_mul,LinearMap.comp_apply,Module.End.mul_apply]

theorem conjugate (i : G) (s : k) :
    shear (o.X i) (o.F i) s = ρ i * shear o.x o.f s * ρ i⁻¹ := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply,Module.End.mul_apply,shear_apply,shear_apply,map_add,map_smul,
    ← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  rfl

theorem mem_iff (i : G) (s : k) :
    shear (o.X i) (o.F i) s ∈ MonoidHom.mrange ρ ↔ shear o.x o.f s ∈ MonoidHom.mrange ρ := by
  rw [o.conjugate]
  constructor
  · rintro ⟨h,he⟩
    refine ⟨i⁻¹*h*i,?_⟩
    rw [map_mul,map_mul,he,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel,map_one,
      one_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  rintro ⟨h,he⟩
  exact ⟨i*h*i⁻¹,by rw [map_mul,map_mul,he]⟩

theorem member (i : G) : t (o.X i) (o.F i) ∈ MonoidHom.mrange ρ :=
  (o.mem_iff i 1).mpr o.gen

theorem w_symm (i j : G) : o.w i j=o.w j i := mul_comm _ _

theorem cycle (i j l : G) : o.c i j l=o.c j l i := by
  unfold c
  ring

theorem weights [Finite k] (e : o.Over L) (many : 4 ≤ Nat.card L) (i j : G) : o.w i j ∈ L := by
  by_cases h : o.w i j=0
  · rw [h]
    exact L.zero_mem
  have l : Link (o.X i) (o.X j) (o.F i) (o.F j) :=
    ⟨o.diag _,o.diag _,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
  obtain ⟨K,eq,p⟩ := l.field (o.member i) (o.member j)
  have d : K=L := SetLike.ext fun s ↦ (eq s).trans ((o.mem_iff i s).trans (e s).symm)
  subst K
  exact p many

theorem reverse {i : G} {s : k} {g : G}
    (m : ρ g = shear (o.X i) (o.F i) s) : ρ g⁻¹ = ρ g := by
  have d : ρ g * ρ g=1 := by
    rw [m]
    apply LinearMap.ext
    intro v
    rw [Module.End.mul_apply,shear_apply,shear_apply,map_add,map_smul,o.diag,smul_zero,
      add_zero,add_assoc,← add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero,
      Module.End.one_apply]
  rw [← mul_one (ρ g⁻¹),← d,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem left {i : G} {s : k} {g : G}
    (m : ρ g = shear (o.X i) (o.F i) s) (M j h : G) :
    o.a (M*(g*j)) h = o.a (M*j) h + o.a j i * o.a (M*i) h * s := by
  simp only [a,F_mul,o.reverse m,m,shear_apply,map_add,map_smul,smul_eq_mul]
  ring

theorem right {i : G} {s : k} {g : G}
    (m : ρ g = shear (o.X i) (o.F i) s) (M j h : G) :
    o.a h (M*(g*j)) = o.a h (M*j) + o.a h (M*i) * o.a i j * s := by
  simp only [a,X_mul,m,shear_apply,map_add,map_smul,smul_eq_mul]
  ring

end Orbit

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadPolarity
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
namespace Orbit
variable (o : Orbit ρ) [Finite k]

theorem enlarge {i j l : G} (p : Triangle (o.X i) (o.X j) (o.X l) (o.F i) (o.F j) (o.F l)) :
    ∃ L : Subfield k, o.Over L ∧ 4 ≤ Nat.card L := by
  obtain ⟨L,e,_⟩ := p.xy.field (o.member i) (o.member j)
  refine ⟨L,fun s ↦ (e s).trans (o.mem_iff i s),?_⟩
  have h := p.not_thin (o.member i) (o.member j) (o.member l)
  unfold Thin at h
  push_neg at h
  obtain ⟨a,m,n,u⟩ := h
  let b : L := ⟨a,(e _).mpr m⟩
  have x : b ≠ 0 := fun y ↦ n (congrArg Subtype.val y)
  have y : b ≠ 1 := fun z ↦ u (congrArg Subtype.val z)
  have z : b+1 ≠ 0 := by
    intro e
    have t : a+1=0 := congrArg Subtype.val e
    rw [← CharTwo.sub_eq_add,sub_eq_zero] at t
    exact u t
  letI := Fintype.ofFinite L
  have c := Finset.card_le_univ ({b+1,b,1,0} : Finset L)
  rw [Nat.card_eq_fintype_card]
  simpa [Finset.card_insert_of_not_mem,z,x,y] using c

theorem polarized (e : o.Over L) (many : 4 ≤ Nat.card L)
    (fix : ∀ s ∈ L, σ s=s) (j h i : G) :
    σ (o.c j h i)=o.c j h i ∨ σ (o.c j h i)=o.c j i h := by
  obtain ⟨g,m⟩ := o.member i
  change ρ g = shear (o.X i) (o.F i) 1 at m
  have a := o.left m 1 j h
  have b := o.right m 1 j h
  simp only [one_mul,mul_one] at a b
  have sw : o.c j h i + o.c j i h =
      o.w (g*j) h - o.w j h - o.w j i * o.w i h := by
    simp only [w,c,a,b]
    ring
  have pr : o.c j h i * o.c j i h = o.w j h * o.w j i * o.w i h := by unfold w c;ring
  have fw (r t) := fix _ (o.weights e many r t)
  have s : σ (o.c j h i) + σ (o.c j i h) = o.c j h i + o.c j i h := by
    rw [← map_add,sw,map_sub,map_sub,map_mul,fw,fw,fw,fw]
  have d : σ (o.c j h i) * σ (o.c j i h) = o.c j h i * o.c j i h := by
    rw [← map_mul,pr,map_mul,map_mul,fw,fw,fw]
  rw [← sub_eq_zero,← sub_eq_zero (a:=σ (o.c j h i)) (b:=o.c j i h),← mul_eq_zero]
  linear_combination σ (o.c j h i)*s-d

theorem varying {i : G} {u : L → G}
    (m : ∀ s, ρ (u s)=shear (o.X i) (o.F i) s) (M j h l : G) :
    Quad (fun s ↦ o.c (M*(u s*j)) h l) := by
  simp only [c,o.left (m _),o.right (m _)]
  exact Quad.prod _ _ _ _ _

def Adv (σ : k →+* k) (M N O : G) : Prop :=
  ∀ j h l, σ (o.c j h l) ≠ o.c j h l →
    σ (o.c (M*j) (N*h) (O*l)) = o.c (M*j) (O*l) (N*h)

def passes (σ : k →+* k) : Submonoid G where
  carrier := {t | ∀ M N O, o.Adv σ M N O → o.Adv σ (M*t) N O}
  one_mem' := fun M _ _ h ↦ by rwa [mul_one]
  mul_mem' := fun {a b} ha hb M N O h ↦ by
    rw [← mul_assoc]
    exact hb _ _ _ (ha _ _ _ h)

theorem rotate {M N O : G} (h : o.Adv σ M N O) : o.Adv σ N O M := by
  intro j k l d
  rw [o.cycle (N*j),o.cycle (O*k),o.cycle (N*j)]
  apply h l j k
  rwa [o.cycle l]

theorem identity (e : o.Over L) (many : 4 ≤ Nat.card L)
    (fix : ∀ s ∈ L, σ s=s) : o.Adv σ 1 1 1 := by
  intro j h i d
  simp only [one_mul]
  exact (o.polarized e many fix j h i).resolve_left d

end Orbit
end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadUniform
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
namespace Orbit
variable (o : Orbit ρ) [Finite k]

def Spans : Prop := ∀ U : Submonoid G,
    (∀ i g : G, ρ g=t (o.X i) (o.F i) → g ∈ U) → U=⊤

theorem pass (inj : Injective ρ) (e : o.Over L) (many : 4 < Nat.card L)
    (fix : ∀ s ∈ L, σ s=s) (i g : G)
    (eg : ρ g=t (o.X i) (o.F i)) : g ∈ o.passes σ := by
  have h (s : L) : ∃ u, ρ u=shear (o.X i) (o.F i) s :=
    (o.mem_iff i s).mpr ((e s).mp s.property)
  choose u hu using h
  have z : u 0=1 := inj (by rw [hu,map_one];simp [shear])
  have l : u 1=g := inj (by rw [hu,eg];rfl)
  intro M N O adv j h k ne
  have q : Quad (fun s ↦ o.c (u s*j) h k) := by
    simpa only [one_mul] using o.varying hu 1 j h k
  have v := o.varying hu M j (N*h) (O*k)
  have w := o.varying hu M j (O*k) (N*h)
  have c := Quad.cover many ((q.map fix).sub q) ((v.map fix).sub w)
  simp only [sub_eq_zero] at c
  have r := c (fun s ↦ or_iff_not_imp_left.mpr (adv (u s*j) h k))
  rw [z,l,one_mul] at r
  simpa only [mul_assoc M g j] using r.resolve_left ne

theorem advance (inj : Injective ρ) (sp : o.Spans) (e : o.Over L) (many : 4 < Nat.card L)
    (fix : ∀ s ∈ L, σ s=s) (M N O : G) : o.Adv σ M N O := by
  have a (g : G) : g ∈ o.passes σ := by
    rw [sp _ (o.pass inj e many fix)]
    exact Submonoid.mem_top _
  have b (g X Y : G) (h : o.Adv σ 1 X Y) : o.Adv σ g X Y := by
    have v := a g
    change ∀ M N O, o.Adv σ M N O → o.Adv σ (M*g) N O at v
    simpa only [one_mul] using v 1 _ _ h
  exact o.rotate (b O _ _ (o.rotate (b N _ _ (o.rotate (b M _ _ (o.identity e many.le fix))))))

theorem uniform (inj : Injective ρ) (sp : o.Spans) (e : o.Over L) (many : 4 < Nat.card L)
    (fix : ∀ s ∈ L, σ s=s) :
    (∀ i j h, σ (o.c i j h)=o.c i j h) ∨ (∀ i j h, σ (o.c i j h)=o.c i h j) := by
  by_cases a : ∀ i j h, σ (o.c i j h)=o.c i j h
  · exact .inl a
  push_neg at a
  obtain ⟨i,j,h,ne⟩ := a
  refine .inr fun r s t ↦ ?_
  have q := o.advance inj sp e many fix (r*i⁻¹) (s*j⁻¹) (t*h⁻¹) i j h ne
  simpa only [inv_mul_cancel_right] using q

end Orbit
end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadEigen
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
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}

theorem eigenbasis (p : Pair A B j b m) :
    ∃ e : Basis ι k (ι → k), ∀ i, action B (e i) = b i • e i := by
  have h (i : ι) := (Dwork.spectrum p.roots (b i)).mpr ⟨i,rfl⟩
  unfold Eigen at h
  choose v nv ev using h
  have t (i) : (action B).HasEigenvector (b i) (v i) :=
    ⟨Module.End.mem_eigenspace_iff.mpr ((act B _).trans (ev i)),nv i⟩
  letI : Nonempty ι := ⟨j⟩
  have lin := Module.End.eigenvectors_linearIndependent' (action B) b p.distinct v t
  have card : Fintype.card ι=finrank k (ι→k) := by simp
  refine ⟨basisOfLinearIndependentOfCardEqFinrank lin card,fun i ↦ ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank,act,ev]

theorem dual_eigen {e : Basis ι k (ι → k)} (v : ∀ i, action B (e i)=b i • e i)
    (i : ι) (q : ι → k) : e.coord i (action B q)=b i * e.coord i q := by
  have eq : (e.coord i).comp (action B)=b i • e.coord i := by
    apply e.ext
    intro j
    by_cases h : j=i
    · subst j
      rw [LinearMap.comp_apply,v,map_smul,LinearMap.smul_apply]
    simp [LinearMap.comp_apply,v,Basis.coord_apply,h]
  exact DFunLike.congr_fun eq q

theorem act_pow {v : ι → k} {s : k} (ev : action B v=s • v) (n : ℕ) :
    action (B^n) v=s^n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',map_mul,Module.End.mul_apply,ih,map_smul,ev,smul_smul,pow_succ]

theorem val_pow {L : Dual k (ι → k)} {s : k} (ev : ∀ q, L (action B q)=s*L q)
    (q : ι → k) (n : ℕ) : L (action (B^n) q)=s^n * L q := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',map_mul,Module.End.mul_apply,ev,ih,← mul_assoc,pow_succ']

theorem moved_form (p : Pair A B j b m)
    (E : action (B*A⁻¹)=t x f) (fx : f x=0)
    {e : Basis ι k (ι → k)} (v : ∀ i, action B (e i)=b i • e i) (i : ι) :
    f (e i) ≠ 0 := by
  intro m
  have eA : action A (e i) = b i • e i := by
    have eq : action (B*A⁻¹) (action A (e i))=b i • e i := by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,v]
    rw [E] at eq
    rw [← t_twice fx (action A (e i)),eq,t_apply,map_smul,m,smul_zero,zero_smul,add_zero]
  have s := act_pow eA (2^Fintype.card ι)
  rw [p.two_power,map_one,Module.End.one_apply] at s
  apply p.separate i
  exact Rep3.power_one (smul_left_injective k (e.ne_zero i) (s.symm.trans (one_smul k _).symm))

theorem moved_center (p : Pair A B j b m)
    (E : action (B*A⁻¹)=t x f)
    {e : Basis ι k (ι → k)} (v : ∀ i, action B (e i)=b i • e i) (i : ι) :
    e.coord i x ≠ 0 := by
  intro m
  have eA (q) : e.coord i (action A q) = b i * e.coord i q := by
    rw [← dual_eigen v,← inv_mul_cancel_right B A, map_mul,Module.End.mul_apply,
      E,t_apply,map_add,map_smul,m,smul_zero,add_zero]
  have s := val_pow eA (e i) (2^Fintype.card ι)
  rw [p.two_power,map_one,Module.End.one_apply] at s
  apply p.separate i
  apply Rep3.power_one (n:=Fintype.card ι)
  simpa [Basis.coord_apply] using s.symm

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadSpans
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
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}

abbrev generated (A B : GL ι k) : both A B →* Module.End k (ι → k) :=
  action.comp (both A B).subtype

theorem faithful (A B : GL ι k) : Injective (generated A B) :=
  action_injective.comp (both A B).subtype_injective

def one_step (A B : GL ι k) : both A B := ⟨B,second_mem _ _⟩

def jump (A B : GL ι k) : both A B :=
  ⟨B*A⁻¹,(both A B).mul_mem (second_mem _ _) ((both A B).inv_mem (first_mem _ _))⟩

theorem start (p : Pair A B j b m) :
    ∃ o : Orbit (generated A B), action (B*A⁻¹)=t o.x o.f := by
  obtain ⟨x,f,fx,h⟩ := decomp p.transvection
  have e : action (B*A⁻¹) = t x f := LinearMap.ext (fun v ↦ (h v).trans (t_apply _ _ _).symm)
  exact ⟨⟨x,f,fx,jump A B,e⟩,e⟩

def closed {G : Type u} [Group G] [Finite G] (U : Submonoid G) : Subgroup G where
  toSubmonoid := U
  inv_mem' := by
    intro x hx
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos x).ne'
    have a := pow_orderOf_eq_one x
    rw [e,pow_succ] at a
    rw [← eq_inv_of_mul_eq_one_left a]
    exact U.pow_mem hx _

theorem generates (p : Pair A B j b m) (odd : Odd m)
    (U : Subgroup (GL ι k))
    (h : ∀ i : ℕ, B^i*(B*A⁻¹)*(B^i)⁻¹ ∈ U) : both A B ≤ U := by
  have a := normal_generates h p.two_power p.odd_power
    ((Nat.coprime_two_right.mpr odd).pow_right _)
  refine (Subgroup.closure_le _).mpr ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|hx
  · exact a.1
  exact Set.mem_singleton_iff.mp hx ▸ a.2

theorem spans [Finite k] (p : Pair A B j b m) (odd : Odd m)
    (o : Orbit (generated A B)) (e : action (B*A⁻¹)=t o.x o.f) : o.Spans := by
  intro U h
  let V := (closed U).map (both A B).subtype
  have l : both A B ≤ V := by
    apply generates p odd
    intro i
    let r := (one_step A B)^i
    refine Subgroup.mem_map.mpr ⟨r*jump A B*r⁻¹,h r _ ?_,rfl⟩
    rw [map_mul,map_mul,t,o.conjugate]
    change generated A B r * action (B*A⁻¹) * _=_
    rw [e]
    rfl
  refine top_unique fun x _ ↦ ?_
  obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp (l x.property)
  exact (show y=x from Subtype.ext ey) ▸ (show y ∈ U from hy)

theorem coefficients (p : Pair A B j b m)
    (o : Orbit (generated A B)) (e : action (B*A⁻¹)=t o.x o.f) :
    ∃ r : ι → k, (∀ i, r i ≠ 0) ∧ ∀ n : ℕ,
      o.f (generated A B ((one_step A B)^n) o.x) = ∑ i, r i*(b i)^n := by
  obtain ⟨v,hv⟩ := eigenbasis p
  refine ⟨fun i ↦ v.coord i o.x * o.f (v i), fun i ↦
    mul_ne_zero (moved_center p e hv i) (moved_form p e o.fx hv i), fun n ↦ ?_⟩
  change o.f (action (B^n) o.x) = _
  conv_lhs => rw [← v.sum_repr o.x]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [map_smul,act_pow (hv i),map_smul,map_smul,Basis.coord_apply,smul_eq_mul,smul_eq_mul]
  ring

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadSequence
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
variable {m : ℕ} [NeZero m]

def wt (u : ZMod m → k) (i : ZMod m) := u i*u (-i)
def Good (u : ZMod m → k) (i : ZMod m) := wt u i ≠ 0 ∧ wt u i ≠ 1
def cycle (u : ZMod m → k) (i j : ZMod m) := u i*u j*u (-(i+j))
def back (u : ZMod m → k) (i j : ZMod m) := u (-i)*u (-j)*u (i+j)

def path (B : G) (i : ZMod m) := B^i.val

theorem path_zero (B : G) : path B (0 : ZMod m)=1 := by simp [path]

theorem path_add {B : G} (p : B^m=1) (i j : ZMod m) : path B (i+j)=path B i*path B j := by
  rw [path,path,path,ZMod.val_add,← pow_add,← pow_mod_orderOf B ((i.val+j.val)%m),
    Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one p),pow_mod_orderOf]

theorem path_sub {B : G} (p : B^m=1) (i j : ZMod m) :
    path B (j-i)=(path B i)⁻¹*path B j := by
  rw [← mul_right_inj (path B i),← path_add p,add_sub_cancel, mul_inv_cancel_left]

namespace Orbit
variable (o : Orbit ρ) {B : G} (p : B^m=1)

def seq (B : G) (i : ZMod m) := o.f (ρ (path B i) o.x)

include p

theorem value (i j : ZMod m) :
    o.a (path B i) (path B j) = o.seq B (j-i) := by rw [edge,seq,path_sub p]

theorem pair (i : ZMod m) : o.w (path B (0:ZMod m)) (path B i) = wt (o.seq B) i := by
  rw [w,o.value p,o.value p,sub_zero,zero_sub,wt]

theorem triple (i j : ZMod m) :
    o.c (path B (0:ZMod m)) (path B i) (path B (i+j)) = Dyad.cycle (o.seq B) i j := by
  rw [c,o.value p,o.value p,o.value p,sub_zero,zero_sub,add_sub_cancel_left,Dyad.cycle]

theorem rev_triple (i j : ZMod m) :
    o.c (path B (0:ZMod m)) (path B (i+j)) (path B i) = back (o.seq B) i j := by
  rw [c,o.value p,o.value p,o.value p,sub_zero,zero_sub,
    show i-(i+j)= -j by abel,back]
  ring

theorem tri {i j : ZMod m}
    (a : Good (o.seq B) i) (b : Good (o.seq B) j) (d : Good (o.seq B) (i+j))
    (ne : (Dyad.cycle (o.seq B) i j)^9 ≠ (back (o.seq B) i j)^9) :
    Triangle (o.X (path B (0:ZMod m))) (o.X (path B i)) (o.X (path B (i+j)))
      (o.F (path B (0:ZMod m))) (o.F (path B i)) (o.F (path B (i+j))) := by
  let t := path B (0:ZMod m)
  let r := path B i
  let s := path B (i+j)
  have rs : o.w r s=wt (o.seq B) j := by
    rw [w,show r=path B i from rfl,show s=path B (i+j) from rfl,o.value p,o.value p,
      add_sub_cancel_left,show i-(i+j)= -j by abel,wt]
  have st : o.w s t=wt (o.seq B) (i+j) := (o.w_symm _ _).trans (o.pair p _)
  have l (r s : G) (w : o.w r s ≠ 0) : Link (o.X r) (o.X s) (o.F r) (o.F s) :=
    ⟨o.diag _,o.diag _,left_ne_zero_of_mul w,right_ne_zero_of_mul w⟩
  refine ⟨l t r ((o.pair p i).trans_ne a.1),l r s (rs.trans_ne b.1),l s t (st.trans_ne d.1),
    (o.pair p i).trans_ne a.2,rs.trans_ne b.2,st.trans_ne d.2,?_⟩
  rw [← o.triple p,← o.rev_triple p] at ne
  rw [mul_comm _ (o.F (path B (0:ZMod m)) _),mul_comm (o.F (path B i) _),
    ← mul_assoc]
  exact ne
end Orbit

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadRatio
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
variable {m : ℕ} [NeZero m]

def Dense (P : ZMod m → Prop) : Prop :=
  ∀ i j k, ∃ r, P r ∧ P (r+i) ∧ P (r+j) ∧ P (r+k)

structure Matches (P : ZMod m → Prop) (b d : ZMod m → k) : Prop where
  many : Dense P
  ok : ∀ i, P i → wt b i ≠ 0
  same : ∀ i, wt b i = wt d i
  tri : ∀ i j, cycle b i j = cycle d i j

def ratio (b d : ZMod m → k) (i : ZMod m) := b i / d i

namespace Matches
variable {P : ZMod m → Prop} {b d : ZMod m → k} (p : Matches P b d)
  {s t i : ZMod m}
include p

theorem nonzero (a : P s) : b s ≠ 0 ∧ d s ≠ 0 := by
  have j := p.ok s a
  have w := p.same s
  rw [w] at j
  exact ⟨left_ne_zero_of_mul (p.ok s a),left_ne_zero_of_mul j⟩

theorem ratio_ne (a : P s) : ratio b d s ≠ 0 :=
  div_ne_zero (p.nonzero a).1 (p.nonzero a).2

theorem shift (a : P s) (t : P (s+i)) :
    b i * ratio b d s = d i * ratio b d (s+i) := by
  have h := p.tri s i
  have g := p.same (s+i)
  unfold cycle at h
  unfold wt at g
  have n : b (-(s+i))≠0 := right_ne_zero_of_mul (p.ok _ t)
  have u := (p.nonzero a).2
  have v := (p.nonzero t).2
  unfold ratio
  field_simp
  apply mul_right_cancel₀ n
  linear_combination d (s+i)*h - d s*d i*g

theorem multiplicative (a : P s) (c : P i) (t : P (s+i)) :
    ratio b d (s+i) = ratio b d s * ratio b d i := by
  apply mul_left_cancel₀ (p.nonzero c).2
  rw [← p.shift a t,mul_left_comm,show d i*ratio b d i=b i by
    rw [ratio,mul_div_cancel₀ _ (p.nonzero c).2],mul_comm]

theorem common (a : P s) (a' : P (s+i)) (c : P t) (c' : P (t+i))
    (j : P (t+(s+i))) :
    ratio b d (s+i)/ratio b d s = ratio b d (t+i)/ratio b d t := by
  rw [div_eq_div_iff (p.ratio_ne a) (p.ratio_ne c),mul_comm _ (ratio b d t),
    ← p.multiplicative c a' j,mul_comm _ (ratio b d s),
    ← p.multiplicative a c' (by rwa [← add_assoc,add_comm s,add_assoc])]
  rw [← add_assoc,add_comm t,add_assoc]

theorem unique (a : P s) (a' : P (s+i)) (c : P t) (c' : P (t+i)) :
    ratio b d (s+i)/ratio b d s = ratio b d (t+i)/ratio b d t := by
  obtain ⟨r,r0,r1,u,v⟩ := p.many i (s+i) (t+i)
  exact (p.common a a' r0 r1 u).trans (p.common c c' r0 r1 v).symm
end Matches

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadCharacter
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
variable {m : ℕ} [NeZero m]

namespace Matches
variable {P : ZMod m → Prop} {b d : ZMod m → k}

theorem character (p : Matches P b d) :
    ∃ q : k, q^m=1 ∧ ∀ i, b i = q ^ i.val * d i := by
  have h (i) : ∃ s, P s ∧ P (s+i) := by
    obtain ⟨r,a,c,_⟩ := p.many i 0 0
    exact ⟨r,a,c⟩
  choose s hs using h
  let χ (i) := ratio b d (s i+i)/ratio b d (s i)
  have val (i t : ZMod m) (a : P t) (j : P (t+i)) :
      χ i = ratio b d (t+i)/ratio b d t := p.unique (hs i).1 (hs i).2 a j
  have add (i j) : χ (i+j)=χ i*χ j := by
    obtain ⟨t,a,c,e,_⟩ := p.many i (i+j) 0
    rw [val _ t a e,val _ t a c,val _ _ c (by rwa [add_assoc]),← add_assoc]
    have n := p.ratio_ne c
    have m := p.ratio_ne a
    field_simp
    ring
  have z : χ 0=1 := by
    rw [val _ _ (hs 0).1 (hs 0).2,add_zero,div_self (p.ratio_ne (hs 0).1)]
  have cast (l : ℕ) : χ (l:ZMod m)=χ 1^l := by
    induction l with
    | zero => rw [Nat.cast_zero,pow_zero,z]
    | succ l ih => rw [Nat.cast_succ,add,ih,pow_succ]
  refine ⟨χ 1,by rw [← cast,ZMod.natCast_self,z],fun i ↦ ?_⟩
  rw [← cast,ZMod.natCast_zmod_val,val i _ (hs i).1 (hs i).2,div_mul_eq_mul_div,
    eq_div_iff (p.ratio_ne (hs i).1),p.shift (hs i).1 (hs i).2,mul_comm]

end Matches

namespace Orbit
variable (o : Orbit ρ) {B : G} (p : B^m=1) [Finite k]
include p

theorem value_character (inj : Injective ρ) (sp : o.Spans)
    (e : o.Over L) (many : 4 < Nat.card L) (fix : ∀ s ∈ L, σ s=s)
    (den : Dense (Good (o.seq B : ZMod m → k))) :
    ∃ q : k, q^m=1 ∧
      ((∀ i : ZMod m, σ (o.seq B i)=q^i.val*o.seq B i) ∨
       (∀ i : ZMod m, σ (o.seq B i)=q^i.val*o.seq B (-i))) := by
  let u := (o.seq B : ZMod m → k)
  let b (i) := σ (u i)
  have w (i : ZMod m) : wt b i = wt u i := by
    change σ (u i)*σ (u (-i))=_
    rw [← map_mul]
    apply fix
    change wt (o.seq B) i ∈ L
    rw [← o.pair p]
    exact o.weights e many.le _ _
  have n (i) (a : Good u i) : wt b i ≠ 0 := (w i).trans_ne a.1
  have cyc (i j) : Dyad.cycle b i j=σ (o.c (path B (0:ZMod m)) (path B i) (path B (i+j))) := by
    rw [o.triple p,Dyad.cycle,Dyad.cycle,map_mul,map_mul]
  rcases o.uniform inj sp e many fix with h|h
  · have d : Matches (Good u) b u := by
      refine ⟨den,n,w,fun i j ↦ ?_⟩
      rw [cyc,h,o.triple p]
    obtain ⟨q,qm,hq⟩ := d.character
    exact ⟨q,qm,.inl hq⟩
  have d : Matches (Good u) b (fun i ↦ u (-i)) := by
    refine ⟨den,n,fun i ↦ ?_,fun i j ↦ ?_⟩
    · rw [w]
      simp only [wt,neg_neg,mul_comm]
    rw [cyc,h,o.rev_triple p]
    simp only [Dyad.cycle,back,neg_neg,u]
  obtain ⟨q,qm,hq⟩ := d.character
  exact ⟨q,qm,.inr hq⟩
end Orbit

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadCompare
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
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}

open Polynomial

theorem compare_values {a b c d : ι → k} (h : ∀ n : ℕ, ∑ i, c i*a i^n=∑ j, d j*b j^n)
    (f : k[X]) : ∑ i, c i*f.eval (a i) = ∑ j, d j*f.eval (b j) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval_add,mul_add,Finset.sum_add_distrib,hf,hg]
  | monomial n s =>
    simp only [eval_monomial]
    simp_rw [mul_left_comm _ s]
    rw [← Finset.mul_sum,← Finset.mul_sum,h]

theorem frequencies {a b c d : ι → k} (iA : Injective a) (nC : ∀ i, c i≠0)
    (h : ∀ n : ℕ, ∑ i, c i*a i^n=∑ j, d j*b j^n) (i : ι) :
    ∃ j, a i=b j := by
  by_contra! n
  let P : k[X] := ∏ j ∈ Finset.univ.erase i, (X-C (a j))
  let Q : k[X] := ∏ j, (X-C (b j))
  have p : P.eval (a i) ≠ 0 := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_ne_zero_iff]
    exact fun j hj ↦ sub_ne_zero.mpr (iA.ne (Finset.ne_of_mem_erase hj).symm)
  have q : Q.eval (a i) ≠ 0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_ne_zero_iff]
    exact fun j _ ↦ sub_ne_zero.mpr (n j)
  have r (j : ι) (hj : j≠i) : P.eval (a j)=0 := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff]
    exact ⟨j,by simp [hj],sub_self _⟩
  have s (j : ι) : Q.eval (b j)=0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff]
    exact ⟨j,Finset.mem_univ _,sub_self _⟩
  have e := compare_values h (P*Q)
  simp only [eval_mul,s,mul_zero,Finset.sum_const_zero] at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj ↦ by rw [r _ hj,zero_mul,mul_zero])] at e
  exact mul_ne_zero (nC i) (mul_ne_zero p q) e

theorem compare_prod {a b c d : ι → k} (iA : Injective a) (nC : ∀ i, c i≠0)
    (h : ∀ n : ℕ, ∑ i, c i*a i^n=∑ j, d j*b j^n) : (∏ i, a i) = ∏ i, b i := by
  choose r e using frequencies iA nC h
  have t : Injective r := fun x y j ↦ iA (by rw [e x,e y,j])
  let E := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨t,rfl⟩)
  exact Fintype.prod_equiv E _ _ e

theorem normalized [NeZero m] {a b c d : ι → k} {q : k} (iA : Injective a) (nC : ∀ i, c i≠0)
    (h : ∀ n : ℕ, ∑ i, c i*a i^n=q^n * ∑ j, d j*b j^n)
    (ha : ∏ i, a i=1) (hb : ∏ i, b i=1) (qm : q^m=1) (co : m.Coprime (Fintype.card ι))
    (i : ι) : ∃ j, a i=b j := by
  have f (n : ℕ) : ∑ i, c i*a i^n=∑ j, d j*(q*b j)^n := by
    rw [h,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow,mul_left_comm]
  have u := compare_prod iA nC f
  rw [ha,Finset.prod_mul_distrib,hb,mul_one,Finset.prod_const,Finset.card_univ] at u
  have l : q ≠ 0 := fun e ↦ by rw [e,zero_pow (NeZero.ne m)] at qm;exact zero_ne_one qm
  have t : q=1 := by
    let z := Units.mk0 q l
    have x : z^m=1 := Units.ext ((Units.val_pow_eq_pow_val z m).trans qm)
    have y : z^Fintype.card ι=1 :=
      Units.ext ((Units.val_pow_eq_pow_val z _).trans u.symm)
    exact congrArg Units.val (two_orders x y co)
  obtain ⟨j,v⟩ := frequencies iA nC f i
  exact ⟨j,by rw [v,t,one_mul]⟩

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadTwist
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
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}

variable [NeZero m] {u : ZMod m → k} {c : ι → k}

def series (b c : ι → k) (i : ZMod m) := ∑ j, c j*b j^i.val

theorem period_cast {q : k} (hq : q^m=1) (n : ℕ) :
    q^(n:ZMod m).val = q^n := by
  rw [ZMod.val_natCast,← pow_mod_orderOf q (n%m),
    Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one hq),pow_mod_orderOf]

theorem period_neg {q : k} (hq : q^m=1) (i : ZMod m) : q^(-i).val=(q^i.val)⁻¹ := by
  have a := period_cast hq (i.val+(-i).val)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_neg_cancel,
    ZMod.val_zero,pow_zero,pow_add] at a
  exact eq_inv_of_mul_eq_one_right a.symm

theorem series_cast (p : ∀ i, b i^m=1) (c : ι → k) (n : ℕ) :
    series b c (n:ZMod m) = ∑ i, c i*b i^n := by
  unfold series
  simp only [period_cast (p _) n]

theorem series_neg (p : ∀ i, b i^m=1) (c : ι → k) (n : ℕ) :
    series b c (-(n:ZMod m)) = ∑ i, c i*(b i)⁻¹^n := by
  unfold series
  simp only [period_neg (p _),period_cast (p _) n,inv_pow]

theorem twist (p : Pair A B j b m) (nc : ∀ i, c i ≠0)
    (co : m.Coprime (Fintype.card ι)) (σ : k →+* k) {q : k} (hq : q^m=1)
    (plus : ∀ i : ZMod m, σ (series b c i)=q^i.val*series b c i) :
    ∀ i, ∃ j, σ (b i)=b j := by
  apply normalized (a:=σ ∘ b) (b:=b) (c:=σ ∘ c) (d:=c) (σ.injective.comp p.distinct)
    (fun i ↦ (_root_.map_ne_zero σ).mpr (nc i)) _ _ p.prod hq co
  · intro n
    have h := plus n
    rw [series_cast p.period,period_cast hq,map_sum] at h
    simpa only [map_mul,map_pow,Function.comp_apply] using h
  simp only [Function.comp_apply,← map_prod,p.prod,map_one]

theorem reverse_twist (p : Pair A B j b m) (nc : ∀ i, c i ≠0)
    (co : m.Coprime (Fintype.card ι)) (σ : k →+* k) {q : k} (hq : q^m=1)
    (minus : ∀ i : ZMod m, σ (series b c i)=q^i.val*series b c (-i)) :
    ∀ i, ∃ j, (σ (b i))⁻¹=b j := by
  have inj : Injective (fun i ↦ (σ (b i))⁻¹) :=
    fun _ _ h ↦ p.distinct (σ.injective (inv_injective h))
  apply normalized (a:=fun i ↦ (σ (b i))⁻¹) (b:=b) (c:=σ ∘ c) (d:=c) inj
    (fun i ↦ (_root_.map_ne_zero σ).mpr (nc i)) _ _ p.prod (q:=q⁻¹) (by rw [inv_pow,hq,inv_one]) co
  · intro n
    have h := minus (-(n:ZMod m))
    rw [neg_neg,series_neg p.period,series_cast p.period,period_neg hq,period_cast hq,map_sum] at h
    simpa only [map_mul,map_pow,map_inv₀,inv_pow,Function.comp_apply] using h
  rw [Finset.prod_inv_distrib,← map_prod,p.prod,map_one,inv_one]

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadNoTwist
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
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ}

theorem subfix [Finite k] {L : Subfield k} (many : 4 < Nat.card L)
    (hk : Nat.card k=2^(2*D.d)) (small : L≠⊤) :
    ∃ s : ℕ, 0<s ∧ s<2*D.d ∧ ∀ x ∈ L, iterateFrobenius k 2 s x=x := by
  letI : CharP L 2 := ⟨fun i ↦ by
    rw [← CharP.cast_eq_zero_iff k 2,← L.subtype_injective.eq_iff (a:=(i:L)) (b:=0),
      map_natCast,map_zero]⟩
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite L
  obtain ⟨s,_,h⟩ := FiniteField.card L 2
  have ns : ¬ Surjective L.subtype := by
    intro hs
    apply small
    refine top_unique fun a _ ↦ ?_
    obtain ⟨y,rfl⟩ := hs a
    exact y.property
  have t := Fintype.card_lt_of_injective_not_surjective _ L.subtype_injective ns
  rw [Nat.card_eq_fintype_card] at many hk
  rw [h,hk,Nat.pow_lt_pow_iff_right (by decide : 1<2)] at t
  refine ⟨s,?_,t,fun x hx ↦ ?_⟩
  · rw [h] at many
    exact Nat.pos_of_ne_zero (by intro u;rw [u,pow_zero] at many;omega)
  rw [iterateFrobenius_def,← h]
  exact (map_pow L.subtype (⟨x,hx⟩:L) _).symm.trans (congrArg L.subtype (FiniteField.pow_card _))

theorem no_inversion {s : ℕ} (ps : 0<s) (ls : s<2*D.d) :
    -(2 : ZMod D.m)^s ≠ 1 := by
  intro h
  have sq : (2 : ZMod D.m)^(2*s)=1 := by
    rw [mul_comm,pow_mul,← neg_sq,h,one_pow]
  let f := ZMod.castHom (show D.t ∣ D.m from dvd_mul_left D.t D.q) (ZMod D.t)
  have he := congrArg f sq
  rw [map_pow,map_ofNat,map_one] at he
  have d := orderOf_dvd_of_pow_eq_one he
  rw [D.second] at d
  have e := Nat.eq_of_dvd_of_lt_two_mul ps.ne' (Nat.dvd_of_mul_dvd_mul_left (by decide) d) ls
  subst s
  exact D.not_unitary h

theorem no_twist (h : IsPrimitiveRoot ζ D.m)
    (p : Pair A B j (D.list e ζ) D.m) {c : ι → k} (nc : ∀ i, c i ≠0)
    {s : ℕ} (ps : 0<s) (ls : s<2*D.d) {q : k} (hq : q^D.m=1)
    (he :
      (∀ i : ZMod D.m, iterateFrobenius k 2 s (series (D.list e ζ) c i)=q^i.val*series (D.list e ζ) c i) ∨
      (∀ i : ZMod D.m, iterateFrobenius k 2 s (series (D.list e ζ) c i)=q^i.val*series (D.list e ζ) c (-i))) :
    False := by
  have co := D.coprime
  rw [← D.dim e] at co
  rcases he with plus|minus
  · apply D.primitive ps ls
    apply D.rigid_roots e h
    intro i
    obtain ⟨l,hl⟩ := twist p nc co _ hq plus i
    refine ⟨l,?_⟩
    rw [← hl,iterateFrobenius_def,← Nat.cast_ofNat (R := ZMod D.m) (n:=2),← Nat.cast_pow,root_mul h]
    rfl
  apply no_inversion D ps ls
  apply D.rigid_roots e h
  intro i
  obtain ⟨l,hl⟩ := reverse_twist p nc co _ hq minus i
  refine ⟨l,?_⟩
  rw [← hl,iterateFrobenius_def,neg_mul,root_neg h,
    ← Nat.cast_ofNat (R := ZMod D.m) (n:=2),← Nat.cast_pow,root_mul h]
  rfl

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadReflection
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
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ}

theorem no_reflection (h : IsPrimitiveRoot ζ D.m)
    {c : ι → k} (nc : ∀ i, c i≠0) {q : k} (hq : q^D.m=1) (l : k)
    (eql : ∀ i : ZMod D.m,
      series (D.list e ζ) c i = q^i.val*(l*series (D.list e ζ) c (-i))) : False := by
  let b := D.list e ζ
  have p (i : ι) : b i ^ D.m=1 := root_period h _
  have s (n : ℕ) : ∑ i, c i*(b i)^n=q^n*∑ j, (l*c j)*(b j)⁻¹^n := by
    have u := eql (n:ZMod D.m)
    rw [period_cast hq,series_cast p,series_neg p,Finset.mul_sum] at u
    simpa only [mul_assoc] using u
  have co := D.coprime
  rw [← D.dim e] at co
  have f := normalized (a:=b) (b:=fun i ↦ (b i)⁻¹) (c:=c) (d:=fun i ↦ l*c i)
    (D.injective e h) nc s (D.product e h)
    (by rw [Finset.prod_inv_distrib,D.product e h,inv_one]) hq co
  have t : (-1 : ZMod D.m)=1 := by
    apply D.rigid_roots e h
    intro i
    obtain ⟨j,m⟩ := f i
    refine ⟨j,?_⟩
    rw [neg_one_mul,root_neg h]
    change b j=(b i)⁻¹
    rw [m,inv_inv]
  have hz : ((2:ℕ):ZMod D.m)=0 := by
    rw [Nat.cast_ofNat,← one_add_one_eq_two,← neg_eq_iff_add_eq_zero]
    exact t
  have le := Nat.le_of_dvd (by decide : 0<2) ((CharP.cast_eq_zero_iff _ D.m _).mp hz)
  have hm := D.size
  unfold Numbers.m at le
  omega

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadFew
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
variable {m : ℕ} [NeZero m]

open Polynomial

def Few {α : Type u} (P : α → Prop) (d : ℕ) : Prop :=
  ∀ s : Finset α, (∀ i ∈ s, P i) → s.card ≤ d

namespace Few
variable {α : Type u} {β : Type w} {P Q : α → Prop} {d e : ℕ}

theorem of_imp (a : Few P d) (h : ∀ i, Q i → P i) : Few Q d :=
  fun s hs ↦ a s fun i hi ↦ h i (hs i hi)

theorem union (a : Few P d) (b : Few Q e) : Few (fun i ↦ P i ∨ Q i) (d+e) := by
  intro s hs
  have u := a (s.filter P) fun i hi ↦ (Finset.mem_filter.mp hi).2
  have v := b (s.filter Q) fun i hi ↦ (Finset.mem_filter.mp hi).2
  have c := Finset.card_union_le (s.filter P) (s.filter Q)
  rw [← Finset.filter_or,Finset.filter_true_of_mem hs] at c
  exact c.trans (Nat.add_le_add u v)

theorem pull (a : Few P d) (f : α → α) (inj : Injective f) :
    Few (fun x ↦ P (f x)) d := by
  intro s hs
  rw [← Finset.card_image_of_injective s inj]
  apply a
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact hs j hj

theorem finite_union {R : β → α → Prop} (a : ∀ j, Few (R j) d) (s : Finset β) :
    Few (fun x ↦ ∃ j ∈ s, R j x) (s.card*d) := by
  induction s using Finset.induction_on with
  | empty =>
    intro t h
    have e : t=∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun i hi ↦ by simpa using h i hi
    simp [e]
  | @insert j s h ih =>
    rw [Finset.card_insert_of_not_mem h,add_mul,one_mul,add_comm]
    exact ((a j).union ih).of_imp fun i e ↦ by simpa using e

theorem witness [Fintype α] (a : Few P d) (h : d<Fintype.card α) : ∃ i, ¬P i := by
  by_contra! b
  exact (not_le.mpr h) (by simpa using a Finset.univ fun i _ ↦ b i)

theorem roots {X : α → k} (inj : Injective X) {f : k[X]} (n : f ≠ 0) (b : f.natDegree≤d) :
    Few (fun i ↦ f.eval (X i) = 0) d := by
  intro s hs
  have l : s.card ≤ f.roots.toFinset.card := Finset.card_le_card_of_injOn X
    (fun i hi ↦ Multiset.mem_toFinset.mpr ((mem_roots n).mpr (hs i hi))) inj.injOn
  exact l.trans (f.roots.toFinset_card_le.trans ((card_roots' f).trans b))

theorem interpolate [Fintype α] (a : Few P d)
    {X : α → k} (inj : Injective X) {f g : k[X]}
    (b : f.natDegree ≤ e) (c : g.natDegree ≤ e)
    (h : d+e < Fintype.card α) (p : ∀ i, ¬P i → f.eval (X i) = g.eval (X i)) :
    f=g := by
  by_contra n
  have l := roots inj (sub_ne_zero.mpr n) ((natDegree_sub_le f g).trans (max_le b c))
  obtain ⟨i,t⟩ := (a.union l).witness h
  exact t (.inr (by rw [eval_sub,p i (fun x ↦ t (.inl x)),sub_self]))

end Few

theorem dense {d : ℕ} {P : ZMod m → Prop}
    (bad : Few (fun i ↦ ¬P i) d) (b : 4*d<m) : Dense P := by
  intro i j k
  have f (x : ZMod m) := bad.pull (·+x) (add_left_injective x)
  obtain ⟨r,h⟩ := (((bad.union (f i)).union (f j)).union (f k)).witness (by rw [ZMod.card];omega)
  push_neg at h
  exact ⟨r,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadLaurent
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
variable {m : ℕ} [NeZero m]

open Polynomial

structure Laurent (u : ZMod m → k) (d : ℕ) where
  X : ZMod m → k
  inj : Injective X
  neutral : X 0=1
  add : ∀ i j, X (i+j) = X i * X j
  a : ℕ
  b : ℕ
  pos : 0<a+b
  width : a+b ≤ d
  P : k[X]
  Q : k[X]
  dp : P.natDegree ≤ d
  dq : Q.natDegree ≤ d
  pn : P.eval 0 ≠ 0
  qn : Q.eval 0 ≠ 0
  evalP : ∀ i, P.eval (X i) = u i * (X i)^a
  evalQ : ∀ i, Q.eval (X i) = u (-i) * (X i)^b

namespace Laurent
variable {u : ZMod m → k} {d : ℕ} (s : Laurent u d)

theorem pow (n : ℕ) : s.X (n:ZMod m) = s.X 1^n := by
  induction n with
  | zero => rw [Nat.cast_zero,s.neutral,pow_zero]
  | succ n ih => rw [Nat.cast_succ,s.add,ih,pow_succ]

theorem period : s.X 1^m=1 := by rw [← s.pow,ZMod.natCast_self,s.neutral]

theorem val (i : ZMod m) : s.X i=s.X 1^i.val := by rw [← s.pow,ZMod.natCast_zmod_val]

theorem nonzero (i : ZMod m) : s.X i ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((s.add i (-i)).symm.trans (by rw [add_neg_cancel,s.neutral]))

include s

theorem bound (z : k) : Few (fun i ↦ wt u i=z) (2*d) := by
  let R := s.P*s.Q - C z * Polynomial.X^(s.a+s.b)
  have n : R ≠ 0 := by
    intro h
    have j := congrArg (Polynomial.eval (0:k)) h
    simp only [R,eval_sub,eval_mul,eval_C,eval_pow,eval_X,zero_pow s.pos.ne',
      mul_zero,sub_zero,eval_zero] at j
    exact mul_ne_zero s.pn s.qn j
  have b : R.natDegree ≤ 2*d := by
    apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) ((natDegree_C_mul_le _ _).trans ?_)
    · have l := s.dp
      have r := s.dq
      omega
    rw [natDegree_X_pow]
    exact s.width.trans (by omega)
  apply (Few.roots s.inj n b).of_imp
  intro i h
  unfold R
  rw [eval_sub,eval_mul,eval_mul,eval_C,eval_pow,eval_X,s.evalP,s.evalQ,
    pow_add,mul_mul_mul_comm,← h,wt,sub_self]

theorem bad : Few (fun i ↦ ¬ Good u i) (4*d) := by
  rw [show 4*d=2*d+2*d by omega]
  exact ((s.bound 0).union (s.bound 1)).of_imp fun i h ↦ by
    unfold Good at h
    exact or_iff_not_imp_left.mpr fun n ↦ Classical.byContradiction fun j ↦ h ⟨n,j⟩

theorem cover (hm : 26*d<m) : Dense (Good u) :=
  dense s.bad (by omega)

theorem many [Finite k] (hm : 26*d<m) (e : ∀ i, wt u i ∈ L) : 4 < Nat.card L := by
  by_contra! n
  letI := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at n
  have t := Few.finite_union (R:=fun z : L ↦ fun i ↦ wt u i=z) (fun z ↦ s.bound z) Finset.univ
  obtain ⟨i,h⟩ := t.witness (by
    rw [Finset.card_univ,ZMod.card]
    exact (Nat.mul_le_mul_right _ n).trans_lt (by omega))
  exact h ⟨⟨_,e i⟩,Finset.mem_univ _,rfl⟩
end Laurent

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadNinth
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

variable {G : Type w} [Group G] {ρ : G →* Module.End k E}
    {x y z : E} {f g h : Dual k E} {L : Subfield k} {σ : k →+* k}
variable {m : ℕ} [NeZero m]
open Polynomial
namespace Laurent
variable {u : ZMod m → k} {d : ℕ} (s : Laurent u d)

def test (x : k) (P Q : k[X]) : k[X] :=
  (C (P.eval x) * P * Q.comp (C x*Polynomial.X))^9

theorem test_deg {P Q : k[X]} (x : k) (p : P.natDegree≤d) (q : Q.natDegree≤d) :
    (test x P Q).natDegree ≤ 18*d := by
  rw [test,natDegree_pow]
  have a := (natDegree_C_mul_le (P.eval x) P).trans p
  have b : (Q.comp (C x*Polynomial.X)).natDegree ≤ d :=
    natDegree_comp_le.trans ((Nat.mul_le_mul q ((natDegree_C_mul_le x Polynomial.X).trans
      (le_of_eq natDegree_X))).trans (by simp))
  exact (Nat.mul_le_mul_left _ (natDegree_mul_le.trans (Nat.add_le_add a b))).trans (by omega)

theorem test_eval (x y : k) (P Q : k[X]) :
    (test x P Q).eval y=(P.eval x*P.eval y*Q.eval (x*y))^9 := by
  simp only [test,eval_pow,eval_mul,eval_C,eval_comp,eval_X]

theorem equality {i j : ZMod m} (h : (cycle u i j)^9=(back u i j)^9) :
    (test (s.X i) s.P s.Q).eval (s.X j)=(test (s.X i) s.Q s.P).eval (s.X j) := by
  rw [test_eval,test_eval,← s.add,s.evalP,s.evalP,s.evalQ,s.evalQ,s.evalQ,s.evalP,
    s.add,mul_pow,mul_pow]
  have e := congrArg (fun r ↦ r * (s.X i^s.a*s.X j^s.a*(s.X i*s.X j)^s.b)^9) h
  simp only [cycle,back,mul_pow] at e ⊢
  convert e using 1 <;> ring

def Fails (u : ZMod m → k) :=
  ∀ i j, Good u i → Good u j → Good u (i+j) → (cycle u i j)^9=(back u i j)^9

theorem first (hm : 26*d<m) (fail : Fails u) (i : ZMod m) (hi : Good u i) :
    (s.P.eval (s.X i))^9=(s.Q.eval (s.X i))^9 := by
  have a := s.bad.union (s.bad.pull (i+·) (add_right_injective i))
  have t : test (s.X i) s.P s.Q=test (s.X i) s.Q s.P := by
    apply a.interpolate s.inj (test_deg _ s.dp s.dq) (test_deg _ s.dq s.dp) (by rw [ZMod.card];omega)
    intro j h
    push_neg at h
    exact s.equality (fail i j hi h.1 h.2)
  have e := congrArg (Polynomial.eval (0:k)) t
  rw [test_eval,test_eval,mul_zero, mul_assoc,mul_assoc (s.Q.eval (s.X i)),mul_comm (s.Q.eval 0),
    mul_pow,mul_pow (s.Q.eval (s.X i))] at e
  exact mul_right_cancel₀ (pow_ne_zero _ (mul_ne_zero s.pn s.qn)) e

theorem ninth (hm : 26*d<m) (fail : Fails u) : s.P^9=s.Q^9 := by
  apply s.bad.interpolate s.inj (e:=9*d)
  · rw [natDegree_pow];exact Nat.mul_le_mul_left _ s.dp
  · rw [natDegree_pow];exact Nat.mul_le_mul_left _ s.dq
  · rw [ZMod.card];omega
  intro i h
  rw [eval_pow,eval_pow]
  exact s.first hm fail i (not_not.mp h)

theorem eq_normalized {P Q : k[X]} (h : P^9=Q^9) (n : P.eval 0≠0) (v : P.eval 0=Q.eval 0) :
    P=Q := by
  have m := geom_sum₂_mul P Q 9
  rw [h,sub_self,mul_eq_zero,sub_eq_zero] at m
  apply m.resolve_left
  intro E
  have t := congrArg (Polynomial.eval (0:k)) E
  simp only [eval_finset_sum,eval_mul,eval_pow,← v,geom_sum₂_self,eval_zero] at t
  have nine : ((9:ℕ):k)=1 := by
    rw [show (9:ℕ)=2*4+1 by decide,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_add]
  rw [nine,one_mul] at t
  exact pow_ne_zero _ n t

theorem proportional (h : s.P^9=s.Q^9) : C (s.Q.eval 0)*s.P=C (s.P.eval 0)*s.Q := by
  have t := congrArg (Polynomial.eval (0:k)) h
  rw [eval_pow,eval_pow] at t
  apply eq_normalized
  · rw [mul_pow,mul_pow,h,← map_pow,← map_pow,t]
  · rw [eval_mul,eval_C]
    exact mul_ne_zero s.qn s.pn
  rw [eval_mul,eval_mul,eval_C,eval_C,mul_comm]

end Laurent
end BUFM.Dwork.Pencils.Dyad
end


end
