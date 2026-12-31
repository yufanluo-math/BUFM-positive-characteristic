import CoreBatch10622
import CoreBatch10623
import CoreBatch10566
import DPeriodCompare
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import CoreBatch10567


-- CFMonic
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

open Polynomial

variable {A : Type u} [CommRing A] [Nontrivial A] {K : Type v} [Field K]

theorem monic_solution (K : Type v) [Field K] [Algebra A K] [IsAlgClosed K]
    (hi : Function.Injective (algebraMap A K))
    (ha : ∀ x : K, IsIntegral A x → ∃ y, algebraMap A K y=x)
    {n : ℕ} {P : A[X]} (hd : P.natDegree < n) :
    ∃ x, x^n=Polynomial.eval x P := by
  have he : P.degree < ↑n := degree_le_natDegree.trans_lt (by exact_mod_cast hd)
  let Q := X^n-P
  have hQ : Q.Monic := monic_X_pow_sub he
  have hdeg : Q.degree = ↑n := by
    rw [show Q=X^n-P by rfl,degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow];exact he),
      degree_X_pow]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (Q.map (algebraMap A K)) (by
    rw [hQ.degree_map,hdeg];exact_mod_cast (Nat.zero_lt_of_lt hd).ne')
  have ht : IsIntegral A x := ⟨Q,hQ,by rw [←eval_map];exact hx⟩
  obtain ⟨y,rfl⟩ := ha _ ht
  have hy : Polynomial.eval y Q=0 := by
    apply hi
    rw [←eval₂_at_apply,←eval_map,map_zero]
    exact hx
  rw [show Q=X^n-P from rfl,eval_sub,eval_pow,eval_X] at hy
  exact ⟨y,sub_eq_zero.mp hy⟩

theorem main_solution (K : Type v) [Field K] [Algebra A K] [IsAlgClosed K]
    (hi : Function.Injective (algebraMap A K))
    (ha : ∀ x : K, IsIntegral A x → ∃ y, algebraMap A K y=x)
    (hp : 2≤p) (π a : A) : ∃ x, mainTerm p π x = a := by
  let Q := C a - C π * X
  have hQ : Q.natDegree ≤ 1 := by
    unfold Q
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
  by_cases h : p=2
  · subst p
    obtain ⟨x,hx⟩ := monic_solution K hi ha (P:=Q-X^2) (n:=4)
      (lt_of_le_of_lt (natDegree_sub_le _ _) (by rw [natDegree_X_pow];omega))
    simp only [Q,eval_sub,eval_C,eval_mul,eval_X,eval_pow] at hx
    exact ⟨x,by rw [mainTerm,if_pos rfl,hx];ring⟩
  obtain ⟨x,hx⟩ := monic_solution K hi ha (P:=Q) (n:=p) (by omega)
  simp only [Q,eval_sub,eval_C,eval_mul,eval_X] at hx
  exact ⟨x,by rw [mainTerm,if_neg h,hx];ring⟩

theorem map_main (p : ℕ) {B : Type v} [CommRing B] (f : A →+* B) (π x : A) :
    f (mainTerm p π x)=mainTerm p (f π) (f x) := by
  unfold mainTerm
  split <;> simp only [map_add,map_mul,map_pow,map_zero]

#print axioms main_solution
end BUFM.Periods.FilteredDescent
end

end


-- GPolynomial
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

open Filter
variable {D : Type w} [CommRing D]
    {j : R →+* D} {a b : R} {f g : Sample R O → D}
local notation "i" => algebraMap R O

open BUFM.Periods.FilteredDescent

theorem evaluate_main (p : ℕ) (c : R) (y : O) :
    ∀ᶠ w in samples R O, w.2 (mainTerm p (i c) y)=mainTerm p c (w.2 y) := by
  have h : ∀ᶠ w in samples R O, w.2 (if p=2 then y^4 else 0) =
      if p=2 then w.2 y ^ 4 else 0 := by
    by_cases hp : p=2
    · simp only [if_pos hp];exact powering y _
    simp only [if_neg hp]
    simpa only [map_zero] using (constant (O:=O) (0:R))
  let z := if p=2 then y^4 else 0
  refine (((adding (y^p+i c*y) z).and (adding (y^p) (i c*y))).and
    (((powering y p).and (multiplying (i c) y)).and ((constant c).and h))).mono ?_
  rintro w ⟨⟨e,e'⟩,⟨h₁,h₂⟩,h₃,h₄⟩
  unfold z at e
  rw [mainTerm,e,e',h₁,h₂,h₃,h₄]
  rfl

theorem Curve.approx_root {p : ℕ} (H : Curve R O) (hp : 2≤p) (hd : Dense j (p:R))
    (π : D) (hf : Controlled j (p:R) f) :
    ∃ y : O, ∀ᶠ w in samples R O, (p:D) ∣ mainTerm p π (j (w.2 y))-f w := by
  obtain ⟨c,hc⟩ := hd π
  rw [map_natCast] at hc
  obtain ⟨x,hx⟩ := hf 1
  rw [pow_one,map_natCast] at hx
  haveI := H.closed
  haveI := closed_valuation O
  obtain ⟨y,hy⟩ := main_solution (FractionRing O) (IsFractionRing.injective O _)
    (fun _ e ↦ IsIntegrallyClosed.isIntegral_iff.mp e) hp (i c) x
  refine ⟨y,(hx.and (evaluate_main p c y)).mono ?_⟩
  rintro w ⟨hw,he⟩
  rw [hy] at he
  have h₀ : j (w.2 x)=mainTerm p (j c) (j (w.2 y)) := by rw [he,map_main]
  have h₁ : mainTerm p π (j (w.2 y))-f w =
      (π-j c)*j (w.2 y)-(f w-j (w.2 x)) := by
    rw [h₀,mainTerm,mainTerm]
    ring
  rw [h₁]
  exact dvd_sub (dvd_mul_of_dvd_left hc _) hw

#print axioms Curve.approx_root
end BUFM.Periods.Specializations
end

end


-- CFSplit
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V U W : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    {σ : K ≃+* K} {v : K → ℚ}
    {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J] [DecidableEq J]

theorem splitting {j : U →ₗ[K] V} {q : V →ₗ[K] W}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (h : ∀ v, q v=0 ↔ ∃ u, j u=v) :
    ∃ e : (U × W) ≃ₗ[K] V, (∀ u, e (u,0)=j u) ∧ ∀ v, (e.symm v).2 = q v := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hjq (u) : q (j u)=0 := (h _).mpr ⟨_,rfl⟩
  have hqs (w) : q (s w) = w := LinearMap.congr_fun hs _
  let f := j.coprod s
  have hqf (x) : q (f x) = x.2 := by
    rw [show f = j.coprod s from rfl,LinearMap.coprod_apply,map_add,hjq,hqs,zero_add]
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨u,w⟩ ⟨u',w'⟩ he
      have hw : w=w' := (hqf _).symm.trans ((congrArg q he).trans (hqf _))
      subst w'
      exact Prod.ext (hj (add_right_cancel (show j u+s w=j u'+s w from he))) rfl
    intro v
    obtain ⟨u,hu⟩ := (h (v-s (q v))).mp (by rw [map_sub,hqs,sub_self])
    exact ⟨(u,q v),show j u + s (q v)=v by rw [hu,sub_add_cancel]⟩
  let e := LinearEquiv.ofBijective f hb
  refine ⟨e,fun u ↦ show j u+s 0=j u by rw [map_zero,add_zero],?_⟩
  intro v
  exact (hqf _).symm.trans (congrArg q (e.apply_symm_apply v))

theorem split_det (b : Basis I K U) (c : Basis J K W) (e : (U × W) ≃ₗ[K] V)
    {α : U →ₛₗ[σ.toRingHom] U} {β : W →ₛₗ[σ.toRingHom] W}
    {ψ : V →ₛₗ[σ.toRingHom] V}
    (h₁ : ∀ x, ψ (e (x,0)) = e (α x,0))
    (h₂ : ∀ y, (e.symm (ψ (e (0,y)))).2 = β y) :
    let d := (b.prod c).map e
    d.det (ψ ∘ d) = b.det (α ∘ b) * c.det (β ∘ c) := by
  let d := (b.prod c).map e
  let P := d.toMatrix (ψ ∘ d)
  let A := b.toMatrix (α ∘ b)
  let B : Matrix I J K := fun i j ↦ P (.inl i) (.inr j)
  let D := c.toMatrix (β ∘ c)
  have h : P = Matrix.fromBlocks A B 0 D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp only [P,d,A,Matrix.fromBlocks_apply₁₁,Basis.toMatrix_apply,Basis.map_repr,
        Function.comp_apply,Basis.map_apply,Basis.prod_apply,Sum.elim_inl,
        LinearMap.inl_apply,LinearEquiv.trans_apply,h₁,LinearEquiv.symm_apply_apply,
        Basis.prod_repr_inl]
    · rfl
    · simp only [P,d,Matrix.fromBlocks_apply₂₁,Basis.toMatrix_apply,Basis.map_repr,
        Function.comp_apply,Basis.map_apply,Basis.prod_apply,Sum.elim_inl,
        LinearMap.inl_apply,LinearEquiv.trans_apply,h₁,LinearEquiv.symm_apply_apply,
        Basis.prod_repr_inr,map_zero,Finsupp.coe_zero,Pi.zero_apply,Matrix.zero_apply]
    simp only [P,d,D,Matrix.fromBlocks_apply₂₂,Basis.toMatrix_apply,Basis.map_repr,
      Function.comp_apply,Basis.map_apply,Basis.prod_apply,Sum.elim_inr,
      LinearMap.inr_apply,LinearEquiv.trans_apply,Basis.prod_repr_inr,h₂]
  change P.det = A.det * D.det
  rw [h,Matrix.det_fromBlocks_zero₂₁]

theorem order_exact {ι : Type x} [Fintype ι] [DecidableEq ι] (h : InvariantOrder v σ)
    (b : Basis I K U) (c : Basis J K W) (d : Basis ι K V)
    {j : U →ₗ[K] V} {q : V →ₗ[K] W}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (he : ∀ v, q v=0 ↔ ∃ u, j u=v)
    {α : U →ₛₗ[σ.toRingHom] U} {β : W →ₛₗ[σ.toRingHom] W}
    {ψ : V →ₛₗ[σ.toRingHom] V}
    (hψ : Function.Injective ψ) (h₁ : ∀ x, ψ (j x) = j (α x))
    (h₂ : ∀ y, q (ψ y) = β (q y)) :
    v (d.det (ψ ∘ d)) = v (b.det (α ∘ b)) + v (c.det (β ∘ c)) := by
  obtain ⟨e,he₁,he₂⟩ := splitting hj hq he
  have h' := split_det (ψ:=ψ) (α:=α) (β:=β) b c e
    (fun x ↦ by rw [he₁,he₁,h₁])
    (fun y ↦ by rw [he₂,h₂,←he₂,LinearEquiv.symm_apply_apply])
  have hn := semilin_ne ((b.prod c).map e) hψ
  have hn' := ne_of_eq_of_ne h'.symm hn
  exact (order_basis h d ((b.prod c).map e) hψ).trans ((congrArg v h').trans
    (h.mul _ _ (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')))

#print axioms order_exact
end BUFM.Periods.FilteredDescent
end

end


-- DPeriodIntegral
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module
universe u v w z k h
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
variable {K : Type u} {M : Type v} {A : Type w} {D : Type z} {S : Type h}
    [Field K] [Field M] [Field A] [Field D] [CommRing S] [IsDomain S]
    [Algebra K M] [Algebra K A] [Algebra K S] [Module.Finite K M]
    [Algebra.IsSeparable K M] [IsAlgClosed A] {ι : Type k} [Fintype ι]
local notation "Ring₁" => S ⊗[K] M
local notation "R₁" => Ext.right K S M
local notation "L₁" => Ext.left K S M
local notation "E₁" => M →ₐ[K] A
namespace Window
variable {P : Window K M A S D} {i : M →ₐ[K] A} {d x y : S ⊗[K] M} {m : Mˣ} {f : ℕ}
local notation "orb" => Ext.orbit P.φ
local notation "δ" => algebraMap K S
universe u₁ u₂ u₃
variable {O : Type u₁} {V : Type u₂} {C : Type u₃} [CommRing O] [CommRing V] [CommRing C]
    [Algebra O V] [Algebra O C]
variable (P : Window K M A S D) (Q : Ext.BasePair O K V M C S)
local notation "IT" => C ⊗[O] V
local notation "IR" => Ext.right O C V
local notation "IL" => Ext.left O C V

variable (hR : ∀ x, P.r (Q.r x)∈P.U)
include hR

theorem integral (i : E₁) (x : IT) : P.J i (Q.apply x)∈P.U := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact P.U.zero_mem
  | add x y hx hy => rw [map_add,map_add]; exact P.U.add_mem hx hy
  | tmul w v =>
    rw [←Ext.pure,map_mul,Q.onL,Q.onR,map_mul,P.left,P.right]
    exact P.U.mul_mem (hR w) (P.closure _)

def evaluate (P : Window K M A S D) (Q : Ext.BasePair O K V M C S)
    (hR : ∀ x, P.r (Q.r x)∈P.U) (i : E₁) : IT →+* P.U :=
  ((P.J i).comp Q.apply).codRestrict _ (P.integral Q hR i)

theorem integral_unit {φ : C →ₐ[O] C} (hφ : ∀ x, P.φ (Q.r x)=Q.r (φ x))
    {x : IT} (hx : IsUnit x) (n : ℕ) (i : E₁) :
    Clean P.U (P.J i (Ext.orbit P.φ (Q.apply x) n)) := by
  rw [Q.orbit_apply φ P.φ hφ]
  exact Clean.of_unit ((P.J i).comp Q.apply) (P.integral Q hR i) (hx.map (Ext.op V (φ^n)))

theorem lowered {x : IT} {i : E₁} {t : P.U} (ht : t.val=P.r P.t.val)
    (hx : t ∣ P.evaluate Q hR i x) :
    ∀ s, lead P.J i (P.r P.t.val) (Q.apply x) s ∈ P.U := by
  refine test_order (P.t.isUnit.map P.r).ne_zero ?_ (fun s ↦ P.integral Q hR s x)
  obtain ⟨y,hy⟩ := hx
  have he : P.J i (Q.apply x)=t.val*y.val := congrArg Subtype.val hy
  rw [he,ht,mul_div_cancel_left₀ _ (P.t.isUnit.map P.r).ne_zero]
  exact y.property

theorem from_integral (b : Basis ι O V) (c : Basis ι K M)
    (hb : ∀ j, Q.j (b j)=c j) (hi : Function.Injective Q.r)
    {x d : IT} {i : E₁} {t : P.U} {π : V}
    (ht : t.val=P.r P.t.val) (hx : t ∣ P.evaluate Q hR i x)
    (hf : 0 < f) (hd : IsIdempotentElem d) (hm : Q.j π=m.val)
    {φ : C →ₐ[O] C} (hφ : ∀ x, P.φ (Q.r x)=Q.r (φ x))
    (h : Ext.op V φ x = patch d (IR π)*x)
    (h' : Ext.orbit φ x f = IR π*x)
    (hn : Algebra.norm C x ≠ 0)
    (u : Kˣ) (hu : Q.s (Algebra.norm O π) = u.val * P.p₀.val^f)
    (v : C)
    (hv' : IsUnit v) (he : (P.φ^f) (Q.r v)=δ (u⁻¹).val * Q.r v) :
    P.Line i (Q.apply d) (Q.apply x) m f := by
  have hf₁ : Ext.op M P.φ (Q.apply x) = patch (Q.apply d) (R₁ m.val) * Q.apply x := by
    rw [Q.op_apply _ _ hφ,h,map_mul,patch_map,Q.onR,hm]
  have hf₂ : Ext.orbit P.φ (Q.apply x) f = R₁ m.val * Q.apply x := by
    rw [Q.orbit_apply _ _ hφ,h',map_mul,Q.onR,hm]
  have hd' : IsIdempotentElem (Q.apply d) := by
    change Q.apply d * Q.apply d = Q.apply d
    rw [←map_mul,show d*d=d from hd]
  have hn' : Algebra.norm S (Q.apply x)≠0 := by
    rw [Q.norm b c hb]
    exact (map_ne_zero_iff _ hi).mpr hn
  have hu' : Algebra.norm K m.val = u.val * P.p₀.val^f := by rw [←hm,Q.parameter b c hb,hu]
  have he' (n : ℕ) : Clean P.U (P.r ((P.φ^n) (Q.r v))) := by
    have h₀ : (P.φ^n) (Q.r v) = Q.r ((φ^n) v) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',pow_succ' φ,AlgHom.mul_apply,AlgHom.mul_apply,ih,hφ]
    rw [h₀]
    exact Clean.of_unit (P.r.comp Q.r) hR (hv'.map _)
  obtain ⟨h₁,h₂⟩ := P.exact_order c hf hd' hf₁ hf₂ hn' (P.lowered Q hR ht hx) u hu'
    (Q.r v) he he'
  exact ⟨hd',h₁,h₂,hf₁,hf₂⟩

#print axioms from_integral

end Window
end BUFM.Periods.DivisionTower
end

end


-- CFTensor
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V Y : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] {f : V →ₗ[K] Y}
    {U : Submodule K V} {W : Submodule K Y}
open TensorProduct

variable (R : Type u) [CommRing R] [Algebra K R]

theorem tensor_inj (h : Function.Injective f) : Function.Injective (f.baseChange R) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have he : (g.baseChange R).comp (f.baseChange R) = LinearMap.id := by
    rw [←LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (g:=g.baseChange R) (fun x ↦ LinearMap.congr_fun he x)

theorem tensor_surj (h : Function.Surjective f) : Function.Surjective (f.baseChange R) := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  have he : (f.baseChange R).comp (g.baseChange R) = LinearMap.id := by
    rw [←LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]
  exact fun x ↦ ⟨g.baseChange R x,LinearMap.congr_fun he x⟩

theorem tensor_mem (h : ∀ x∈U, f x∈W) {x : R ⊗[K] V}
    (hx : x∈U.baseChange R) : f.baseChange R x∈W.baseChange R := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,rfl⟩ := hy
    change f.baseChange R (1 ⊗ₜ[K] z) ∈ _
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (h z hz)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem tensor_map (f : V →ₗ[K] Y) (U : Submodule K V) :
    (U.map f).baseChange R = (U.baseChange R).map (f.baseChange R) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,Submodule.tmul_mem_baseChange_of_mem (1:R) hx,LinearMap.baseChange_tmul _ _ _⟩
  rintro y ⟨x,hx,rfl⟩
  exact tensor_mem R (U:=U) (W:=U.map f) (f:=f) (fun z hz ↦ ⟨_,hz,rfl⟩) hx

theorem tensor_subtype (U : Submodule K V) :
    LinearMap.range (U.subtype.baseChange R) = U.baseChange R := by
  have h := tensor_map R U.subtype ⊤
  rwa [Submodule.map_top,Submodule.range_subtype,Submodule.baseChange_top,Submodule.map_top,
    eq_comm] at h

theorem tensor_comap (h : Function.Surjective f) (W : Submodule K Y) :
    (W.comap f).baseChange R = (W.baseChange R).comap (f.baseChange R) := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  have hfg (y) : f (g y) = y := LinearMap.congr_fun hg y
  apply le_antisymm
  · intro x hx
    exact tensor_mem R (U:=W.comap f) (fun _ h ↦ h) hx
  intro x hx
  have hx' : f.baseChange R x∈W.baseChange R := hx
  have h₁ := tensor_mem R (f:=g) (W:=W.comap f)
    (fun w hw ↦ (Submodule.mem_comap).mpr (by rw [hfg];exact hw)) hx'
  let p : V →ₗ[K] V := LinearMap.id - g.comp f
  have h₂ : ∀ v∈(⊤:Submodule K V), p v∈W.comap f := by
    intro v _
    rw [Submodule.mem_comap,show p v=v-g (f v) from rfl,map_sub,hfg,sub_self]
    exact W.zero_mem
  have h₃ := tensor_mem R h₂ (x:=x) (by rw [Submodule.baseChange_top];exact Submodule.mem_top)
  have he : p.baseChange R x = x - g.baseChange R (f.baseChange R x) := by
    clear h₃ h₁ hx' hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      simp only [LinearMap.baseChange_tmul,show p v=v-g (f v) from rfl,tmul_sub]
    | add x y hx hy =>
      rw [map_add,map_add,map_add,hx,hy]
      abel
  rw [he] at h₃
  simpa only [sub_add_cancel] using Submodule.add_mem _ h₃ h₁

#print axioms tensor_comap
end BUFM.Periods.FilteredDescent
end

end


-- CFGraded
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V Y : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] {f : V →ₗ[K] Y}
    {U : Submodule K V} {W : Submodule K Y}
open TensorProduct

variable [FiniteDimensional K V] [FiniteDimensional K Y]
    {F : ℤ → Submodule K V} {G : ℤ → Submodule K Y}

theorem Good.pull (hg : Good G) (h : Function.Injective f) :
    Good (fun n ↦ (G n).comap f) := by
  obtain ⟨a,ha⟩ := hg.first
  obtain ⟨b,hb⟩ := hg.last
  exact ⟨fun _ _ h' ↦ Submodule.comap_mono (hg.decreasing h'),⟨a,by rw [ha,Submodule.comap_top]⟩,
    ⟨b,by rw [hb,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr h]⟩⟩

theorem Good.proj (hf : Good F) (h : Function.Surjective f) :
    Good (fun n ↦ (F n).map f) := by
  obtain ⟨a,ha⟩ := hf.first
  obtain ⟨b,hb⟩ := hf.last
  exact ⟨fun _ _ h' ↦ Submodule.map_mono (hf.decreasing h'),
    ⟨a,by rw [ha,Submodule.map_top,LinearMap.range_eq_top.mpr h]⟩,
    ⟨b,by rw [hb,Submodule.map_bot]⟩⟩

theorem rank_pull (h : Function.Injective f) (U : Submodule K V) (W : Submodule K Y) :
    finrank K (U ⊓ W.comap f : Submodule K V) = finrank K (U.map f ⊓ W : Submodule K Y) := by
  rw [(Submodule.equivMapOfInjective f h _).finrank_eq,Submodule.map_inf f h,
    Submodule.map_comap_eq,←inf_assoc,inf_eq_left.mpr (show U.map f ≤ LinearMap.range f by rw [←Submodule.map_top];exact Submodule.map_mono le_top)]

theorem degree_pull (h : Function.Injective f) (U : Submodule K V) (G : ℤ → Submodule K Y) :
    degree U (fun n ↦ (G n).comap f) = degree (U.map f) G := by
  simp only [degree,count,rank_pull h]

theorem rank_proj (f : V →ₗ[K] Y) (W : Submodule K Y) (U : Submodule K V) :
    finrank K (W.comap f ⊓ U : Submodule K V) =
      finrank K (LinearMap.ker f ⊓ U : Submodule K V) + finrank K (W ⊓ U.map f : Submodule K Y) := by
  let T := W.comap f ⊓ U
  have hr : LinearMap.range (f.comp T.subtype) = W ⊓ U.map f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.property.1,_,x.property.2,rfl⟩
    rintro ⟨hy,x,hx,rfl⟩
    exact ⟨⟨x,hy,hx⟩,rfl⟩
  have hk : T ⊓ LinearMap.ker f = LinearMap.ker f ⊓ U := by
    apply le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    exact le_inf (le_inf (fun x hx ↦ show f x∈W from
      (LinearMap.mem_ker.mp hx.1).symm ▸ W.zero_mem) inf_le_right) inf_le_left
  have he := (f.comp T.subtype).finrank_range_add_finrank_ker
  rw [hr,LinearMap.ker_comp,(Submodule.equivMapOfInjective T.subtype T.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype,hk,add_comm] at he
  exact he.symm

theorem degree_proj (h : Function.Surjective f) (hf : Good F) (W : Submodule K Y) :
    degree (W.comap f) F = degree (LinearMap.ker f) F + degree W (fun n ↦ (F n).map f) := by
  have hg := hf.proj h
  unfold degree
  rw [←finsum_add_distrib (finite_weights _ hf.decreasing hf.first hf.last)
    (finite_weights _ hg.decreasing hg.first hg.last)]
  apply finsum_congr
  intro n
  have hb := hf.decreasing (show n ≤ n+1 by omega)
  have h₁ := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) hb)
  have h₂ := Submodule.finrank_mono (inf_le_inf_left W (Submodule.map_mono (f:=f) hb))
  rw [←mul_add,←Nat.cast_add]
  congr 2
  simp only [count,rank_proj]
  omega

#print axioms degree_proj
end BUFM.Periods.FilteredDescent
end

end


-- IBase
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

namespace Enlargement
open TensorProduct
variable {K B V : Type u} [Field K] [Field B] [Algebra K B]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {U W : Submodule K V}

def induced (B : Type u) [Field B] [Algebra K B] (U : Submodule K V) :
    B ⊗[K] U ≃ₗ[B] U.baseChange B :=
  LinearEquiv.ofInjective (U.subtype.baseChange B) (tensor_inj B U.subtype_injective) ≪≫ₗ
    LinearEquiv.ofEq _ _ (tensor_subtype B U)

theorem induced_tmul (x : B) (y : U) : (induced B U (x ⊗ₜ[K] y)).val = x ⊗ₜ[K] y.val := by
  change U.subtype.baseChange B (x ⊗ₜ[K] y) = _
  rw [LinearMap.baseChange_tmul];rfl

theorem induced_rank (B : Type u) [Field B] [Algebra K B] (U : Submodule K V) :
    finrank B (U.baseChange B) = finrank K U := by
  rw [←(induced B U).finrank_eq,finrank_eq_card_basis ((finBasis K U).baseChange B),
    Fintype.card_fin]

theorem base_mono (B : Type u) [Field B] [Algebra K B] (h : U ≤ W) :
    U.baseChange B ≤ W.baseChange B :=
  Submodule.span_mono (Submodule.map_mono h)

theorem base_sup (B : Type u) [Field B] [Algebra K B] (U W : Submodule K V) :
    (U ⊔ W : Submodule K V).baseChange B = U.baseChange B ⊔ W.baseChange B := by
  apply le_antisymm _ (sup_le (base_mono B le_sup_left) (base_mono B le_sup_right))
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  exact Submodule.mem_sup.mpr ⟨_,Submodule.tmul_mem_baseChange_of_mem 1 hu,
    _,Submodule.tmul_mem_baseChange_of_mem 1 hw,(tmul_add _ _ _).symm⟩

theorem base_inf (B : Type u) [Field B] [Algebra K B] (U W : Submodule K V) :
    (U ⊓ W : Submodule K V).baseChange B = U.baseChange B ⊓ W.baseChange B := by
  apply Submodule.eq_of_le_of_finrank_le (le_inf (base_mono B inf_le_left)
    (base_mono B inf_le_right))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U.baseChange B) (W.baseChange B)
  rw [←base_sup,induced_rank,induced_rank,induced_rank] at h
  rw [induced_rank]
  have h' := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

#print axioms base_inf
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IProlong
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B L V : Type u} [Field K] [Field B] [Field L] [Algebra K B]
    [Algebra B L] [Algebra K L] [IsScalarTower K B L]
    [AddCommGroup V] [Module K V]

def shrink (K B R V : Type u) [Field K] [Field B] [CommRing R] [Algebra K B]
    [Algebra B R] [Algebra K R] [IsScalarTower K B R] [AddCommGroup V] [Module K V] :
    R ⊗[B] (B ⊗[K] V) ≃ₗ[R] R ⊗[K] V :=
  AlgebraTensorModule.cancelBaseChange K B R R V

section
variable {R : Type u} [CommRing R] [Algebra B R] [Algebra K R] [IsScalarTower K B R]

theorem shrink_pure (c : R) (a : B) (x : V) :
    shrink K B R V (c ⊗ₜ[B] (a ⊗ₜ[K] x)) = (a • c) ⊗ₜ[K] x :=
  AlgebraTensorModule.cancelBaseChange_tmul _ _ _ _ _ _

theorem expand_pure (c : R) (x : V) :
    (shrink K B R V).symm (c ⊗ₜ[K] x) = c ⊗ₜ[B] ((1:B) ⊗ₜ[K] x) :=
  AlgebraTensorModule.cancelBaseChange_symm_tmul _ _ _ _ _

end
variable [FiniteDimensional K V]

def expand (B : Type u) [Field B] [Algebra K B] [Algebra B L] [IsScalarTower K B L]
    (U : Submodule L (L ⊗[K] V)) : Submodule L (L ⊗[B] (B ⊗[K] V)) :=
  U.map (shrink K B L V).symm.toLinearMap

theorem expand_good {f : ℤ → Submodule L (L ⊗[K] V)} (hf : Good f) :
    Good (L:=L) (V:=L ⊗[B] (B ⊗[K] V)) (fun n ↦ expand B (f n)) :=
  hf.proj (shrink K B L V).symm.surjective

theorem expand_degree (f : ℤ → Submodule L (L ⊗[K] V)) :
    degree (L:=L) (V:=L ⊗[B] (B ⊗[K] V)) (⊤ : Submodule L (L ⊗[B] (B ⊗[K] V))) (fun n ↦ expand B (f n)) = degree ⊤ f := by
  have he (n : ℤ) : finrank L (expand B (f n)) = finrank L (f n) :=
    (Submodule.equivMapOfInjective _ (shrink K B L V).symm.injective (f n)).finrank_eq.symm
  unfold degree; apply finsum_congr; intro n; unfold count; rw [top_inf_eq,top_inf_eq,top_inf_eq,top_inf_eq,he,he]

def prolong (L : Type u) [Field L] [Algebra B L] [Algebra K L] [IsScalarTower K B L]
    (U : Submodule B (B ⊗[K] V)) : Submodule L (L ⊗[K] V) :=
  (U.baseChange L).map (shrink K B L V).toLinearMap

theorem prolong_rank (U : Submodule B (B ⊗[K] V)) :
    finrank L (prolong L U) = finrank B U := by
  exact (Submodule.equivMapOfInjective _ (shrink K B L V).injective
    (U.baseChange L)).finrank_eq.symm.trans (induced_rank L U)

theorem prolong_good {f : ℤ → Submodule B (B ⊗[K] V)} (hf : Good f) :
    Good (fun n ↦ prolong L (f n)) := by
  have hg : Good (L:=L) (V:=L ⊗[B] (B ⊗[K] V)) (fun n ↦ (f n).baseChange L) := by
    obtain ⟨a,ha⟩ := hf.first
    obtain ⟨b,hb⟩ := hf.last
    exact ⟨fun _ _ h ↦ base_mono L (hf.decreasing h),⟨a,by rw [ha,Submodule.baseChange_top]⟩,
      ⟨b,by rw [hb,Submodule.baseChange_bot]⟩⟩
  exact hg.proj (shrink K B L V).surjective

theorem prolong_degree (f : ℤ → Submodule B (B ⊗[K] V)) :
    degree ⊤ (fun n ↦ prolong L (f n)) = degree ⊤ f := by
  unfold degree; apply finsum_congr; intro n; unfold count; rw [top_inf_eq,top_inf_eq,top_inf_eq,top_inf_eq,prolong_rank,prolong_rank]

#print axioms prolong_degree
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- CFOrder
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


theorem Good.inter (hf : Good F) (hg : Good G) : Good (F ⊓ G) := by
  refine ⟨hf.decreasing.inf hg.decreasing,?_,?_⟩
  · obtain ⟨a,ha⟩ := hf.first
    obtain ⟨b,hb⟩ := hg.first
    refine ⟨min a b,top_unique <| le_inf ?_ ?_⟩
    · rw [←ha];exact hf.decreasing (min_le_left _ _)
    rw [←hb];exact hg.decreasing (min_le_right _ _)
  obtain ⟨j,hj⟩ := hf.last
  exact ⟨j,by rw [Pi.inf_apply,hj,bot_inf_eq]⟩

def off (F G : ℤ → Submodule L V) : Set ℤ := {n | ¬F n ≤ G n}

theorem off_finite (hf : Good F) (hg : Good G) : (off F G).Finite := by
  obtain ⟨a,ha⟩ := hg.first
  obtain ⟨b,hb⟩ := hf.last
  apply (Set.finite_Icc a b).subset
  intro n hn
  refine ⟨le_of_not_gt fun e ↦ hn ?_,le_of_not_gt fun e ↦ hn ?_⟩
  · exact le_trans le_top (ha.symm.le.trans (hg.decreasing e.le))
  exact le_trans (hf.decreasing e.le) (hb.le.trans bot_le)

theorem off_max (hf : Good F) (hg : Good G) (he : ¬ F ≤ G) :
    ∃ a, ¬ F a ≤ G a ∧ F (a+1) ≤ G (a+1) := by
  have ho : (off F G).Nonempty := not_forall.mp he
  obtain ⟨a,ha,hm⟩ := (off_finite hf hg).exists_maximal_wrt id _ ho
  exact ⟨a,ha,Classical.byContradiction fun h ↦
    (show a ≠ a+1 by omega) (hm (a+1) h (show a ≤ a+1 by omega))⟩

theorem off_min (hf : Good F) (hg : Good G) (he : ¬ F ≤ G) :
    ∃ a, ¬ F a ≤ G a ∧ F (a-1) ≤ G (a-1) := by
  have ho : (off F G).Nonempty := not_forall.mp he
  obtain ⟨a,ha,hm⟩ := (off_finite hf hg).exists_minimal_wrt id _ ho
  exact ⟨a,ha,Classical.byContradiction fun h ↦
    (show a ≠ a-1 by omega) (hm (a-1) h (show a-1 ≤ a by omega))⟩

theorem off_vec (hne : ¬ F a ≤ G a) : ∃ x, x ∈ F a ∧ x ∉ G a :=
  Set.not_subset.mp hne

theorem degree_strict (hf : Good F) (hg : Good G) (h : G < F) :
    degree (⊤ : Submodule L V) G < degree ⊤ F := by
  suffices ∀ n : ℕ, (off F G).ncard ≤ n → degree (⊤ : Submodule L V) G < degree ⊤ F by
    exact this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    intro hn
    obtain ⟨a,ha,hb⟩ := off_max hf hg h.2
    let T := drop F a (G a)
    have hh : Good T := good_drop hf (hb.trans (hg.decreasing (show a ≤ a+1 by omega)))
    have h₀ : T a = G a := by simp [T,drop,inf_eq_right.mpr (h.le a)]
    have h₁ : G ≤ T := by
      intro n
      by_cases e : n=a
      · rw [e,h₀]
      unfold T drop;rw [if_neg e];exact h.le n
    have hs : off T G ⊂ off F G := Set.ssubset_iff_exists.mpr
      ⟨fun i hi e ↦ hi ((drop_le F a (G a) i).trans e),a,ha,fun e ↦ e h₀.le⟩
    have ht : degree (⊤ : Submodule L V) G ≤ degree ⊤ T := by
      rcases h₁.eq_or_lt with e|he
      · rw [e]
      exact (ih _ ((Set.ncard_lt_ncard hs (off_finite hf hg)).trans_le hn) hh he le_rfl).le
    refine lt_of_le_of_lt ht <| sub_pos.mp ?_
    rw [one_gap _ hf.decreasing hh.decreasing hf.first hf.last hh.first hh.last
      (a:=a) (fun n e ↦ (if_neg e).symm),h₀,top_inf_eq,top_inf_eq]
    exact sub_pos.mpr (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt
      ⟨h.le a,ha⟩))

#print axioms degree_strict
end BUFM.Periods.FilteredDescent
end

end


-- CFStep
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


/-- A single elementary modification of length one. -/
def Step (F G : ℤ → Submodule L V) : Prop :=
  ∃ (a : ℤ) (x : V) (q : V →ₗ[L] L), x∈F a ∧ q x=1 ∧ F (a+1) ≤ LinearMap.ker q ∧
    G = drop F a (LinearMap.ker q)

def Adjacent (F G : ℤ → Submodule L V) : Prop :=
  ∃ T, Step F T ∧ Step G T

theorem Step.le (s : Step F G) : G ≤ F := by
  obtain ⟨a,x,q,hx,hq,hk,rfl⟩ := s
  exact drop_le F a _

theorem Step.good (s : Step F G) (hf : Good F) : Good G := by
  obtain ⟨a,x,q,hx,hq,hk,rfl⟩ := s
  exact good_drop hf hk

theorem Step.gap (s : Step F G) (hf : Good F) (W : Submodule L V) :
    degree W F - degree W G = 0 ∨ degree W F - degree W G = 1 := by
  obtain ⟨a,x,q,hx,hq,hk,rfl⟩ := s
  by_cases e : W ⊓ F a ≤ LinearMap.ker q
  · left
    have hg := good_drop hf hk
    rw [one_gap _ hf.decreasing hg.decreasing hf.first hf.last hg.first hg.last
      (a:=a) (fun n e ↦ (if_neg e).symm),drop,if_pos rfl,←inf_assoc,inf_eq_left.mpr e,sub_self]
  right
  obtain ⟨y,hy,h⟩ := Set.not_subset.mp e
  have h' : q y ≠ 0 := h
  exact (gap_drop hf hk (W.smul_mem (q y)⁻¹ hy.1)
    ((F a).smul_mem _ hy.2) (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h'])).1

theorem Step.total (s : Step F G) (hf : Good F) :
    degree (⊤ : Submodule L V) F - degree ⊤ G = 1 := by
  obtain ⟨a,x,q,hx,hq,hk,rfl⟩ := s
  exact (gap_drop hf hk Submodule.mem_top hx hq).1

theorem Adjacent.total (s : Adjacent F G) (hf : Good F) (hg : Good G) :
    degree (⊤ : Submodule L V) F = degree ⊤ G := by
  obtain ⟨T,h,k⟩ := s
  exact sub_left_inj.mp ((h.total hf).trans (k.total hg).symm)

theorem Adjacent.bound (s : Adjacent F G) (hf : Good F) (hg : Good G)
    (W : Submodule L V) : degree W G ≤ degree W F + 1 := by
  obtain ⟨T,h,k⟩ := s
  rcases h.gap hf W with e|e <;> rcases k.gap hg W with a|a <;> linarith

theorem step_toward (hf : Good F) (hg : Good G) (h : ¬ F ≤ G) :
    ∃ T, Step F T ∧ F ⊓ G ≤ T := by
  obtain ⟨a,ha,hb⟩ := off_max hf hg h
  obtain ⟨x,hx,hy⟩ := off_vec ha
  obtain ⟨q,hq,hk⟩ := separator hy
  have h₀ : G a ≤ LinearMap.ker q := fun y hy ↦ hk y hy
  have h₁ := hb.trans ((hg.decreasing (show a ≤ a+1 by omega)).trans h₀)
  refine ⟨_,⟨a,x,q,hx,hq,h₁,rfl⟩,?_⟩
  intro j
  rw [drop,Pi.inf_apply]
  split
  next he => subst j;exact inf_le_inf_left _ h₀
  exact inf_le_left

#print axioms step_toward
end BUFM.Periods.FilteredDescent
end

end


-- CFNext
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


def raise (F : ℤ → Submodule L V) (a : ℤ) (x : V) :=
  fun n ↦ if n=a then F n ⊔ Submodule.span L {x} else F n

theorem le_raise (F : ℤ → Submodule L V) (a : ℤ) (x : V) :
    F ≤ raise F a x := by
  intro n
  rw [raise]
  split
  · exact le_sup_left
  exact le_rfl

theorem good_raise {x : V} (hf : Good F) (hx : x∈F (a-1)) :
    Good (raise F a x) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with e|h
    · rw [e]
    refine le_trans ?_ (le_raise F a x i)
    rw [raise]
    split
    next he =>
      subst j
      exact sup_le (hf.decreasing hij) ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (hf.decreasing (by omega) hx))
    exact hf.decreasing hij
  · obtain ⟨i,hi⟩ := hf.first
    exact ⟨i,top_unique (hi.symm.le.trans (le_raise _ _ _ _))⟩
  obtain ⟨j,hj⟩ := hf.last
  refine ⟨max j (a+1),eq_bot_iff.mpr ?_⟩
  rw [raise,if_neg (by omega)]
  exact (hf.decreasing (le_max_left _ _)).trans hj.le

theorem step_raise {x : V} (hf : Good F) (hx : x∉F a) : Step (raise F a x) F := by
  obtain ⟨q,hq,hk⟩ := separator hx
  have h₀ : F a ≤ LinearMap.ker q := fun y hy ↦ hk y hy
  refine ⟨a,x,q,?_,hq,?_,?_⟩
  · rw [raise,if_pos rfl]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [raise,if_neg (by omega)]
    exact (hf.decreasing (by omega)).trans h₀
  funext n
  by_cases e : n=a
  · subst n
    rw [drop,raise,if_pos rfl,if_pos rfl]
    apply le_antisymm (le_inf le_sup_left h₀)
    rintro y ⟨hy,h⟩
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    change q (v+c • x)=0 at h
    rw [map_add,map_smul,hk _ hv,hq,smul_eq_mul,mul_one,zero_add] at h
    rwa [h,zero_smul,add_zero]
  rw [drop,if_neg e,raise,if_neg e]

theorem step_from (hf : Good F) (hg : Good G) (h : ¬ G ≤ F) :
    ∃ T, Good T ∧ Step T F ∧ F ⊓ G < T ⊓ G := by
  obtain ⟨a,ha,hb⟩ := off_min hg hf h
  obtain ⟨x,hx,hx'⟩ := off_vec ha
  have h₀ := good_raise (a:=a) hf (hb (hg.decreasing (show a-1 ≤ a by omega) hx))
  refine ⟨_,h₀,step_raise hf hx',inf_le_inf_right _ (le_raise _ _ _),fun e ↦ hx' ?_⟩
  have hh : x ∈ raise F a x a := by
    rw [raise,if_pos rfl]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact (show x ∈ F a ⊓ G a from e a ⟨hh,hx⟩).1

theorem degree_order (hf : Good F) (hg : Good G) (h : G ≤ F) :
    degree (⊤ : Submodule L V) G ≤ degree ⊤ F := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  exact (degree_strict hf hg e).le

theorem next (hf : Good F) (hg : Good G)
    (he : degree (⊤ : Submodule L V) F = degree ⊤ G) (hne : F≠G) :
    ∃ T, Good T ∧ Adjacent F T ∧
      degree (⊤ : Submodule L V) (F ⊓ G) < degree ⊤ (T ⊓ G) := by
  have h : ¬F ≤ G := fun e ↦ (degree_strict hg hf (lt_of_le_of_ne e hne)).ne he
  obtain ⟨U,s,hs⟩ := step_toward hf hg h
  have hu := s.good hf
  have h' : ¬G ≤ U := by
    intro e
    have h₁ := degree_order hu hg e
    have h₂ := s.total hf
    linarith only [h₁,h₂,he]
  obtain ⟨T,ht,r,hr⟩ := step_from hu hg h'
  exact ⟨T,ht,⟨U,s,r⟩,degree_strict (ht.inter hg) (hf.inter hg)
    (lt_of_le_of_lt (le_inf hs inf_le_right) hr)⟩

#print axioms next
end BUFM.Periods.FilteredDescent
end

end


-- CFConnect
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


def distance (F G : ℤ → Submodule L V) :=
  (degree (⊤ : Submodule L V) G - degree ⊤ (F ⊓ G)).num.toNat

theorem distance_eq (hf : Good F) (hg : Good G) :
    (distance F G:ℚ) = degree (⊤ : Submodule L V) G - degree ⊤ (F ⊓ G) := by
  have hi := hf.inter hg
  have hc := degree_order hg hi inf_le_right
  obtain ⟨m,hm⟩ := total_int ⊤ hg.decreasing hg.first hg.last
  obtain ⟨n,hn⟩ := total_int ⊤ hi.decreasing hi.first hi.last
  have h : 0 ≤ m-n := sub_nonneg.mpr (by rw [hm,hn] at hc;exact_mod_cast hc)
  rw [distance,hm,hn,←Int.cast_sub,Rat.num_intCast,←Int.cast_natCast,Int.toNat_of_nonneg h]

theorem connected (hf : Good F) (hg : Good G)
    (he : degree (⊤ : Submodule L V) F = degree ⊤ G)
    {P : (ℤ → Submodule L V) → Prop} (base : P G)
    (step : ∀ F, Good F → degree (⊤ : Submodule L V) F = degree ⊤ G →
      (∃ T, Good T ∧ Adjacent F T ∧ P T) → P F) : P F := by
  suffices ∀ n : ℕ, distance F G = n → P F from this _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rintro rfl
    by_cases e : F=G
    · rwa [e]
    obtain ⟨T,ht,ha,hh⟩ := next hf hg he e
    have h₀ : distance T G < distance F G := by
      rw [←Nat.cast_lt (α:=ℚ),distance_eq ht hg,distance_eq hf hg]
      exact sub_lt_sub_left hh _
    have hp := ih _ h₀ ht ((ha.total hf ht).symm.trans he) rfl
    exact step F hf he ⟨T,ht,ha,hp⟩

#print axioms connected
end BUFM.Periods.FilteredDescent
end

end


-- CFForce
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


theorem down_outside (hf : Good F) (hw : W ≠ ⊤) :
    ∃ G, Good G ∧ Step F G ∧ degree W G = degree W F := by
  obtain ⟨a,ha⟩ := hf.first
  obtain ⟨b,hb⟩ := hf.last
  let s : Set ℤ := {i | a ≤ i ∧ ¬F i ≤ W}
  have hs : s.Finite := (Set.finite_Icc a b).subset fun i hi ↦
    ⟨hi.1,le_of_not_gt fun e ↦ hi.2 ((hf.decreasing e.le).trans (hb.le.trans bot_le))⟩
  have h : s.Nonempty := ⟨a,le_rfl,fun he ↦ hw (top_unique (ha.symm.le.trans he))⟩
  obtain ⟨j,hj,hm⟩ := hs.exists_maximal_wrt id _ h
  have hk : F (j+1) ≤ W := Classical.byContradiction fun e ↦
    (show j ≠ j+1 by omega) (hm _ ⟨hj.1.trans (show j ≤ j+1 by omega),e⟩ (by simp))
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hj.2
  obtain ⟨q,hq,hq'⟩ := separator hx'
  have hq₀ : W ≤ LinearMap.ker q := fun y hy ↦ hq' _ hy
  let G := drop F j (LinearMap.ker q)
  have hg : Good G := good_drop hf (hk.trans hq₀)
  refine ⟨G,hg,⟨j,x,q,hx,hq,hk.trans hq₀,rfl⟩,?_⟩
  have he : W ⊓ G j = W ⊓ F j := by
    rw [show G j=F j ⊓ LinearMap.ker q from if_pos rfl,←inf_assoc,
      inf_eq_left.mpr (inf_le_left.trans hq₀)]
  apply sub_eq_zero.mp
  rw [one_gap _ hg.decreasing hf.decreasing hg.first hg.last hf.first hf.last
    (a:=j) (fun _ hj ↦ if_neg hj),he,sub_self]

theorem up_inside (hf : Good F) (hw : W ≠ ⊥) :
    ∃ G, Good G ∧ Step G F ∧ degree W G - degree W F = 1 := by
  obtain ⟨x,hx⟩ := (nontrivial_iff_exists_ne (0 : W)).mp
    (Submodule.nontrivial_iff_ne_bot.mpr hw)
  have hx₀ : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
  obtain ⟨j,hj,hk⟩ := some_step hf.decreasing hf.first hf.last _ hx₀
  let G := raise F (j+1) x.val
  have hg : Good G := good_raise hf (by rw [add_sub_cancel_right];exact hj)
  have s : Step G F := step_raise hf hk
  obtain ⟨a,y,q,hy,hq,hq',he⟩ := s
  have hxg : x.val ∈ G (j+1) := by
    rw [show G (j+1)=F (j+1) ⊔ Submodule.span L {x.val} from if_pos rfl]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have ha : j+1=a := by
    by_contra h
    apply hk
    rw [he]
    rw [drop,if_neg h]
    exact hxg
  subst a
  have hq₀ : q x.val ≠ 0 := by
    intro h
    apply hk
    rw [he]
    rw [drop,if_pos rfl]
    exact ⟨hxg,h⟩
  refine ⟨G,hg,⟨_,_,_,hy,hq,hq',he⟩,?_⟩
  rw [he]
  exact (gap_drop hg hq' (W.smul_mem (q x.val)⁻¹ x.property)
    ((G _).smul_mem _ hxg) (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hq₀])).1

theorem adjust (hf : Good F) (hw : W ≠ ⊥) (hw' : W ≠ ⊤) (m : ℕ) :
    ∃ G, Good G ∧ degree (⊤ : Submodule L V) G = degree ⊤ F ∧
      degree W G = degree W F + m := by
  induction m with
  | zero => exact ⟨F,hf,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨G,hg,he,he'⟩ := ih
    obtain ⟨T,ht,s,hs⟩ := down_outside hg hw'
    obtain ⟨U,hu,r,hr⟩ := up_inside ht hw
    have h₁ : Adjacent U G := ⟨T,r,s⟩
    refine ⟨U,hu,(h₁.total hu hg).trans he,?_⟩
    rw [Nat.cast_succ]
    linarith only [hr,hs,he']

#print axioms adjust
end BUFM.Periods.FilteredDescent
end

end


-- TSeparate
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


variable {T : ℤ → Submodule L V}

theorem Step.separate (s : Step F T) (hf : Good F) (hg : Good G)
    (ht : T ≤ G) (hn : ¬ F ≤ G) :
    ∃ (a : ℤ) (x : V) (q : V →ₗ[L] L), x ∈ F a ∧ q x=1 ∧ F (a+1) ≤ LinearMap.ker q ∧
      G a ≤ LinearMap.ker q ∧ T=drop F a (LinearMap.ker q) := by
  obtain ⟨a,ha,hb⟩ := off_max hf hg hn
  obtain ⟨x,hx,hy⟩ := off_vec ha
  obtain ⟨q,hq,hq'⟩ := separator hy
  have h₀ : G a ≤ LinearMap.ker q := fun y hy ↦ hq' y hy
  have h₁ := hb.trans ((hg.decreasing (show a ≤ a+1 by omega)).trans h₀)
  refine ⟨a,x,q,hx,hq,h₁,h₀,?_⟩
  have h₂ : T ≤ drop F a (LinearMap.ker q) := by
    intro i
    rw [drop]
    split
    next e =>
      subst i
      exact le_inf (s.le _) ((ht a).trans h₀)
    exact s.le _
  have h₃ : Step F (drop F a (LinearMap.ker q)) := ⟨a,x,q,hx,hq,h₁,rfl⟩
  rcases h₂.eq_or_lt with e|e
  · exact e
  exact False.elim ((degree_strict (h₃.good hf) (s.good hf) e).ne
    (sub_right_inj.mp ((s.total hf).trans (h₃.total hf).symm)))

theorem Step.down (s : Step F T) (hf : Good F) (a : ℤ) : F a ≤ T (a-1) := by
  obtain ⟨b,x,q,hx,hq,hk,rfl⟩ := s
  rw [drop]
  split
  next e =>
    subst b
    rw [sub_add_cancel] at hk
    exact le_inf (hf.decreasing (by omega)) hk
  exact hf.decreasing (by omega)

#print axioms Step.separate
end BUFM.Periods.FilteredDescent
end

end


-- DyadReflect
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

include s

theorem mirror (hm : 26*d<m) (f : Fails u) :
    ∃ q l : k, q^m=1 ∧ ∀ i, u i = q^i.val*(l*u (-i)) := by
  have e := s.proportional (s.ninth hm f)
  refine ⟨s.X 1^s.b/s.X 1^s.a,s.P.eval 0/s.Q.eval 0,?_,fun i ↦ ?_⟩
  · rw [div_pow,← pow_mul,← pow_mul,mul_comm s.b,mul_comm s.a,pow_mul,pow_mul _ m s.a,
      s.period,one_pow,one_pow,div_one]
  have t := congrArg (Polynomial.eval (s.X i)) e
  rw [eval_mul,eval_mul,eval_C,eval_C,s.evalP,s.evalQ] at t
  rw [div_pow,← pow_mul,← pow_mul,mul_comm s.b,mul_comm s.a,pow_mul,pow_mul _ i.val s.a,
    ← s.val]
  have n := s.nonzero i
  have z := s.qn
  field_simp
  linear_combination t

theorem triangle (hm : 26*d<m)
    (nr : ∀ q : k, q^m=1 → ∀ l : k, (∀ i, u i = q^i.val*(l*u (-i))) → False) :
    ∃ i j, Good u i ∧ Good u j ∧ Good u (i+j) ∧ (cycle u i j)^9 ≠ (back u i j)^9 := by
  by_contra! h
  obtain ⟨q,l,m,f⟩ := s.mirror hm h
  exact nr q m l f

end Laurent
end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadInterval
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

open Polynomial

def sample (ζ : kˣ) (i : ZMod D.m) := root ζ ((two D.odd).inv*i)

theorem sample_add (h : IsPrimitiveRoot ζ D.m) (i j : ZMod D.m) :
    sample D ζ (i+j)=sample D ζ i*sample D ζ j := by
  rw [sample,sample,sample,mul_add,root_add h]

theorem sample_inj (h : IsPrimitiveRoot ζ D.m) : Injective (sample D ζ) :=
  (root_injective h).comp (fun _ _ u ↦ (two D.odd)⁻¹.isUnit.mul_right_inj.mp u)

theorem to_sample (h : IsPrimitiveRoot ζ D.m)
    (z : ℤ) (a : ℕ) (hz : 0≤z+a) (i : ZMod D.m) :
    sample D ζ i^(z+a).toNat =
    root ζ ((two D.odd).inv*(z:ZMod D.m)*i)*sample D ζ i^a := by
  rw [sample,← root_mul h,← root_mul h,← root_add h,← Int.cast_natCast,
    Int.toNat_of_nonneg hz,Int.cast_add,Int.cast_natCast]
  congr 1
  ring

theorem interval (h : IsPrimitiveRoot ζ D.m) (c : ι → k) (nc : ∀ i, c i≠0)
    (z : ι → ℤ) (iz : Injective z)
    (lim : ∀ i, -(D.n:ℤ)-6 ≤ z i ∧ z i ≤ (D.n:ℤ)+6) (neg : ∃ i, z i<0) :
    ∃ (a : ℕ) (P : k[X]), 0<a ∧ a ≤ D.n+6 ∧ P.natDegree ≤ 2*(D.n+6) ∧ P.eval 0≠0 ∧
      ∀ i, P.eval (sample D ζ i) =
        (∑ j, c j*root ζ ((two D.odd).inv*(z j:ZMod D.m)*i))*sample D ζ i^a := by
  obtain ⟨j,hj⟩ := neg
  obtain ⟨t,_,min⟩ := Finset.exists_min_image Finset.univ z ⟨j,Finset.mem_univ _⟩
  have lo (i) := min i (Finset.mem_univ _)
  have n : z t<0 := lt_of_le_of_lt (lo j) hj
  let a := (-z t).toNat
  have ea : (a:ℤ) = -z t := Int.toNat_of_nonneg (by omega)
  let P := ∑ j, monomial (z j+a).toNat (c j)
  have m := lim t
  refine ⟨a,P,by omega,by omega,?_,?_,fun i ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_monomial_le _).trans ?_
    have l := lim i
    omega
  · unfold P
    rw [eval_finset_sum,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rw [eval_monomial,ea,add_neg_cancel,Int.toNat_zero,pow_zero,mul_one]
      exact nc _
    intro i _ hi
    have p : (z i+a).toNat≠0 := by
      intro he
      apply hi (iz _)
      have := lo i
      omega
    rw [eval_monomial,zero_pow p,mul_zero]
  unfold P
  rw [eval_finset_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have := lo l
  rw [eval_monomial,to_sample D h _ _ (by omega),mul_assoc (c l)]

end BUFM.Dwork.Pencils.Dyad
end


end
