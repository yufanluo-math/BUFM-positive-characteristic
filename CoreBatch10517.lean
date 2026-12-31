import CoreBatch10499
import BUFM.CosetRegular
import Positive.JordanFlag
import CoreBatch00758
import CoreBatch00453
import CoreBatch00402
import CoreBatch00369


-- BlkSymmetry
section


/-! # Commutator weights and monomial permutations -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}

theorem Supported.add (h : Supported H w) (h' : Supported H v) :
    Supported H (fun i ↦ w i + v i) := by
  intro z
  rw [ray_add]
  exact H.mul_mem (h z) (h' z)

theorem Supported.mul (h : Supported H w) (N : ℤ) :
    Supported H (fun i ↦ N * w i) := by
  intro z
  simpa only [ray,zpow_mul] using h (z ^ N)

theorem supp_sum {I : Type u} [Fintype I] (a : I → ι → ℤ)
    (ha : ∀ i, Supported H (a i)) : Supported H (fun r ↦ ∑ i, a i r) := by
  have hs (s : Finset I) : Supported H (fun r ↦ ∑ i ∈ s, a i r) := by
    induction s using Finset.induction_on with
    | empty =>
      intro z
      have h : ray (fun _ : ι ↦ (0:ℤ)) z = 1 := by apply Units.ext;simp [ray]
      simp only [Finset.sum_empty,h,H.one_mem]
    | @insert i s h ih =>
      simp only [Finset.sum_insert h]
      exact (ha i).add ih
  exact hs Finset.univ

theorem ray_swap {σ : Equiv.Perm ι} (ha : ∀ i, Carries A i (σ i))
    (w : ι → ℤ) (z : kˣ) :
    ray (fun i ↦ w (σ i)) z = A⁻¹ * ray w z * A := by
  rw [mul_assoc,eq_inv_mul_iff_mul_eq]
  apply Units.ext
  ext i j
  rw [Units.val_mul,Units.val_mul,ray,ray,dia_val,dia_val,Matrix.mul_diagonal,diagonal_mul]
  by_cases e : i = σ j
  · subst i;exact mul_comm _ _
  rw [ha j i e,mul_zero,zero_mul]

theorem Supported.symm (h : Supported H w) (σ : perms H) :
    Supported H (fun i ↦ w (σ.val i)) := by
  obtain ⟨A,hA,hσ⟩ := σ.property
  intro z
  rw [ray_swap hσ]
  exact H.mul_mem (H.mul_mem (H.inv_mem hA) (h z)) hA

theorem Supported.diff (h : Supported H w) (σ : perms H) :
    Supported ⁅H,H⁆ (fun i ↦ w i - w (σ.val i)) := by
  obtain ⟨A,hA,hσ⟩ := σ.property
  intro z
  simp only [sub_eq_add_neg,ray_add,ray_neg,ray_swap hσ]
  have he := Subgroup.commutator_mem_commutator (h z) (H.inv_mem hA)
  rw [commutatorElement_def] at he
  simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc] using he


end BUFM.SingleBlock.Direct
end

end


-- BlkOrbit
section


/-! # The permutation average of any regular cocharacter is scalar -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}

theorem perturb [Nonempty ι] (hw : Injective w) (v : ι → ℤ) :
    ∃ N : ℤ, ∃ i j : ι,
      (∀ r, r ≠ i → w i + N * v i < w r + N * v r) ∧
      (∀ r, r ≠ j → w r + N * v r < w j + N * v j) ∧
      (∀ r, v i ≤ v r) ∧ (∀ r, v r ≤ v j) := by
  obtain ⟨m,_,hm⟩ := Finset.univ.exists_max_image
    (fun p : ι × ι ↦ w p.1 - w p.2) Finset.univ_nonempty
  let N := w m.1 - w m.2 + 1
  let a := fun i ↦ w i + N * v i
  have hb (i j : ι) : w i - w j < N :=
    Int.lt_add_one_iff.mpr (hm (i,j) (Finset.mem_univ _))
  have hn : 0 < N := by simpa using hb m.1 m.1
  have h (i j : ι) (e : v i < v j) : a i < a j := by
    have h' := mul_le_mul_of_nonneg_left (show v i + 1 ≤ v j by omega) hn.le
    rw [mul_add,mul_one] at h'
    unfold a
    have := hb i j
    omega
  have hi : Injective a := by
    intro i j e
    rcases lt_trichotomy (v i) (v j) with hl|he|hl
    · exact ((h _ _ hl).ne e).elim
    · unfold a at e
      rw [he] at e
      exact hw (add_right_cancel e)
    · exact ((h _ _ hl).ne e.symm).elim
  obtain ⟨i,_,h₁⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  obtain ⟨j,_,h₂⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  exact ⟨N,i,j,fun r e ↦ lt_of_le_of_ne (h₁ r (Finset.mem_univ _)) (hi.ne e.symm),
    fun r e ↦ lt_of_le_of_ne (h₂ r (Finset.mem_univ _)) (hi.ne e),
    fun r ↦ le_of_not_gt fun h' ↦ not_le_of_gt (h _ _ h') (h₁ r (Finset.mem_univ _)),
    fun r ↦ le_of_not_gt fun h' ↦ not_le_of_gt (h _ _ h') (h₂ r (Finset.mem_univ _))⟩

theorem scalar [IsAlgClosed k] [Nonempty ι] (hc : hull H = H) (hs : Simple H)
    (h : Supported H w) (hin : Injective w) (s : kˣ) (sep : Injective fun i ↦ s ^ w i)
    (hv : Supported H v) (hfixed : ∀ σ : perms H, ∀ i, v (σ.val i) = v i) :
    ∀ i j, v i = v j := by
  obtain ⟨N,i,j,hi,hj,mi,mj⟩ := perturb hin v
  obtain ⟨A,hA,u⟩ := extremes hc hs (h.add (hv.mul N)) hi hj
  obtain ⟨σ,hσ⟩ := monomial hc h hA u s sep
  have eq := hfixed σ i
  rw [hσ] at eq
  intro r t
  have := mi r
  have := mi t
  have := mj r
  have := mj t
  omega


end BUFM.SingleBlock.Direct
end

end


-- BlkDerived
section


/-! # A separating cocharacter of the abstract commutator group -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}

theorem derivedRay [IsAlgClosed k] [Nonempty ι] (hc : hull H = H) (hs : Simple H)
    (h : Supported H w) (hin : Injective w) (s : kˣ) (sep : Injective fun i ↦ s ^ w i) :
    ∃ v : ι → ℤ, Supported ⁅H,H⁆ v ∧ Injective v := by
  let b := fun i ↦ ∑ σ : perms H, w (σ.val i)
  have hb : Supported H b :=
    supp_sum (fun (σ : perms H) i ↦ w (σ.val i)) h.symm
  have he (σ : perms H) (i : ι) : b (σ.val i) = b i :=
    Equiv.sum_comp (Equiv.mulRight σ) (fun τ : perms H ↦ w (τ.val i))
  have h₀ := scalar hc hs h hin s sep hb he
  let a := fun (σ : perms H) i ↦ w i - w (σ.val i)
  refine ⟨(fun i ↦ ∑ σ, a σ i),supp_sum a h.diff,?_⟩
  intro i j h'
  simp only [a,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h'
  have h₁ : (Fintype.card (perms H) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  change _ - b i = _ - b j at h'
  rw [h₀ i j] at h'
  exact hin (mul_left_cancel₀ h₁ (sub_left_inj.mp h'))

def Separates (s : kˣ) (ι : Type u) : Prop :=
  ∀ v : ι → ℤ, Injective v → Injective fun i ↦ s ^ v i

theorem ray_upper (w : ι → ℤ) (s : kˣ) : Upper (ray w s) :=
  fun _ _ h ↦ diagonal_apply_ne _ (ne_of_gt h)

theorem ray_sep {s : kˣ} (hs : Separates s ι) (hw : Injective w)
    (d : ℕ) (hd : 0 < d) :
    Injective fun i ↦ ((ray w s).val i i)^d := by
  have h : Injective (fun i ↦ w i * d) := fun _ _ e ↦ hw
    (mul_right_cancel₀ (show (d:ℤ) ≠ 0 by exact_mod_cast hd.ne') e)
  intro i j he
  apply hs _ h
  apply Units.ext
  simpa only [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,
    ray,dia_val,diagonal_apply_eq] using he


end BUFM.SingleBlock.Direct
end

end


-- BlkCosetRay
section



/-! # The coset criterion for groups containing a separating cocharacter -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}

theorem coset [IsAlgClosed k] [Nonempty ι] (hc : hull H = H) (hs : Simple H)
    (ha : A ∈ H) (hu : Upper A) (hadj : ∀ r j, r ⋖ j → A.val r j ≠ 0)
    (h : Supported H w) (hin : Injective w) {s : kˣ} (sep : Separates s ι)
    {g : GL ι k} (hg : g ∈ H.normalizer) :
    ∃ z ∈ ⁅H,H⁆, Discriminant.value (z*g).val ≠ 0 := by
  obtain ⟨d,hd,hup⟩ := triangularRep ha hu h hin hadj hg
  obtain ⟨v,hv,hi⟩ := derivedRay hc hs h hin s (sep w hin)
  obtain ⟨n,hn⟩ := distinct_upper (ray_upper v s) hup (ray_sep sep hi)
  have he : ray v s ^ n * d ∈ derived H :=
    (derived H).mul_mem ((derived H).pow_mem (le_hull _ (hv s)) n) hd
  apply descend_discriminant he
  rw [mul_assoc]
  exact (Discriminant.unit_of_separable hn).ne_zero


end BUFM.SingleBlock.Direct
end

end


-- BlkCharacters
section


/-! # Independence of the sequences of powers in a group algebra -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}
open MvPolynomial
variable {V : Subgroup kˣ}

def natChar (x : V) : Multiplicative ℕ →* k where
  toFun n := x.val.val ^ n.toAdd
  map_one' := pow_zero _
  map_mul' a b := pow_add _ _ _

def nt (V : Subgroup kˣ) (n : ℕ) : V →* k where
  toFun x := x.val.val ^ n
  map_one' := one_pow _
  map_mul' a b := mul_pow _ _ _

theorem nt_injective (p : MonoidAlgebra k V)
    (h : ∀ n, MonoidAlgebra.lift k V k (nt V n) p = 0) : p = 0 := by
  have hi : Injective (natChar (V:=V)) := by
    intro x y h
    have e : x.val.val ^ 1 = y.val.val ^ 1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    rw [pow_one,pow_one] at e
    exact Subtype.ext (Units.ext e)
  have hl := (linearIndependent_monoidHom (Multiplicative ℕ) k).comp _ hi
  change LinearIndependent k (fun x : V ↦ ⇑(natChar x)) at hl
  have he : ∑ x ∈ p.support, p x • (⇑(natChar x)) = 0 := by
    funext n
    rw [Finset.sum_apply]
    specialize h n.toAdd
    rw [MonoidAlgebra.lift_apply] at h
    exact h
  apply Finsupp.ext
  intro x
  by_cases hx : x ∈ p.support
  · exact linearIndependent_iff'.mp hl _ p he x hx
  · exact not_not.mp (mt (Finsupp.mem_support_iff.mpr) hx)


end BUFM.SingleBlock.Direct
end

end


-- BlkCharHull
section


/-! # All character specializations lie in the closure of the cyclic subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}
open MvPolynomial
variable {V : Subgroup kˣ}

def universalDiag (a : ι → V) : Bool × ι × ι → MonoidAlgebra k V :=
  fun t ↦ if t.2.1 = t.2.2 then
    MonoidAlgebra.single (if t.1 then (a t.2.1)⁻¹ else a t.2.1) 1 else 0

theorem character_eval (a : ι → V) (f : V →* kˣ) (p : Pol ι k) :
    MonoidAlgebra.lift k V k ((Units.coeHom k).comp f) (aeval (universalDiag a) p) =
      plug (dia fun i ↦ f (a i)) p := by
  let φ := MonoidAlgebra.lift k V k ((Units.coeHom k).comp f)
  have he : φ.comp (aeval (universalDiag a)) =
      aeval (coords (dia fun i ↦ f (a i))) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨b,i,j⟩
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    by_cases e : i = j
    · subst j
      cases b <;> simp [φ,universalDiag,MonoidAlgebra.lift_single,coords,dia]
    · cases b <;> simp [φ,universalDiag,e,coords,dia,diagonal_apply_ne _ e]
  exact DFunLike.congr_fun he p

theorem dia_pow (a : ι → kˣ) (n : ℕ) :
    dia (fun i ↦ a i ^ n) = (dia a) ^ n := by
  induction n with
  | zero => apply Units.ext; simp
  | succ n ih =>
    simp only [pow_succ,dia_mul,ih]

theorem characters (hc : hull H = H) {a : ι → V}
    (ha : dia (fun i ↦ (a i).val) ∈ H) (f : V →* kˣ) : dia (fun i ↦ f (a i)) ∈ H := by
  apply le_of_eq hc
  intro p hp
  rw [← character_eval]
  suffices hh : aeval (universalDiag a) p = 0 by rw [hh,map_zero]
  apply nt_injective
  intro n
  let g : V →* kˣ :=
    ⟨⟨fun x ↦ x.val ^ n,one_pow n⟩,fun x y ↦ mul_pow x.val y.val n⟩
  have he : nt V n = (Units.coeHom k).comp g := by
    ext x
    exact (Units.val_pow_eq_pow_val _ _).symm
  rw [he,character_eval]
  apply hp
  change dia (fun i ↦ (a i).val ^ n) ∈ H
  rw [dia_pow (fun i ↦ (a i).val)]
  exact H.pow_mem ha _


end BUFM.SingleBlock.Direct
end

end


-- BlkAvoid
section


/-! # Separation of any finite list by one integral linear functional -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Module
variable {ι : Type u} [Fintype ι] {D : Type u} [AddCommGroup D] [Module ℤ D]

theorem avoid {b : ι → D} (h : ∀ i j, i ≠ j →
    ∃ f : D →ₗ[ℤ] ℤ, f (b i) ≠ f (b j)) :
    ∃ f : D →ₗ[ℤ] ℤ, Injective (fun i ↦ f (b i)) := by
  have go (s : Finset (ι × ι)) : ∃ f : D →ₗ[ℤ] ℤ, ∀ p ∈ s,
      f (b p.1) = f (b p.2) → p.1 = p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨f,hf⟩ := ih
      by_cases hx : f (b x.1) = f (b x.2) → x.1 = x.2
      · exact ⟨f,(Finset.forall_mem_insert _ _ _).mpr ⟨hx,hf⟩⟩
      push_neg at hx
      obtain ⟨g,hg⟩ := h x.1 x.2 hx.2
      obtain ⟨m,hm⟩ := Finite.bddAbove_range (fun p : ι × ι ↦ g (b p.1) - g (b p.2))
      let N := m + 1
      have hb (p q : ι) : g (b p) - g (b q) < N := Int.lt_add_one_iff.mpr (hm ⟨(p,q),rfl⟩)
      have hn : 0 < N := by simpa using hb x.1 x.1
      let l := N • f + g
      have hh {p q : ι} (e : f (b p) < f (b q)) : l (b p) < l (b q) := by
        have he := mul_le_mul_of_nonneg_left (show f (b p) + 1 ≤ f (b q) by omega) hn.le
        rw [mul_add,mul_one] at he
        have := hb p q
        simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
        omega
      refine ⟨l,(Finset.forall_mem_insert _ _ _).mpr ⟨?_,?_⟩⟩
      · simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hx.1]
        exact fun e ↦ (hg (add_left_cancel e)).elim
      · intro p hp e
        apply hf p hp
        exact le_antisymm (le_of_not_gt fun h' ↦ (hh h').ne e.symm)
          (le_of_not_gt fun h' ↦ (hh h').ne e)
  obtain ⟨f,hf⟩ := go Finset.univ
  exact ⟨f,fun i j ↦ hf (i,j) (Finset.mem_univ _)⟩

theorem integral_sep [Module.Free ℤ D] {b : ι → D} (h : Injective b) :
    ∃ f : D →ₗ[ℤ] ℤ, Injective (fun i ↦ f (b i)) := by
  apply avoid
  intro i j hij
  let e := Module.Free.chooseBasis ℤ D
  by_contra! q
  exact hij (h (e.repr.injective (Finsupp.ext fun n ↦ q (e.coord n))))


end BUFM.SingleBlock.Direct
end

end


-- BlkLog
section


/-! # An integral character separating a finite list modulo torsion -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}
open MvPolynomial
variable {V : Subgroup kˣ}

theorem integral_log [Group.FG V] {a : ι → V}
    (h : ∀ i j, i ≠ j → ¬IsOfFinOrder (a i / a j)) :
    ∃ f : Additive V →ₗ[ℤ] ℤ, Injective fun i ↦ f (Additive.ofMul (a i)) := by
  haveI : Module.Finite ℤ (Additive V) :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_addMonoid_fg.mpr
      (Monoid.fg_iff_add_fg.mp (Group.fg_iff_monoid_fg.mp inferInstance)))
  let t := Submodule.torsion ℤ (Additive V)
  let b := fun i ↦ t.mkQ (Additive.ofMul (a i))
  have hi : Injective b := by
    intro i j he
    by_contra hne
    apply h i j hne
    have he' : t.mkQ (Additive.ofMul (a i) - Additive.ofMul (a j)) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact he
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he'
    obtain ⟨d,hd⟩ := (Submodule.mem_torsion_iff _).mp he'
    exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨d.val,nonZeroDivisors.ne_zero d.property,
      congrArg Additive.toMul hd⟩
  obtain ⟨f,hf⟩ := integral_sep hi
  exact ⟨f.comp t.mkQ,hf⟩

def applyLog (f : Additive V →ₗ[ℤ] ℤ) (z : kˣ) : V →* kˣ where
  toFun x := z ^ f (Additive.ofMul x)
  map_one' := by change z ^ f 0 = 1; rw [map_zero,zpow_zero]
  map_mul' x y := by
    change z ^ f (Additive.ofMul x + Additive.ofMul y) = _
    rw [map_add,zpow_add]


end BUFM.SingleBlock.Direct
end

end


-- BlkPowerRay
section


/-! # A regular one-parameter subgroup from a cyclic diagonal group -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}
variable {w v : ι → ℤ}
open MvPolynomial
variable {V : Subgroup kˣ}

def FreeList (a : ι → kˣ) : Prop :=
  ∀ n : ℕ, 0 < n → Injective (fun i ↦ (a i)^n)

theorem FreeList.nontorsion {a : ι → kˣ} (h : FreeList a)
    (i j : ι) (hij : i ≠ j) : ¬IsOfFinOrder (a i / a j) := by
  rw [← orderOf_eq_zero_iff,orderOf_eq_zero_iff']
  intro n hn he
  rw [div_pow,div_eq_one] at he
  exact hij (h n hn he)

theorem FreeList.choose {a : ι → kˣ} (h : FreeList a) : ∃ s : kˣ, Separates s ι := by
  rcases subsingleton_or_nontrivial ι with hi|hi
  · exact ⟨1,fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  refine ⟨a i / a j,fun w hw r t he ↦ hw ?_⟩
  have hd := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr he
  rw [orderOf_eq_zero (h.nontorsion i j hij),Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at hd
  exact hd

theorem FreeList.support {a : ι → kˣ} (h : FreeList a) (hc : hull H = H) (ha : dia a ∈ H) :
    ∃ w : ι → ℤ, Supported H w ∧ Injective w := by
  let U := Subgroup.closure (Set.range a)
  haveI : Group.FG U := Group.closure_finite_fg _
  let b : ι → U := fun i ↦ ⟨a i,Subgroup.subset_closure (Set.mem_range_self i)⟩
  have q (i j : ι) (e : i ≠ j) : ¬IsOfFinOrder (b i / b j) := by
    intro hh
    apply h.nontorsion i j e
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hh
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
    exact congrArg U.subtype he
  obtain ⟨f,hf⟩ := integral_log q
  exact ⟨_,fun z ↦ characters (a:=b) hc ha (applyLog f z),hf⟩

theorem diagonal_coset [IsAlgClosed k] [Nonempty ι] (hc : hull H = H) (hs : Simple H)
    (ha : A ∈ H) (hu : Upper A) (hadj : ∀ r j, r ⋖ j → A.val r j ≠ 0)
    {a : ι → kˣ} (h : FreeList a) (hd : dia a ∈ H) {g : GL ι k} (hg : g ∈ H.normalizer) :
    ∃ z ∈ ⁅H,H⁆, Discriminant.value (z*g).val ≠ 0 := by
  obtain ⟨w,hw,hi⟩ := h.support hc hd
  obtain ⟨s,hsep⟩ := h.choose
  exact coset hc hs ha hu hadj hw hi hsep hg


end BUFM.SingleBlock.Direct
end

end


-- BlkEigen
section


/-! # Eigenvectors adapted to the flag of an upper triangular matrix -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

theorem column (hu : Upper M) (h : Injective fun i ↦ M.val i i) (i : ι) :
    ∃ v : ι → k, v i ≠ 0 ∧ (∀ j, i < j → v j = 0) ∧
      ∀ j, (M.val *ᵥ v) j = M.val i i * v j := by
  let D := diagonal fun _ : ι ↦ M.val i i
  have hd : (M.val-D).det = 0 := by
    rw [det_of_upperTriangular (hu.sub (blockTriangular_diagonal _))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [D])
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.sub_mulVec,sub_eq_zero] at e
  have ev (j : ι) : (M.val *ᵥ v) j = M.val i i * v j :=
    (congrFun e j).trans (mulVec_diagonal _ _ _)
  let s := Finset.univ.filter fun j ↦ v j ≠ 0
  have hn : s.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let m := s.max' hn
  have hm : v m ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hn)).2
  have h0 (j : ι) (h' : m < j) : v j = 0 := by
    by_contra hne
    exact not_le_of_gt h' (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
  have hem : m = i := by
    apply h
    apply mul_right_cancel₀ hm
    rw [← ev m,mulVec,dotProduct,Finset.sum_eq_single m]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with a|a
      · exact mul_eq_zero_of_left (hu a) _
      · rw [h0 _ a,mul_zero]
    · simp
  rw [hem] at hm h0
  exact ⟨v,hm,h0,ev⟩

theorem eigenframe (hu : Upper M) (h : AllPowers M) :
    ∃ (Q : GL ι k) (a : ι → kˣ), Upper Q ∧ FreeList a ∧ turn Q M = dia a := by
  have hi : Injective fun i ↦ M.val i i := by simpa using upper_injective hu h 1 one_pos
  choose v hv hv' ev using column hu hi
  let X := Matrix.of fun i j ↦ v j i
  have hx : X.BlockTriangular id := fun _ _ h ↦ hv' _ _ h
  have hn : IsUnit X := by
    rw [Matrix.isUnit_iff_isUnit_det,det_of_upperTriangular hx]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv i)
  obtain ⟨Q,hQ⟩ := hn
  let a (i : ι) := Units.mk0 _ (upper_nonzero hu i)
  refine ⟨Q,a,by unfold Upper;rw [hQ];exact hx,?_,?_⟩
  · intro n hn i j eq
    apply upper_injective hu h n hn
    simpa only [a,Units.val_pow_eq_pow_val,Units.val_mk0] using congrArg Units.val eq
  · rw [turn,MulAut.conj_apply,inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,hQ,dia_val]
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact ev j i


end BUFM.SingleBlock.Direct
end

end


-- BDAdjacent
section


/-! # Adjacent entries of a single unipotent block in any adapted frame -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

theorem act_bijective (Q : GL ι k) : Bijective (action Q) :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin Q)).bijective

theorem chain {W Z : Submodule k (ι → k)} (h : Block A)
    (hw : Keeps (turn P A) W) (hz : Keeps (turn P A) Z) :
    W ≤ Z ∨ Z ≤ W := by
  have hmono (m n : ℕ) (h : m ≤ n) :
      LinearMap.ker ((action A-1)^m) ≤ LinearMap.ker ((action A-1)^n) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    intro x hx
    rw [add_comm,pow_add,LinearMap.mem_ker,Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]
  rw [turn,MulAut.conj_apply,inv_inv] at hw hz
  have he := Submodule.map_le_map_iff_of_injective (act_bijective P).1
  rw [← he W Z,← he Z W,h.unique (conjugate hw),h.unique (conjugate hz)]
  exact (le_total _ _).imp (hmono _ _) (hmono _ _)

theorem adjacent (h : Block A) (hu : Upper (turn P A)) (i j : ι) (hij : i ⋖ j) :
    (turn P A).val i j ≠ 0 := by
  intro e
  let f : (ι → k) →ₗ[k] k := LinearMap.proj i
  let W := segment (k:=k) j ⊓ LinearMap.ker f
  have hu' := (upper_iff _).mp hu
  have hw : Keeps (turn P A) W := by
    intro v hv
    refine ⟨hu' j v hv.1,?_⟩
    change action _ v i = 0
    rw [act,mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro b _
    rcases lt_trichotomy b i with h|rfl|h
    · exact mul_eq_zero_of_left (hu h) _
    · exact mul_eq_zero_of_right _ (show v b = 0 from hv.2)
    rcases lt_trichotomy b j with ht|rfl|ht
    · exact (hij.2 h ht).elim
    · rw [e,zero_mul]
    rw [hv.1 b ht,mul_zero]
  have hm (i : ι) : Pi.single i (1:k) ∈ segment i :=
    fun _ ht ↦ Pi.single_eq_of_ne ht.ne' _
  rcases chain h (hu' i) hw with a|a
  · have hn : (Pi.single i (1:k) : ι → k) i = 0 := (a (hm i)).2
    simp at hn
  · have ht : Pi.single j (1:k) ∈ W := ⟨hm j,Pi.single_eq_of_ne hij.1.ne _⟩
    have hn := a ht j hij.1
    simp at hn


end BUFM.SingleBlock.Direct
end

end


-- BlkMove
section


/-! # Changes of basis in the coset criterion -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

theorem turn_mem (P : GL ι k) (ha : A ∈ H) : turn P A ∈ pre P H := by
  change P * turn P A * P⁻¹ ∈ H
  rw [show P * turn P A * P⁻¹ = A by rw [turn,MulAut.conj_apply,inv_inv];group]
  exact ha

theorem turn_simple (P : GL ι k) (hs : Simple H) : Simple (pre P H) := by
  intro W hw
  have hw' : Invariant H (W.map (action P)) := by
    intro A hA
    apply conjugate
    have h := hw _ (turn_mem P hA)
    rwa [turn,MulAut.conj_apply,inv_inv] at h
  have hi := Submodule.map_injective_of_injective (act_bijective P).1
  rcases hs _ hw' with h|h
  · exact Or.inl (hi (by rw [h,Submodule.map_bot]))
  · exact Or.inr (hi (by rw [h,Submodule.map_top,LinearMap.range_eq_top.mpr (act_bijective P).2]))

theorem turn_normal (P : GL ι k) (h : A ∈ H.normalizer) :
    turn P A ∈ (pre P H).normalizer := by
  apply pre_eq.mp
  rw [pre_mul,show P * turn P A = A * P by rw [turn,MulAut.conj_apply,inv_inv];group,
    ← pre_mul,pre_eq.mpr h]

theorem turn_back {g : GL ι k}
    (e : ∃ z ∈ ⁅pre P H,pre P H⁆, Discriminant.value (z*turn P g).val ≠ 0) :
    ∃ z ∈ ⁅H,H⁆, Discriminant.value (z*g).val ≠ 0 := by
  obtain ⟨z,hz,he⟩ := e
  let f := (MulAut.conj P).toMonoidHom
  have h : (pre P H).map f = H :=
    Subgroup.map_comap_eq_self_of_surjective (MulAut.conj P).surjective _
  have hm : f z ∈ (⁅pre P H,pre P H⁆ : Subgroup _).map f := ⟨z,hz,rfl⟩
  rw [Subgroup.map_commutator,h] at hm
  refine ⟨f z,hm,?_⟩
  have hb (X : GL ι k) : Discriminant.value (turn P X).val = Discriminant.value X.val :=
    Discriminant.conjugation P⁻¹ X.val
  have hv : turn P (f z) = z := by
    change turn P (P*z*P⁻¹) = z
    rw [turn,MulAut.conj_apply,inv_inv]
    group
  rwa [← hb,map_mul,hv]


end BUFM.SingleBlock.Direct
end

end


-- BDFlag
section


/-! # Distinct eigenvalues in every normalizing coset, by direct equations -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

/-- In every characteristic. No hypothesis on connectedness, no Borel
conjugacy, no reductive group structure, and no density axiom. -/
theorem flag_component [IsAlgClosed k] [Nonempty ι] (hc : hull H = H) (hs : Simple H)
    {g : GL ι k} {d : ℕ} (hu : Block A) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i))
    (hm' : A ∈ H) (hd : 0 < d) (hd' : M^d ∈ H) (hg : g ∈ H.normalizer) :
    ∃ z ∈ ⁅H,H⁆, Discriminant.value (z*g).val ≠ 0 := by
  have ht := turn_upper (A:=M^d) fun i ↦ (hm i).power d
  have hv := eigenframe ht (hf.transform P hd)
  rcases hv with ⟨Q,a,hQ,ha,eq⟩
  have he (Y : GL ι k) : turn (P*Q) Y = turn Q (turn P Y) := by
    simp only [turn,MulAut.conj_apply,inv_inv,_root_.mul_inv_rev]
    group
  have hb : Upper (turn (P*Q) A) := by
    rw [he]
    change turn Q (turn P A) ∈ trig ι k
    rw [turn,MulAut.conj_apply,inv_inv]
    exact (trig ι k).mul_mem ((trig ι k).mul_mem ((trig ι k).inv_mem hQ) (turn_upper hp)) hQ
  have he' : dia a ∈ pre (P*Q) H := by
    rw [← eq,← he]
    exact turn_mem _ hd'
  exact turn_back (diagonal_coset (pre_closed _ hc) (turn_simple _ hs) (turn_mem _ hm')
    hb (adjacent hu hb) ha he' (turn_normal _ hg))


end BUFM.SingleBlock.Direct
end

end


-- BDSteps
section



/-! # A regular unipotent in the derived subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

open Ordinary

theorem steps_block (hu : Upper A) (hd : ∀ i, A.val i i = 1)
    (ha : ∀ i j, i ⋖ j → A.val i j ≠ 0) : Block A := by
  let o := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  have h (i j : ι) : rankOf o.toEquiv i < rankOf o.toEquiv j ↔ i < j := o.lt_iff_lt
  apply Stair.jordan (o:=o.toEquiv)
  refine ⟨fun i j hij ↦ hu ((h _ _).mp hij),hd,fun i j he ↦ ha i j ?_⟩
  refine ⟨(h _ _).mp (by omega),?_⟩
  intro r hir hrj
  have := (h _ _).mpr hir
  have := (h _ _).mpr hrj
  omega

theorem comm_block (hu : Upper A) (ha : ∀ i j, i ⋖ j → A.val i j ≠ 0)
    {a : ι → kˣ} (h : FreeList a) : Block ⁅dia a,A⁆ := by
  let C := ⁅dia a,A⁆
  have hc : Upper C := by
    have ht : dia a ∈ trig ι k := fun _ _ hl ↦ diagonal_apply_ne _ (ne_of_gt hl)
    rw [show C = dia a * A * (dia a)⁻¹ * A⁻¹ from commutatorElement_def _ _]
    exact (trig ι k).mul_mem ((trig ι k).mul_mem ((trig ι k).mul_mem ht hu)
      ((trig ι k).inv_mem ht)) ((trig ι k).inv_mem hu)
  have he (i j : ι) : (C * A).val i j = (a i).val * A.val i j * (a j).inv := by
    simp only [C,commutatorElement_def,inv_mul_cancel_right,Units.val_mul,← dia_inv,
      dia_val,Matrix.mul_diagonal,diagonal_mul]
    rfl
  have hd (i : ι) : C.val i i = 1 := by
    apply mul_right_cancel₀ (upper_nonzero hu i)
    rw [← upper_mul hc hu,he,mul_comm _ (A.val i i),mul_assoc,Units.val_inv,
      mul_one,one_mul]
  apply steps_block hc hd
  intro i j hij e
  have hb : Bound A j j := fun b hb ↦ hu hb
  have he' := he i j
  rw [hb.previous hij hc,hd,e,zero_mul,add_zero,one_mul] at he'
  have ht := congrArg (fun z ↦ z * (a j).val) he'
  dsimp only at ht
  rw [mul_assoc _ (a j).inv, Units.inv_val,mul_one,mul_comm (A.val _ _) ] at ht
  have hs : Injective a := by simpa using h 1 one_pos
  exact hij.1.ne' (hs (Units.ext (mul_right_cancel₀ (ha i j hij) ht)))


end BUFM.SingleBlock.Direct
end

end


-- BDKernel
section


/-! # Simplicity on a derived subgroup in the presence of the two matrices -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

theorem block_comm (hu : Block A) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i)) :
    Block ⁅M,A⁆ := by
  have ht := turn_upper hm
  have hf' : AllPowers (turn P M) := by
    simpa only [pow_one] using hf.transform P Nat.one_pos
  obtain ⟨Q,a,hQ,ha,eq⟩ := eigenframe ht hf'
  have he (Y : GL ι k) : turn (P*Q) Y = turn Q (turn P Y) := by
    simp only [turn,MulAut.conj_apply,inv_inv,_root_.mul_inv_rev]
    group
  have hb : Upper (turn (P*Q) A) := by
    rw [he]
    change turn Q (turn P A) ∈ trig ι k
    rw [turn,MulAut.conj_apply,inv_inv]
    exact (trig ι k).mul_mem ((trig ι k).mul_mem ((trig ι k).inv_mem hQ) (turn_upper hp)) hQ
  apply (turn_block (P*Q) _).mp
  rw [map_commutatorElement,he M,eq]
  exact comm_block hb (adjacent hu hb) ha

theorem simple_derived (hs : Simple H)
    (ha : A ∈ H) (hu : Block A) (hM : M ∈ H) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i)) : Simple ⁅H,H⁆ := by
  refine hs.restrict ?_ (Subgroup.commutator_mem_commutator hM ha) (block_comm hu hf hp hm)
  intro x hx
  have e := normalMap.mp (Subgroup.le_normalizer hx)
  rw [normalMap,Subgroup.map_commutator,e]


end BUFM.SingleBlock.Direct
end

end


-- BDCyclic
section






/-! # An adapted flag from the connected component of a cyclic closure -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

open Components

theorem comm_hull (h : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (a : GL ι k) (ha : a ∈ hull H) (b : GL ι k) (hb : b ∈ hull H) : a * b = b * a := by
  refine IrreducibleFamilies.equal_on_closure (morph_id.mul (morph_const b))
    ((morph_const b).mul morph_id) (fun c hc ↦ ?_) ha
  exact IrreducibleFamilies.equal_on_closure ((morph_const c).mul morph_id)
    (morph_id.mul (morph_const c)) (h c hc) hb

theorem cyclic_flag [IsAlgClosed k] [CharZero k] (hu : Block A) :
    ∃ P, ∀ i, Keeps A (flag P i) := by
  let U := Subgroup.zpowers A
  obtain ⟨H,hH⟩ := identity_part U.subtype
  let x : U := ⟨A,Subgroup.mem_zpowers A⟩
  obtain ⟨n,hn,hm⟩ := hH.some_power x
  have hc (a : GL ι k) (ha : a ∈ U.subtype.range) (b : GL ι k)
      (hb : b ∈ U.subtype.range) : a*b = b*a := by
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
    obtain ⟨n,hn'⟩ := Subgroup.mem_zpowers_iff.mp b.property
    change a.val * b.val = b.val * a.val
    rw [← hm,← hn',← zpow_add,← zpow_add,add_comm]
  have hs : IsSolvable H :=
    isSolvable_of_comm fun a b ↦ Subtype.ext (comm_hull hc _
      (hH.inside a.property) _ (hH.inside b.property))
  obtain ⟨P,hP⟩ := Kolchin.triangular ((primeIffConnected hH.closed).mpr hH.connected) hs
  have hp : ∀ i, Keeps (A^n) (flag P i) := (upper_flag _ _).mp (hP _ hm)
  refine ⟨P,fun i ↦ (hu.power hn).preserves (hp i) ?_⟩
  rw [mul_assoc,← pow_succ,pow_succ',inv_mul_cancel_left]
  exact hp i


end BUFM.SingleBlock.Direct
end

end
