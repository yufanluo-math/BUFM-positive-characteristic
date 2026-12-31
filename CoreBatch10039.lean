import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Fixed


-- RedIHrIndex
section



/-! Finite kernel and cokernel calculations for cyclic norm groups. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.ArtinIndex
open Function
open scoped Classical

variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]

def Good (f : A →* B) : Prop :=
  Nat.card f.ker ≠ 0 ∧ f.range.index ≠ 0

def Rate (f : A →* B) (n : ℕ) : Prop :=
  Good f ∧ f.range.index = Nat.card f.ker * n

lemma relindex_card (H K : Subgroup A) (h : H ≤ K) :
    Nat.card H * H.relindex K = Nat.card K := by
  simpa only [Subgroup.relindex_bot_left] using
    Subgroup.relindex_mul_relindex ⊥ H K bot_le h

lemma card_preimage (f : A →* B) (H : Subgroup B) :
    Nat.card (H.comap f) = Nat.card f.ker * Nat.card (f.range ⊓ H : Subgroup B) := by
  have h : f.ker ≤ H.comap f := fun x hx => show f x ∈ H from
    (show f x = 1 from hx).symm ▸ H.one_mem
  rw [← relindex_card _ _ h, Subgroup.relindex_ker, Subgroup.map_comap_eq]

lemma index_sup (H K : Subgroup A) :
    H.index = H.relindex K * (H ⊔ K).index := by
  rw [← Subgroup.relindex_sup_left K H,Subgroup.relindex_mul_index le_sup_left]

lemma card_inf (H K : Subgroup A) :
    Nat.card K = Nat.card (H ⊓ K : Subgroup A) * H.relindex K := by
  simpa only [Subgroup.inf_relindex_right] using
    (relindex_card (H ⊓ K) K inf_le_right).symm

lemma kernel_comp (g : B →* C) (f : A →* B) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card (f.range ⊓ g.ker : Subgroup B) :=
  card_preimage f g.ker

lemma index_comp (g : B →* C) (f : A →* B) :
    (g.comp f).range.index = (f.range ⊔ g.ker).index * g.range.index := by
  rw [MonoidHom.range_comp,Subgroup.index_map]

lemma comp_formula (g : B →* C) (f : A →* B) :
    (g.comp f).range.index * (Nat.card f.ker * Nat.card g.ker) =
      Nat.card (g.comp f).ker * (f.range.index * g.range.index) := by
  rw [kernel_comp,index_comp,card_inf f.range g.ker,index_sup f.range g.ker]
  ring

lemma Good.comp {g : B →* C} {f : A →* B} (hg : Good g) (hf : Good f) :
    Good (g.comp f) := by
  have hk := hg.1
  have hi := hf.2
  rw [card_inf f.range g.ker] at hk
  rw [index_sup f.range g.ker] at hi
  constructor
  · rw [kernel_comp]
    exact mul_ne_zero hf.1 (left_ne_zero_of_mul hk)
  rw [index_comp]
  exact mul_ne_zero (right_ne_zero_of_mul hi) hg.2

lemma Rate.comp {g : B →* C} {f : A →* B} {m n : ℕ} (hg : Rate g n) (hf : Rate f m) :
    Rate (g.comp f) (m*n) := by
  refine ⟨hg.1.comp hf.1,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero hf.1.1 hg.1.1)
  rw [comp_formula,hf.2,hg.2]
  ring

lemma Rate.bijective {f : A →* B} (h : Bijective f) : Rate f 1 := by
  unfold Rate Good
  rw [(MonoidHom.ker_eq_bot_iff _).mpr h.injective,MonoidHom.range_eq_top.mpr h.surjective,
    Subgroup.index_top]
  simp

lemma Rate.conj {f : A →* A} {g : B →* B} {n : ℕ} (hf : Rate f n) (e : A ≃* B)
    (h : ∀ x, e (f x) = g (e x)) : Rate g n := by
  have he := Rate.bijective (f:=e.toMonoidHom) e.bijective
  have ht := Rate.bijective (f:=e.symm.toMonoidHom) e.symm.bijective
  have hr := he.comp (hf.comp ht)
  rw [one_mul,mul_one, show e.toMonoidHom.comp (f.comp e.symm.toMonoidHom) = g from by
    ext b
    exact (h (e.symm b)).trans (congrArg g (e.apply_symm_apply b))] at hr
  exact hr

lemma pow_conj (e : A ≃* B) {n p : ℕ} (h : Rate (powMonoidHom p : A →* A) n) :
    Rate (powMonoidHom p : B →* B) n :=
  h.conj e (fun x => map_pow e x p)

end BUFM.ArtinIndex
end

end


-- RedIHrExact
section


/-! Multiplicativity of normalized power indices in short exact sequences. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.ArtinIndex
open Function
open scoped Classical

variable {A B : Type*} [CommGroup A] [CommGroup B]
abbrev power (A : Type*) [CommGroup A] (p : ℕ) : A →* A := powMonoidHom p

lemma power_range_subgroup (S : Subgroup A) (p : ℕ) :
    (power S p).range.index = (S.map (power A p)).relindex S := by
  have h : (power S p).range = (S.map (power A p)).comap S.subtype := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.prop,rfl⟩
    rintro ⟨a,ha,h⟩
    exact ⟨⟨a,ha⟩,Subtype.ext h⟩
  rw [h,Subgroup.index_comap,Subgroup.subtype_range]

lemma power_kernel_subgroup (S : Subgroup A) (p : ℕ) :
    Nat.card (power S p).ker = Nat.card (S ⊓ (power A p).ker : Subgroup A) := by
  have e : (power S p).ker = (power A p).ker.comap S.subtype := by
    ext x
    exact ⟨fun h => congrArg Subtype.val (show (power S p) x = 1 from h),
      fun h => Subtype.ext (show (power A p) x.val = 1 from h)⟩
  rw [e,card_preimage,Subgroup.ker_subtype,Subgroup.subtype_range]
  simp

lemma power_range_quotient (q : A →* B) (hq : Surjective q) (p : ℕ) :
    (power B p).range.index = ((power A p).range ⊔ q.ker).index := by
  have h : (power B p).range = (power A p).range.map q := by
    rw [MonoidHom.map_range, show q.comp (power A p) = (power B p).comp q from
      MonoidHom.ext (fun x => map_pow q x p),MonoidHom.range_comp,MonoidHom.range_eq_top.mpr hq,
      ← MonoidHom.range_eq_map]
  rw [h,Subgroup.index_map,MonoidHom.range_eq_top.mpr hq,Subgroup.index_top,mul_one]

lemma power_kernel_quotient (q : A →* B) (hq : Surjective q) (p : ℕ) :
    Nat.card (power B p).ker = q.ker.relindex (q.ker.comap (power A p)) := by
  rw [Subgroup.relindex_ker]
  have h : q.ker.comap (power A p) = (power B p).ker.comap q := by
    ext x
    change q (x ^ p) = 1 ↔ q x ^ p = 1
    rw [map_pow]
  rw [h,Subgroup.map_comap_eq_self_of_surjective hq]

/-- Factor the four relevant indices without division. The witnesses are
    the relative indices of the intermediate kernel and image terms. -/
lemma power_factors (q : A →* B) (hq : Surjective q) (p : ℕ) :
    ∃ a b c : ℕ,
      (power A p).range.index = a * (power B p).range.index ∧
      (power q.ker p).range.index = b * a ∧
      Nat.card (power A p).ker = Nat.card (power q.ker p).ker * c ∧
      Nat.card (power B p).ker = c * b := by
  let f := power A p
  let S := q.ker
  let H := S.comap f
  have h₁ : S.map f ≤ f.range ⊓ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,S.pow_mem hx p⟩
  have h₂ : S ⊔ f.ker ≤ H := by
    refine sup_le ?_ ?_
    · exact fun x hx => S.pow_mem hx p
    intro x hx
    change f x ∈ S
    rw [show f x = 1 from hx]
    exact S.one_mem
  have h₃ : (S ⊔ f.ker).relindex H = (S.map f).relindex (f.range ⊓ S) := by
    rw [← Subgroup.comap_map_eq,Subgroup.relindex_comap]
    unfold H
    rw [Subgroup.map_comap_eq]
  refine ⟨f.range.relindex S,(S ⊔ f.ker).relindex H,S.relindex f.ker,?_,?_,?_,?_⟩
  · rw [power_range_quotient q hq]
    exact index_sup _ _
  · rw [power_range_subgroup,h₃,← Subgroup.inf_relindex_right f.range S]
    exact (Subgroup.relindex_mul_relindex _ _ _ h₁ inf_le_right).symm
  · rw [power_kernel_subgroup]
    exact card_inf _ _
  · rw [power_kernel_quotient q hq,← Subgroup.relindex_sup_left f.ker S]
    exact (Subgroup.relindex_mul_relindex _ _ _ le_sup_left h₂).symm

theorem Rate.quotient (q : A →* B) (hq : Surjective q) {p m n : ℕ}
    (h : Rate (power A p) (m*n)) (k : Rate (power q.ker p) m) :
    Rate (power B p) n := by
  obtain ⟨a,b,c,ha,hb,hc,hd⟩ := power_factors q hq p
  have h₁ := h.1.1
  have h₂ := h.1.2
  have h₃ := k.1.2
  rw [hc] at h₁
  rw [ha] at h₂
  rw [hb] at h₃
  refine ⟨⟨by rw [hd]; exact mul_ne_zero (right_ne_zero_of_mul h₁) (left_ne_zero_of_mul h₃),
    right_ne_zero_of_mul h₂⟩,?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul h₂)
  rw [← ha,h.2,hc,hd]
  calc
    _ = (Nat.card (power q.ker p).ker * m) * (c*n) := by ring
    _ = _ := by rw [← k.2,hb]; ring

theorem Rate.middle (q : A →* B) (hq : Surjective q) {p m n : ℕ}
    (k : Rate (power q.ker p) m) (h : Rate (power B p) n) :
    Rate (power A p) (m*n) := by
  obtain ⟨a,b,c,ha,hb,hc,hd⟩ := power_factors q hq p
  have h₁ := h.1.1
  have h₂ := k.1.2
  rw [hd] at h₁
  rw [hb] at h₂
  refine ⟨⟨by rw [hc]; exact mul_ne_zero k.1.1 (left_ne_zero_of_mul h₁),
    by rw [ha]; exact mul_ne_zero (right_ne_zero_of_mul h₂) h.1.2⟩,?_⟩
  rw [ha,h.2,hc,hd]
  calc
    _ = b*a*(c*n) := by ring
    _ = _ := by rw [← hb,k.2];ring

end BUFM.ArtinIndex
end

end


-- RedIHrCyclo
section




/-! Compute the product of the conjugate difference operators on a group of norm one. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.ArtinIndex
open Polynomial Function
open scoped Classical
variable {p : ℕ} {A : Type*} [CommGroup A]

lemma product_poly (hp : p.Prime) : cyclotomic p ℤ ∣
    ((∏ i ∈ Finset.range (p-1), (1-X^(i+1))) - (p : ℤ[X])) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z p := ⟨_,Complex.isPrimitiveRoot_exp p hp.ne_zero⟩
  let f (i : ℕ) := ζ ^ (i+1)
  have he : (Finset.range (p-1)).image f = primitiveRoots p ℂ := by
    have hi : Set.InjOn f ↑(Finset.range (p-1)) := by
      intro i hi j hj e
      rw [Finset.mem_coe,Finset.mem_range] at hi hj
      exact Nat.succ.inj (hζ.pow_inj (i:=i+1) (j:=j+1) (by omega) (by omega) e)
    refine Finset.eq_of_subset_of_card_le ?_ (by
      rw [Finset.card_image_of_injOn hi,Finset.card_range,hζ.card_primitiveRoots,Nat.totient_prime hp])
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    apply (mem_primitiveRoots hp.pos).mpr
    exact hζ.pow_of_coprime _ (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hv := eval_one_cyclotomic_prime (R:=ℂ) (p:=p)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ,← he,eval_prod,Finset.prod_image] at hv
  · rw [cyclotomic_eq_minpoly hζ hp.pos]
    apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos)
    simpa only [map_sub,map_prod,map_one,map_pow,aeval_X,aeval_natCast,sub_eq_zero,
      eval_sub,eval_X,eval_C,eval_pow,f] using hv
  · intro i hi j hj e
    rw [Finset.mem_range] at hi hj
    exact Nat.succ.inj (hζ.pow_inj (i:=i+1) (j:=j+1) (by omega) (by omega) e)

abbrev delta (s : MulAut A) (i : ℕ) : A →* A :=
  (MonoidHom.id A) / (s^i).toMonoidHom

def chain (s : MulAut A) : ℕ → (A →* A)
  | 0 => MonoidHom.id A
  | i+1 => (chain s i).comp (delta s (i+1))

abbrev trans (s : MulAut A) : AddMonoid.End (Additive A) :=
  MonoidHom.toAdditive s.toMonoidHom

lemma trans_pow (s : MulAut A) (i : ℕ) (x : A) :
    (trans s ^ i) (Additive.ofMul x) = Additive.ofMul ((s^i) x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact ih (s x)

lemma chain_map (s : MulAut A) (k : ℕ) (x : A) :
    (aeval (trans s) (∏ i ∈ Finset.range k, (1-X^(i+1) : ℤ[X]))) (Additive.ofMul x) =
      Additive.ofMul (chain s k x) := by
  induction k generalizing x with
  | zero => rw [Finset.range_zero,Finset.prod_empty,map_one];rfl
  | succ k ih =>
    rw [Finset.prod_range_succ,map_mul,map_sub,map_one,map_pow,aeval_X]
    change (aeval (trans s) _) (Additive.ofMul x - (trans s ^ (k+1)) (Additive.ofMul x)) = _
    rw [trans_pow]
    exact ih (x / ((s ^ (k+1)) x))

lemma norm_map (s : MulAut A) (p : ℕ) (x : A) :
    (aeval (trans s) (∑ i ∈ Finset.range p, (X^i : ℤ[X]))) (Additive.ofMul x) =
      Additive.ofMul (∏ i ∈ Finset.range p, (s^i) x) := by
  induction p with
  | zero => rw [Finset.range_zero,Finset.sum_empty,map_zero,Finset.prod_empty];rfl
  | succ p ih =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ,map_add,map_pow,aeval_X,
      AddMonoidHom.add_apply,ih,trans_pow]
    rfl

lemma chain_product {s : MulAut A} (hp : p.Prime)
    (hn : ∀ x, ∏ i ∈ Finset.range p, (s^i) x = 1) :
    chain s (p-1) = power A p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : aeval (trans s) (cyclotomic p ℤ) = 0 := by
    rw [cyclotomic_prime]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Additive.ofMul.surjective x
    rw [norm_map,hn]
    rfl
  obtain ⟨t,ht⟩ := product_poly hp
  have he := congrArg (aeval (trans s)) ht
  rw [map_sub,aeval_natCast,map_mul,hz,zero_mul,sub_eq_zero] at he
  ext x
  apply Additive.ofMul.injective
  rw [← chain_map,he,AddMonoid.End.natCast_apply]
  rfl
end BUFM.ArtinIndex
end

end


-- RedIHrDifference
section


/-! Herbrand index of the cyclic difference on the norm-zero term. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.ArtinIndex
open Function
open scoped Classical
variable {p : ℕ} {A : Type*} [CommGroup A]

lemma inverse_mul {i : ℕ} (h : Nat.Coprime i p) (hp : 0 < p) :
    ∃ j, i*j ≡ 1 [MOD p] := by
  haveI : NeZero p := ⟨hp.ne'⟩
  let u := ZMod.unitOfCoprime i h
  refine ⟨(↑u⁻¹ : ZMod p).val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one,← ZMod.coe_unitOfCoprime i h]
  exact u.val_inv

lemma coprime_power {M : Type*} [Monoid M] {x : M}
    {i : ℕ} (hx : x ^ p = 1) (hp : 0 < p) (h : Nat.Coprime i p) :
    ∃ j : ℕ, x^(i*j) = x := by
  obtain ⟨j,hj⟩ := inverse_mul h hp
  exact ⟨j,(pow_eq_pow_mod _ hx).trans ((congrArg (x^·) hj).trans
    ((pow_eq_pow_mod _ hx).symm.trans (pow_one _)))⟩

lemma delta_ker (s : MulAut A) (i : ℕ) (x : A) :
    x ∈ (delta s i).ker ↔ (s^i) x = x := by
  change x / (s^i) x = 1 ↔ _
  rw [div_eq_one,eq_comm]

lemma ker_dvd (s : MulAut A) (i j : ℕ) :
    (delta s i).ker ≤ (delta s (i*j)).ker := by
  intro x hx
  rw [delta_ker] at hx ⊢
  induction j with
  | zero => rw [mul_zero,pow_zero];rfl
  | succ j ih =>
    rw [Nat.mul_succ,pow_add,MulAut.mul_apply,hx]
    exact ih

lemma range_dvd (s : MulAut A) (i j : ℕ) :
    (delta s (i*j)).range ≤ (delta s i).range := by
  rintro _ ⟨x,rfl⟩
  change x / (s ^ (i*j)) x ∈ _
  induction j with
  | zero =>
    rw [mul_zero,pow_zero]
    change x / x ∈ _
    rw [div_self']
    exact Subgroup.one_mem _
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm,pow_add,MulAut.mul_apply]
    let y := (s ^ (i*j)) x
    have hy : y / ((s^i) y) ∈ (delta s i).range := ⟨y,rfl⟩
    exact (div_mul_div_cancel x y ((s^i) y)) ▸ (delta s i).range.mul_mem ih hy

lemma delta_same {s : MulAut A} (hs : s ^ p = 1) (hp : 0 < p)
    {i : ℕ} (hi : Nat.Coprime i p) :
    (delta s i).ker = (delta s 1).ker ∧ (delta s i).range = (delta s 1).range := by
  obtain ⟨j,hj⟩ := coprime_power hs hp hi
  have he : delta s (i*j) = delta s 1 := by unfold delta;rw [hj,pow_one]
  exact ⟨le_antisymm (he ▸ ker_dvd s i j) (one_mul i ▸ ker_dvd s 1 i),
    le_antisymm (one_mul i ▸ range_dvd s 1 i) (he ▸ range_dvd s i j)⟩

lemma chain_range (s : MulAut A) {k : ℕ} (hk : 0 < k) :
    (chain s k).range ≤ (delta s 1).range := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      rintro _ ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    rintro _ ⟨x,rfl⟩
    exact ih (by omega) ⟨delta s (k+1) x,rfl⟩

lemma chain_kernel (s : MulAut A) (k : ℕ) (hk : 0 < k) :
    (delta s 1).ker ≤ (chain s k).ker := by
  cases k with
  | zero => omega
  | succ k =>
    intro x hx
    have h : x ∈ (delta s (k+1)).ker := one_mul (k+1) ▸ ker_dvd s 1 (k+1) hx
    rw [chain,MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp h,map_one]

lemma Good.delta_first {s : MulAut A} {k : ℕ} (hk : 0 < k) (h : Good (chain s k)) :
    Good (delta s 1) := by
  refine ⟨?_,ne_zero_of_dvd_ne_zero h.2 (Subgroup.index_dvd_of_le (chain_range s hk))⟩
  haveI := (Nat.card_ne_zero.mp h.1).2
  exact Nat.card_ne_zero.mpr ⟨inferInstance,Finite.of_injective _
    (Subgroup.inclusion_injective (chain_kernel s k hk))⟩

lemma chain_calculation {s : MulAut A} {k : ℕ} (hp : p.Prime) (hs : s ^ p = 1) (hk : k < p)
    (h : Good (delta s 1)) :
    Good (chain s k) ∧
    (chain s k).range.index * Nat.card (delta s 1).ker ^ k =
      Nat.card (chain s k).ker * (delta s 1).range.index ^ k := by
  induction k with
  | zero =>
    have h₀ : Rate (chain s 0) 1 := Rate.bijective Function.bijective_id
    exact ⟨h₀.1,by simpa using h₀.2⟩
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    obtain ⟨e,f⟩ := delta_same hs hp.pos (i:=k+1)
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk)).symm
    have hi : Good (delta s (k+1)) := by unfold Good; rw [e,f]; exact h
    rw [chain]
    refine ⟨h₁.comp hi,?_⟩
    apply mul_right_cancel₀ h₁.1
    have hc := comp_formula (chain s k) (delta s (k+1))
    rw [e,f] at hc
    rw [pow_succ,pow_succ]
    generalize (chain s k).comp (delta s (k+1)) = g at *
    calc
      _ = (g.range.index * (Nat.card (delta s 1).ker * Nat.card (chain s k).ker)) *
          Nat.card (delta s 1).ker ^ k := by ring
      _ = (Nat.card g.ker * (delta s 1).range.index) *
          ((chain s k).range.index * Nat.card (delta s 1).ker ^ k) := by rw [hc];ring
      _ = _ := by rw [h₂];ring

theorem Rate.difference {s : MulAut A} {m : ℕ} (hp : p.Prime) (hs : s ^ p = 1)
    (hn : ∀ x, ∏ i ∈ Finset.range p, (s^i) x = 1)
    (h : Rate (power A p) (m ^ (p-1))) :
    Rate (delta s 1) m := by
  have hk : 0 < p-1 := by have := hp.one_lt;omega
  rw [← chain_product hp hn] at h
  have h₀ := h.1.delta_first hk
  refine ⟨h₀,?_⟩
  have e := (chain_calculation hp hs (k:=p-1) (by omega) h₀).2
  rw [h.2,mul_assoc,← mul_pow] at e
  exact ((Nat.pow_left_inj hk.ne').mp (mul_left_cancel₀ h.1.1 e)).symm.trans (mul_comm _ _)

end BUFM.ArtinIndex
end

end


-- RedIHrNorm
section


/-! Cyclic norm indices when the group of norm-one elements consists of differences. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.ArtinIndex
open Function
open scoped Classical
variable {p : ℕ} {A B : Type*} [CommGroup A] [CommGroup B]

def autRange (s : MulAut B) : MulAut (delta s 1).range where
  toFun x := ⟨s x.val, by
    obtain ⟨y,hy⟩ := x.prop
    refine ⟨s y, ?_⟩
    rw [← hy]
    simp [delta,map_div]⟩
  invFun x := ⟨s.symm x.val, by
    obtain ⟨y,hy⟩ := x.prop
    refine ⟨s.symm y, ?_⟩
    rw [← hy]
    simp [delta,map_div]⟩
  left_inv _ := Subtype.ext (s.symm_apply_apply _)
  right_inv _ := Subtype.ext (s.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul s _ _)

lemma autRange_pow (s : MulAut B) (n : ℕ) (x : (delta s 1).range) :
    ((autRange s ^ n) x).val = (s ^ n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',MulAut.mul_apply,MulAut.mul_apply]
    exact congrArg s ih

lemma autRange_index (s : MulAut B) :
    (delta (autRange s) 1).range.index = ((delta s 1).range ⊔ (delta s 1).ker).index := by
  let d := delta s 1
  have h : (delta (autRange s) 1).range = d.range.map d.rangeRestrict := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨a.val,a.prop,?_⟩
      apply Subtype.ext
      change delta s 1 a.val = (delta (autRange s) 1 a).val
      exact congrArg (a.val / ·) (autRange_pow s 1 a).symm
    rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a,ha⟩,?_⟩
    apply Subtype.ext
    change (delta (autRange s) 1 ⟨a,ha⟩).val = delta s 1 a
    exact congrArg (a / ·) (autRange_pow s 1 ⟨a,ha⟩)
  rw [h,Subgroup.index_map,MonoidHom.ker_rangeRestrict,MonoidHom.range_eq_top.mpr
    d.rangeRestrict_surjective,Subgroup.index_top,mul_one]

structure Action (A B : Type*) [CommGroup A] [CommGroup B] (p : ℕ) where
  s : MulAut B
  embed : A →* B
  norm : B →* A
  inj : Injective embed
  period : s ^ p = 1
  fixedPart : (delta s 1).ker = embed.range
  kernel : norm.ker = (delta s 1).range
  formula (x) : embed (norm x) = ∏ i ∈ Finset.range p, (s^i) x

namespace Action
variable (D : Action A B p)

lemma norm_embed (x : A) : D.norm (D.embed x) = x ^ p := by
  have hs : D.s (D.embed x) = D.embed x := by
    have h : D.embed x ∈ (delta D.s 1).ker := D.fixedPart.symm ▸ ⟨x,rfl⟩
    rw [delta_ker,pow_one] at h
    exact h
  have hi (i : ℕ) : (D.s^i) (D.embed x) = D.embed x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ,MulAut.mul_apply,hs,ih]
  apply D.inj
  simp only [D.formula,hi,Finset.prod_const,Finset.card_range,map_pow]

lemma autRange_period : autRange D.s ^ p = 1 := by
  ext x
  rw [autRange_pow,D.period]
  rfl

lemma autRange_norm (x : (delta D.s 1).range) :
    ∏ i ∈ Finset.range p, (autRange D.s ^ i) x = 1 := by
  have h : D.norm x.val = 1 := (MonoidHom.mem_ker.mp (D.kernel.symm ▸ x.prop))
  apply Subtype.ext
  change (delta D.s 1).range.subtype _ = 1
  rw [map_prod]
  simp only [Subgroup.subtype_apply,autRange_pow,← D.formula,h,map_one]

lemma autRange_kernel :
    Nat.card (delta (autRange D.s) 1).ker = Nat.card (power A p).ker := by
  let d := delta D.s 1
  have e : (delta (autRange D.s) 1).ker = d.ker.comap d.range.subtype := by
    ext x
    rw [delta_ker,pow_one,Subgroup.mem_comap]
    change _ ↔ x.val ∈ (delta D.s 1).ker
    rw [delta_ker,pow_one]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have e' : (power A p).ker = d.range.comap D.embed := by
    ext x
    change x ^ p = 1 ↔ D.embed x ∈ (delta D.s 1).range
    rw [← D.kernel,MonoidHom.mem_ker,D.norm_embed]
  rw [e,e',card_preimage,card_preimage,Subgroup.ker_subtype,Subgroup.range_subtype,
    (MonoidHom.ker_eq_bot_iff _).mpr D.inj,← D.fixedPart,inf_comm]
  simp [d]

lemma autRange_cokernel :
    (power A p).range.index = (delta (autRange D.s) 1).range.index * D.norm.range.index := by
  have he : power A p = D.norm.comp D.embed := MonoidHom.ext (fun x => (D.norm_embed x).symm)
  rw [he,index_comp,autRange_index,D.kernel,D.fixedPart,sup_comm]

theorem norm_index {m n : ℕ} (hp : p.Prime)
    (hA : Rate (power A p) m) (hB : Rate (power B p) (m * n^(p-1))) :
    n * D.norm.range.index = m := by
  let e := MulEquiv.ofBijective D.embed.rangeRestrict
    ⟨fun a b h => D.inj (congrArg Subtype.val h),D.embed.rangeRestrict_surjective⟩
  have hk := pow_conj (e.trans (MulEquiv.subgroupCongr
    ((MonoidHom.ker_rangeRestrict (delta D.s 1)).trans D.fixedPart).symm)) hA
  have hq := Rate.quotient _ (delta D.s 1).rangeRestrict_surjective hB hk
  have h := Rate.difference hp D.autRange_period D.autRange_norm hq
  have he := D.autRange_cokernel
  rw [h.2,D.autRange_kernel,hA.2,mul_assoc] at he
  exact (mul_left_cancel₀ hA.1.1 he).symm

end Action
end BUFM.ArtinIndex
end

end


-- RedIHrFree
section


/-! Power indices on a finite group and on a finitely generated free abelian group. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.ArtinIndex
open Function
open scoped Classical
variable {A B : Type*} [CommGroup A] [CommGroup B]

lemma finite_rate [Finite A] (f : A →* A) :
    Rate f 1 := by
  have h := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker] at h
  have e : f.range.index = Nat.card f.ker := by
    apply Nat.mul_right_cancel (show 0 < Nat.card f.range from Nat.card_pos)
    rw [Subgroup.index_mul_card,h]
  exact ⟨⟨Nat.card_pos.ne',by rw [e]; exact Nat.card_pos.ne'⟩,by rw [mul_one];exact e⟩

def reduce (ι : Type*) (p : ℕ) : (ι → Multiplicative ℤ) →* (ι → Multiplicative (ZMod p)) where
  toFun x i := Multiplicative.ofAdd (Multiplicative.toAdd (x i) : ℤ)
  map_one' := by funext i; apply Multiplicative.toAdd.injective; exact Int.cast_zero
  map_mul' x y := by funext i; apply Multiplicative.toAdd.injective; exact Int.cast_add _ _

lemma reduce_surjective (ι : Type*) (p : ℕ) :
    Surjective (reduce ι p) := by
  intro y
  refine ⟨fun i => Multiplicative.ofAdd ((Multiplicative.toAdd (y i)).cast : ℤ),?_⟩
  ext i
  apply Multiplicative.toAdd.injective
  exact ZMod.intCast_zmod_cast _

lemma pow_toAdd (x : Multiplicative ℤ) (p : ℕ) :
    Multiplicative.toAdd (x^p) = p * Multiplicative.toAdd x :=
  nsmul_eq_mul _ _

lemma reduce_kernel (ι : Type*) (p : ℕ) :
    (power (ι → Multiplicative ℤ) p).range = (reduce ι p).ker := by
  ext x
  have e : x ∈ (reduce ι p).ker ↔ ∀ i, (p : ℤ) ∣ Multiplicative.toAdd (x i) := by
    rw [MonoidHom.mem_ker,funext_iff]
    exact forall_congr' fun i => ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  rw [e]
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨_,pow_toAdd (y i) p⟩
  intro h
  choose a ha using h
  refine ⟨fun i => Multiplicative.ofAdd (a i),?_⟩
  funext i
  apply Multiplicative.toAdd.injective
  exact (pow_toAdd (Multiplicative.ofAdd (a i)) p).trans (ha i).symm

lemma lattice_rate (ι : Type*) [Finite ι] {p : ℕ} (hp : 0 < p) :
    Rate (power (ι → Multiplicative ℤ) p) (p ^ Nat.card ι) := by
  have h : Injective (power (ι → Multiplicative ℤ) p) := by
    intro x y he
    funext i
    apply Multiplicative.toAdd.injective
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne')
    rw [← pow_toAdd,← pow_toAdd]
    exact congrArg Multiplicative.toAdd (congrFun he i)
  have e : (power (ι → Multiplicative ℤ) p).range.index = p ^ Nat.card ι := by
    rw [reduce_kernel,Subgroup.index_ker,MonoidHom.range_eq_top.mpr (reduce_surjective ι p),
      Subgroup.card_top,Nat.card_fun,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  unfold Rate Good
  rw [e,(MonoidHom.ker_eq_bot_iff _).mpr h]
  simp [hp.ne']

lemma product_rate {p n m : ℕ} (hA : Rate (power A p) n) (hB : Rate (power B p) m) :
    Rate (power (A × B) p) (n*m) := by
  let q := MonoidHom.snd A B
  refine Rate.middle q (fun b => ⟨(1,b),rfl⟩) ?_ hB
  let e : A →* q.ker := (MonoidHom.inl A B).codRestrict q.ker (fun _ => rfl)
  apply pow_conj (MulEquiv.ofBijective e ?_) hA
  constructor
  · intro a b h
    exact congrArg (fun x : q.ker => x.val.1) h
  · rintro ⟨⟨x,y⟩,hy⟩
    exact ⟨x,Subtype.ext (Prod.ext rfl (show y = 1 from hy).symm)⟩

end BUFM.ArtinIndex
end

end


-- RedIHrNinety
section



/-! A cyclic Hilbert 90 calculation with a specified generator, over any field. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.ArtinIndex
open Function
open scoped Classical
variable {G : Type*} [Group G] {n : ℕ} {s : G}

lemma powers_injective (hs : orderOf s = n) : Injective (fun i : Fin n => s ^ i.val) := by
  intro i j h
  exact Fin.ext (pow_injOn_Iio_orderOf (x:=s)
    (show i.val < orderOf s by rw [hs];exact i.isLt)
    (show j.val < orderOf s by rw [hs];exact j.isLt) h)

def enumerate [Fintype G] (hs : orderOf s = n) (hn : n = Fintype.card G) : Fin n ≃ G :=
  Equiv.ofBijective (fun i : Fin n => s ^ i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨powers_injective hs,(Fintype.card_fin _).trans hn⟩)

lemma cyclic_prod [Fintype G] (hs : orderOf s = n) (hn : n = Fintype.card G)
    {A : Type*} [CommMonoid A] (f : G → A) :
    ∏ g, f g = ∏ i ∈ Finset.range n, f (s^i) := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => f (s^i))]
  exact (Fintype.prod_equiv (enumerate hs hn) _ _ (fun _ => rfl)).symm

lemma cyclic_sum_loop {A : Type*} [AddCommGroup A] (a : ℕ → A) (h : a n = a 0) :
    ∑ i ∈ Finset.range n, a (i+1) = ∑ i ∈ Finset.range n, a i := by
  have e := Finset.sum_range_succ' a n
  rw [Finset.sum_range_succ,h] at e
  exact (add_right_cancel e).symm

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : L ≃ₐ[K] L}

lemma independent_average (hs : orderOf σ = n) (hn : 0 < n) (a : ℕ → L) (ha : a 0 ≠ 0) :
    ∃ y : L, ∑ i ∈ Finset.range n, a i * (σ^i) y ≠ 0 := by
  have hi : LinearIndependent L (fun i : Fin n => (⇑(σ ^ i.val) : L → L)) := by
    refine (linearIndependent_monoidHom L L).comp (ι':=Fin n)
      (fun i => (σ^i.val).toMonoidHom) ?_
    intro i j h
    exact powers_injective hs (AlgEquiv.ext (fun x => DFunLike.congr_fun h x))
  by_contra! h
  apply ha
  refine Fintype.linearIndependent_iff.mp hi (fun i => a i.val) ?_ ⟨0,hn⟩
  funext x
  rw [Finset.sum_apply]
  change ∑ i : Fin n, a i.val * (σ ^ i.val) x = 0
  rw [Fin.sum_univ_eq_sum_range (fun i => a i * (σ^i) x),h]

theorem cyclic_ninety (hs : orderOf σ = n) (hn : 0 < n) {x : Lˣ}
    (hx : ∏ i ∈ Finset.range n, (σ^i) x.val = 1) :
    ∃ b : Lˣ, b.val / σ b.val = x.val := by
  let a (j : ℕ) := ∏ i ∈ Finset.range j, (σ^i) x.val
  have h₀ : a 0 = 1 := by simp [a]
  obtain ⟨y,hy⟩ := independent_average hs hn a (h₀.symm ▸ one_ne_zero)
  let b := ∑ i ∈ Finset.range n, a i * (σ^i) y
  have hu : σ ^ n = 1 := by rw [← hs,pow_orderOf_eq_one]
  have hstep (i : ℕ) : x.val * σ (a i * (σ^i) y) = a (i+1) * (σ^(i+1)) y := by
    have he : a (i+1) = x.val * σ (a i) := by
      unfold a
      rw [Finset.prod_range_succ',map_prod,mul_comm]
      simp only [pow_succ',AlgEquiv.mul_apply,pow_zero,AlgEquiv.one_apply]
    rw [he,map_mul,pow_succ',AlgEquiv.mul_apply,mul_assoc]
  have he : x.val * σ b = b := by
    unfold b
    rw [map_sum,Finset.mul_sum]
    simp only [hstep]
    refine cyclic_sum_loop (fun i => a i * (σ^i) y) ?_
    dsimp only
    rw [show a n = 1 from hx,h₀,pow_zero,hu]
  exact ⟨Units.mk0 b hy,(div_eq_iff ((map_ne_zero σ).mpr hy)).mpr he.symm⟩

end BUFM.ArtinIndex
end

end
