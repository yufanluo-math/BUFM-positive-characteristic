import PencilJacobiPower
import CoreBatch10273


-- PencilJacobiTame
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset
namespace Jacobi
variable {p : ℕ} [Fact p.Prime]

open PadicInt BUFM.Dwork.Fermat BUFM.PositiveBG
variable {F E L : Type v} [Field F] [Fintype F] [Field E] [Field L]
    {m : ℕ} [NeZero m] {f : ℤ_[p] →+* L} {e : F ≃+* ZMod p}
    {j : F →+* E} {β : rootsOfUnity m E →* L}
    {d : m ∣ Fintype.card F - 1}
theorem lift_units (e : F ≃+* ZMod p) :
    ∃ t : Fˣ →* ℤ_[p]ˣ, Injective t ∧ ∀ x, toZMod (t x).val = e x.val := by
  obtain ⟨ϕ,_,hϕ⟩ := lift_tame (PadicInt.residueField (p:=p)).symm.toRingHom (MonoidHom.id (ZMod p)ˣ)
  let t := ϕ.comp (Units.map e.toRingHom.toMonoidHom)
  have he (x : Fˣ) : toZMod (t x).val = e x.val := by
    let y := Units.map e.toRingHom.toMonoidHom x
    change PadicInt.residueField (IsLocalRing.residue ℤ_[p] (ϕ y).val) = y.val
    rw [← hϕ]
    exact PadicInt.residueField.apply_symm_apply _
  refine ⟨t,?_,he⟩
  intro x y hxy
  apply Units.ext
  apply e.injective
  rw [← he,← he,hxy]

theorem generator (F : Type v) [Field F] [Fintype F] :
    ∃ x : Fˣ, IsPrimitiveRoot x (Fintype.card F - 1) ∧ ∀ y : Fˣ, ∃ k : ℕ, x^k = y := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := Fˣ)
  have h := IsPrimitiveRoot.orderOf x
  rw [orderOf_eq_card_of_forall_mem_zpowers hx,Nat.card_eq_fintype_card,Fintype.card_units] at h
  refine ⟨x,h,?_⟩
  intro y
  haveI : NeZero (Fintype.card F - 1) := ⟨(Nat.sub_pos_of_lt Fintype.one_lt_card).ne'⟩
  obtain ⟨k,_,hk⟩ := (IsPrimitiveRoot.coe_units_iff.mpr h).eq_pow_of_pow_eq_one
    (FiniteField.pow_card_sub_one_eq_one y.val y.ne_zero)
  exact ⟨k, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)⟩

theorem prime_part {x : Fˣ} (hx : IsPrimitiveRoot x (Fintype.card F - 1))
    (d : m ∣ Fintype.card F - 1) :
    IsPrimitiveRoot ((x ^ ((Fintype.card F - 1) / m))⁻¹) m := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hb : (Fintype.card F - 1) / m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by omega) d) (NeZero.pos m)).ne'
  have h := hx.pow_of_dvd hb (Nat.div_dvd_of_dvd d)
  rw [Nat.div_div_self d (by omega)] at h
  exact h.inv

theorem tag_primitive {x : Fˣ} (hx : IsPrimitiveRoot x (Fintype.card F - 1))
    (j : F →+* E) (d : m ∣ Fintype.card F - 1) :
    IsPrimitiveRoot (tag j d x) m := by
  apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
  apply IsPrimitiveRoot.coe_units_iff.mp
  have h := (IsPrimitiveRoot.coe_units_iff.mpr (prime_part hx d)).map_of_injective j.injective
  rw [tag_val]
  simpa only [Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,map_inv₀,map_pow] using h

theorem change_generator (hf : Injective f) (hβ : Injective β) {t : Fˣ →* ℤ_[p]ˣ}
    (ht : Injective t) {x : Fˣ} (hx : IsPrimitiveRoot x (Fintype.card F - 1)) :
    ∃ u : (ZMod m)ˣ, β (tag j d x) ^ u.val.val =
      f (t ((x ^ ((Fintype.card F - 1) / m))⁻¹)).val := by
  have h := (tag_primitive hx j d).map_of_injective hβ
  have h' := (IsPrimitiveRoot.coe_units_iff.mpr ((prime_part hx d).map_of_injective ht)).map_of_injective hf
  obtain ⟨k,hk,he⟩ := h.eq_pow_of_pow_eq_one h'.pow_eq_one
  have hc := (h.pow_iff_coprime (NeZero.pos m) k).mp (he.symm ▸ h')
  refine ⟨ZMod.unitOfCoprime k hc,?_⟩
  change β _ ^ (k : ZMod m).val = _
  rw [ZMod.val_natCast_of_lt hk,he]

end Jacobi
end BUFM.PoleProof
end


end


-- PencilJacobiRotation
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset
namespace Jacobi
variable {p : ℕ} [Fact p.Prime]

open PadicInt BUFM.Dwork.Fermat BUFM.PositiveBG
variable {F E L : Type v} [Field F] [Fintype F] [Field E] [Field L]
    {m : ℕ} [NeZero m] {f : ℤ_[p] →+* L} {e : F ≃+* ZMod p}
    {j : F →+* E} {β : rootsOfUnity m E →* L}
    {d : m ∣ Fintype.card F - 1}
theorem all_tags (j : F →+* E) (d : m ∣ Fintype.card F - 1)
    (hf : Injective f) (hβ : Injective β) {t : Fˣ →* ℤ_[p]ˣ} (ht : Injective t) :
    ∃ u : (ZMod m)ˣ, ∀ y : Fˣ, β (tag j d y) ^ u.val.val =
      f (t ((y ^ ((Fintype.card F - 1) / m))⁻¹)).val := by
  obtain ⟨x,hx,hg⟩ := generator F
  obtain ⟨u,hu⟩ := change_generator (j:=j) (d:=d) hf hβ ht hx
  refine ⟨u,?_⟩
  intro y
  obtain ⟨b,rfl⟩ := hg y
  change β (tagHom j d (x^b)) ^ u.val.val = _
  rw [map_pow,map_pow,← pow_mul,mul_comm,pow_mul]
  rw [show tagHom j d x = tag j d x from rfl,hu]
  rw [← pow_mul,mul_comm b,pow_mul]
  simp only [← inv_pow,map_pow,Units.val_pow_eq_pow_val]

theorem tag_character (u : ZMod m) (k : ℕ) (y : Fˣ) :
    orbit j d β (u * (k : ZMod m)) y = (β (tag j d y) ^ u.val)^k := by
  rw [← orbit_agree _ _ _ _ _ y.ne_zero]
  have ht : β (tag j d y) ^ m = 1 := by
    rw [← map_pow]
    have he : (tag j d y)^m = 1 := Subtype.ext ((mem_rootsOfUnity _ _).mp (tag j d y).property)
    rw [he,map_one]
  change β ((tag j d y) ^ (u * (k : ZMod m)).val) = _
  rw [map_pow, ← pow_mul]
  have he : (u * (k : ZMod m)).val = (u.val*k)%m := by
    rw [← ZMod.val_natCast, Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [he, ← pow_eq_pow_mod _ ht]

theorem rotate (e : F ≃+* ZMod p) (j : F →+* E) (d : m ∣ Fintype.card F - 1)
    (hf : Injective f) (hβ : Injective β) :
    ∃ u : (ZMod m)ˣ, rotation f e (orbit j d β) u := by
  obtain ⟨t,ht,he⟩ := lift_units e
  obtain ⟨u,hu⟩ := all_tags j d hf hβ ht
  have hp : Fintype.card F = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  have hd : m ∣ p-1 := hp ▸ d
  have hq : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hr : 0 < (p-1)/m := Nat.div_pos (Nat.le_of_dvd hq hd) (NeZero.pos _)
  refine ⟨u,?_⟩
  intro k hk hl x
  have h₀ : k*((p-1)/m) < p-1 :=
    (Nat.mul_lt_mul_of_pos_right hl hr).trans_eq (Nat.mul_div_cancel' hd)
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,MulChar.map_zero,map_zero],by rw [hx,map_zero,map_zero,zero_pow (by omega)]⟩
  let y := Units.mk0 x hx
  let z := (y ^ ((Fintype.card F - 1) / m))⁻¹
  refine ⟨(t z).val^k,?_,?_⟩
  · change _ = orbit _ _ _ _ y.val
    rw [tag_character,hu,map_pow]
  rw [map_pow,he]
  dsimp only [z]
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,map_inv₀,map_pow,← inv_pow,← pow_mul,
    hp, mul_comm _ k,inv_pow]
  have hx' : e x ≠ 0 := (map_ne_zero e).mpr hx
  change ((e x) ^ (k*((p-1)/m)))⁻¹ = _
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,Nat.sub_add_cancel h₀.le]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (e x) hx'

end Jacobi
end BUFM.PoleProof
end


end
