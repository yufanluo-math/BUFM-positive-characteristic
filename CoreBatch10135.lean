import CoreBatch10123
import Mathlib.RingTheory.DedekindDomain.Factorization
import CoreBatch00741
import CoreBatch00236
import Mathlib.RingTheory.Frobenius


-- PencilJRegular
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

variable {R : Type v} [CommRing R] [IsDomain R]
    {k : Type*} [Field k] {l : Type*} [Field l] {t : ℕ} [Fact t.Prime]
    {ζ : R} {x u : R}

theorem torsion_prime (hu : IsOfFinOrder u) (h : u ≠ 1) :
    ∃ d n : ℕ, Nat.Prime d ∧ IsPrimitiveRoot (u^n) d := by
  obtain ⟨d,hd,hd'⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
  obtain ⟨n,hn⟩ := hd'
  rw [mul_comm] at hn
  exact ⟨d,n,hd,IsPrimitiveRoot.pow hu.orderOf_pos (.orderOf u) hn⟩

theorem reduced_prime [CharP k p] (r : R →+* k) {d : ℕ} (hd : Nat.Prime d)
    (hd' : IsPrimitiveRoot x d) (hx : r x = 1) : p = d := by
  by_contra hh
  have hn : (d:k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k p]
    exact mt (Nat.prime_dvd_prime_iff_eq Fact.out hd).mp hh
  exact hd'.ne_one hd.one_lt (one_of_red r hn hd'.pow_eq_one hx)

theorem reduced_twice [CharP k p] [CharP l t] (r : R →+* k) (s : R →+* l) (h : p ≠ t)
    (hu : IsOfFinOrder u) (hr : r u = 1) (hs : s u = 1) : u = 1 := by
  by_contra he
  obtain ⟨d,n,hd,hx⟩ := torsion_prime hu he
  exact h ((reduced_prime (p:=p) r hd hx (by rw [map_pow,hr,one_pow])).trans
    (reduced_prime (p:=t) s hd hx (by rw [map_pow,hs,one_pow])).symm)

theorem pow_dvd (x : R) (n : ℕ) : x-1 ∣ x^n-1 := by simpa using sub_dvd_pow_sub_pow x 1 n

theorem root_dvd {m : ℕ} [NeZero m] (hz : IsPrimitiveRoot ζ m) (hx : x^m = 1) :
    ζ-1 ∣ x-1 := by
  obtain ⟨n,-,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  exact pow_dvd ζ n

theorem unipotent_root [CharP k p] (r : R →+* k) (hz : ζ^p = 1) : r ζ = 1 := by
  apply sub_eq_zero.mp
  apply pow_eq_zero (n:=p)
  rw [sub_pow_char, ← map_pow,hz,map_one,one_pow,sub_self]

theorem reduced_square [CharP k p] (r : R →+* k) (hu : IsOfFinOrder u)
    (hx : r x ≠ 0) (hz : IsPrimitiveRoot ζ p)
    (he : (ζ-1)^2 ∣ (u-1)*x) : u = 1 := by
  have hp : Nat.Prime p := Fact.out
  have hr : r (ζ-1) = 0 := by rw [map_sub,unipotent_root r hz.pow_eq_one,map_one,sub_self]
  have ht (a : R) (h : ζ-1 ∣ a) : r a = 0 := by
    obtain ⟨b,rfl⟩ := h
    rw [map_mul,hr,zero_mul]
  have hr' := ht _ (dvd_trans (dvd_pow_self (ζ-1) (by decide : 2 ≠ 0)) he)
  rw [map_mul,map_sub,map_one] at hr'
  have hu' : r u = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hr').resolve_right hx)
  by_contra hn
  obtain ⟨d,n,hd,h⟩ := torsion_prime hu hn
  have ed := reduced_prime (p:=p) r hd h (by rw [map_pow,hu',one_pow])
  subst d
  have h₁ : (ζ-1)^2 ∣ (u^n-1)*x := he.trans (mul_dvd_mul_right (pow_dvd u n) _)
  have h₂ := h₁.trans (mul_dvd_mul_right (root_dvd h hz.pow_eq_one) x)
  rw [pow_two,mul_dvd_mul_iff_left (sub_ne_zero.mpr (hz.ne_one hp.one_lt))] at h₂
  exact hx (ht _ h₂)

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

open BUFM.Dwork.Fermat
variable {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
  {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
  {s : J → ZMod m} {χ : AddChar (ZMod m) (MulChar F E)} {ψ : AddChar F E}

variable {R : Type v} [CommRing R] [IsDomain R] {ζ : R}
    {f : R →+* E} {X : J → F → R}

theorem square (hf : Injective f) (hz : IsPrimitiveRoot ζ m)
    (hψ : ψ.IsPrimitive) (hs : ∑ i, s i = 0)
    (hx : ∀ i x, f (X i x) = χ (s i) x) :
    (ζ-1)^2 ∣ num X-1 := by
  let I := Ideal.span ({(ζ-1)^2}:Set R)
  let r := Ideal.Quotient.mk I
  have h₀ (i : J) : X i 0 = 0 := hf (by rw [hx,MulChar.map_zero,map_zero])
  have h₁ (u : F) (hu : u ≠ 0) : ∏ i, X i u = 1 := by
    let a := Units.mk0 u hu
    apply hf
    rw [map_prod,map_one]
    simp only [hx]
    change ∏ i, χ (s i) a = 1
    rw [← eval_product (fun i => χ (s i)),← sum_to_prod,hs,χ.map_zero_eq_one,MulChar.one_apply_coe]
  have hd (i : J) (u : F) (hu : u ≠ 0) : ζ-1 ∣ X i u - 1 := by
    apply root_dvd hz
    apply hf
    rw [map_pow,map_one,hx]
    exact signed_root χ (s i) (Units.mk0 u hu)
  have he : r (num X) = 1 := by
    apply num_reduction f hf hψ r h₀ h₁
    intro i j u v hu hv
    rw [← map_one r,←map_sub,←map_sub,←map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ideal.mem_span_singleton,pow_two]
    exact mul_dvd_mul (hd i u hu) (hd j v hv)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_one]
  exact he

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

variable {R : Type v} [CommRing R] [IsDomain R]
    {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {m : ℕ} [NeZero m] {r : R →+* F} {f : R →+* E} {J : Type w} [Fintype J]

theorem pow_congr {B : Type*} [Monoid B] {x : B} (hx : x^m = 1) {a b : ℕ}
    (h : (a:ZMod m) = (b:ZMod m)) : x^a = x^b := by
  have h₁ (c : ℕ) : x^(c%m) = x^c := by
    calc _ = x^(c%m+m*(c/m)) := by rw [pow_add,pow_mul,hx,one_pow,mul_one]
         _ = _ := by rw [Nat.mod_add_div]
  rw [← h₁ a,← h₁ b]
  exact congrArg (x^·) ((ZMod.natCast_eq_natCast_iff ..).mp h)

structure Regular (m : ℕ) (r : R →+* F) : Prop where
  nonzero : (m:F) ≠ 0
  root : ∃ ζ : R, IsPrimitiveRoot ζ m

namespace Regular

variable (h : Regular m r)

include h in
theorem divides : m ∣ Fintype.card F - 1 := by
  obtain ⟨ζ,hζ⟩ := h.root
  have hx := prime_root r h.nonzero hζ
  exact hx.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (hx.ne_zero (NeZero.ne m)))

include h in
theorem exists_lift (x : Fˣ) :
    ∃ y : R, y^m = 1 ∧ r y = x.val^((Fintype.card F-1)/m) := by
  obtain ⟨ζ,hζ⟩ := h.root
  have he : (x.val^((Fintype.card F-1)/m))^m = 1 := by
    rw [←pow_mul,Nat.div_mul_cancel h.divides,FiniteField.pow_card_sub_one_eq_one _ x.ne_zero]
  obtain ⟨j,-,hj⟩ := (prime_root r h.nonzero hζ).eq_pow_of_pow_eq_one he
  exact ⟨ζ^j,by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow],by rw [map_pow,hj]⟩

def lift (x : Fˣ) := (h.exists_lift x).choose

theorem root_lift (x : Fˣ) : h.lift x ^ m = 1 := (h.exists_lift x).choose_spec.1

theorem image (x : Fˣ) : r (h.lift x) = x.val^((Fintype.card F-1)/m) := (h.exists_lift x).choose_spec.2

theorem unique {x : Fˣ} {a : R} (ha : a^m = 1)
    (he : r a = x.val^((Fintype.card F-1)/m)) : a = h.lift x :=
  roots_inj r h.nonzero ha (h.root_lift x) (he.trans (h.image x).symm)

def residue : Fˣ →* R where
  toFun := h.lift
  map_one' := (h.unique (one_pow _) (by rw [map_one,Units.val_one,one_pow])).symm
  map_mul' x y := (h.unique (by rw [mul_pow,h.root_lift,h.root_lift,one_mul])
    (by rw [map_mul,h.image,h.image,Units.val_mul,mul_pow])).symm

variable (f : R →+* E)

def unit (a : ZMod m) : Fˣ →* E :=
  (f.toMonoidHom.comp h.residue)^a.val

def char : AddChar (ZMod m) (MulChar F E) where
  toFun a := MulChar.ofUnitHom (h.unit f a).toHomUnits
  map_zero_eq_one' := by
    apply MulChar.ext
    intro x
    rw [MulChar.ofUnitHom_coe,MulChar.one_apply_coe]
    change ((f.toMonoidHom.comp h.residue)^(0:ZMod m).val) x = 1
    rw [ZMod.val_zero,pow_zero,MonoidHom.one_apply]
  map_add_eq_mul' a b := by
    apply MulChar.ext
    intro x
    rw [MulChar.mul_apply,MulChar.ofUnitHom_coe,MulChar.ofUnitHom_coe,MulChar.ofUnitHom_coe]
    change (h.unit f (a+b)) x = (h.unit f a) x * (h.unit f b) x
    simp only [unit,MonoidHom.pow_apply,MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe]
    change f (h.lift x)^(a+b).val = f (h.lift x)^a.val * f (h.lift x)^b.val
    rw [←pow_add]
    apply pow_congr (m:=m) (by rw [←map_pow,h.root_lift,map_one])
    simp

theorem eval (a : ZMod m) (x : Fˣ) : h.char f a x.val = f (h.lift x)^a.val := by
  change MulChar.ofUnitHom (h.unit f a).toHomUnits x.val = _
  rw [MulChar.ofUnitHom_coe]
  change (h.unit f a) x = _
  rw [unit,MonoidHom.pow_apply]
  rfl

end Regular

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

variable {R : Type v} [CommRing R] [IsDomain R]
    {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {m : ℕ} [NeZero m] {r : R →+* F} {f : R →+* E} {J : Type w} [Fintype J]

namespace Regular

variable (h : Regular m r) {s : J → ZMod m} {ψ : AddChar F E}

theorem injective (hf : Injective f) : Injective (h.char f) := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Fˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card] at hx
  have hu := IsPrimitiveRoot.orderOf x
  rw [hx] at hu
  have ht : IsPrimitiveRoot x.val (Fintype.card F-1) :=
    hu.map_of_injective (f:=Units.coeHom F) (fun _ _ e => Units.ext e)
  have ho := IsPrimitiveRoot.pow (Nat.sub_pos_of_lt (Fintype.one_lt_card)) ht
    (Nat.div_mul_cancel h.divides).symm
  intro a b hab
  have he := congrArg (fun z : MulChar F E => z x.val) hab
  simp only [h.eval,←map_pow] at he
  have hr := congrArg r (hf he)
  rw [map_pow,map_pow,h.image] at hr
  exact ZMod.val_injective _ (ho.pow_inj a.val_lt b.val_lt hr)

def table (s : J → ZMod m) (i : J) (x : F) : R :=
  if hx : x = 0 then 0 else h.lift (Units.mk0 x hx) ^ (s i).val

def N (s : J → ZMod m) : R := num (h.table s)

theorem table_coe (s : J → ZMod m) (i : J) (x : Fˣ) :
    h.table s i x.val = (h.lift x)^(s i).val := by
  rw [table,dif_neg x.ne_zero]
  rfl

theorem eval_table (f : R →+* E) (s : J → ZMod m) (i : J) (x : F) :
    f (h.table s i x) = h.char f (s i) x := by
  by_cases hx : x = 0
  · rw [hx,table,dif_pos rfl,map_zero,MulChar.map_zero]
  let a := Units.mk0 x hx
  change f (h.table s i a.val) = h.char f (s i) a.val
  rw [table_coe,map_pow,h.eval]

theorem eval_N (f : R →+* E) (s : J → ZMod m) :
    f (h.N s) = num (fun i => h.char f (s i)) := map_num f (h.eval_table f s)

theorem square_N (hf : Injective f) (hψ : ψ.IsPrimitive) (hs : ∑ i, s i = 0)
    {ζ : R} (hz : IsPrimitiveRoot ζ m) :
    (ζ-1)^2 ∣ h.N s-1 := square hf hz hψ hs (h.eval_table f s)

end Regular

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

variable {R : Type v} [CommRing R] [IsDomain R]
    {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {m : ℕ} [NeZero m] {r : R →+* F} {f : R →+* E} {J : Type w} [Fintype J]

variable {t : ℕ} [NeZero t] {q : ℕ} [Fact q.Prime]

def changeLabel (e : m = q*t) (c : q.Coprime t) (a : ZMod m) : ZMod t :=
  ((ZMod.unitOfCoprime _ c)⁻¹).val * (ZMod.castHom (by rw [e]; exact dvd_mul_left t q : t ∣ m) (ZMod t)) a

theorem multiply_change (e : m = q*t) (c : q.Coprime t) (a : ZMod m) :
    (q:ZMod t) * (changeLabel e c a) = a.val := by
  simp only [changeLabel,← (ZMod.coe_unitOfCoprime q c),←mul_assoc,Units.mul_inv,one_mul]
  exact ZMod.cast_eq_val a

theorem sum_change (e : m = q*t) (c : q.Coprime t) {s : J → ZMod m} (hs : ∑ i, s i = 0) :
    ∑ i, changeLabel e c (s i) = 0 := by
  simp only [changeLabel,←mul_sum,←map_sum,hs,map_zero,mul_zero]

namespace Regular

variable (h : Regular m r)

include h in
theorem down (e : m = q*t) : Regular t r where
  nonzero := by
    intro ht
    apply h.nonzero
    rw [e,Nat.cast_mul,ht,mul_zero]
  root := by
    obtain ⟨ζ,hz⟩ := h.root
    exact ⟨ζ^q,IsPrimitiveRoot.pow (NeZero.pos m) hz e⟩

theorem lift_down (e : m = q*t) (x : Fˣ) : h.lift x ^ q = (h.down e).lift x := by
  apply (h.down e).unique
  · rw [←pow_mul,←e,h.root_lift]
  · rw [map_pow,h.image,←pow_mul]
    congr 1
    apply Nat.eq_div_of_mul_eq_right (NeZero.ne t)
    rw [mul_left_comm,Nat.mul_comm t q,←e,Nat.div_mul_cancel h.divides]

theorem down_congr {A : Type*} [Field A] [CharP A q] (φ : R →+* A)
    (e : m = q*t) (c : q.Coprime t) (s : J → ZMod m) :
    φ (h.N s) = φ ((h.down e).N (fun i => changeLabel e c (s i))) := by
  unfold N
  rw [map_num φ (Y:=fun i x => φ (h.table s i x)) (fun _ _ => rfl)]
  symm
  apply map_num
  intro i x
  by_cases hx : x = 0
  · simp [hx,table]
  let u := Units.mk0 x hx
  change φ ((h.down e).table _ i u.val) = φ (h.table _ i u.val)
  rw [table_coe,table_coe,←h.lift_down e,←pow_mul,map_pow,map_pow]
  have hq : φ (h.lift u)^t = 1 := by
    rw [← map_pow]
    apply unipotent_root (p:=q)
    rw [←pow_mul,Nat.mul_comm,←e,h.root_lift]
  apply pow_congr hq
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,multiply_change]

end Regular

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Regular.down_congr
#print axioms BUFM.PoleProof.Jacobi.General.Regular.square_N
#print axioms BUFM.PoleProof.Jacobi.General.Regular.injective
#print axioms BUFM.PoleProof.Jacobi.General.reduced_twice
#print axioms BUFM.PoleProof.Jacobi.General.reduced_square

end


-- PencilJWeights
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

variable {R : Type v} [CommRing R] [IsDomain R]
    {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {m : ℕ} [NeZero m] {r : R →+* F} {f : R →+* E} {J : Type w} [Fintype J]

variable {S : Type*} [CommRing S] [IsDomain S] {τ σ : R →+* S} {ζ : R}
    {a b : ZMod m}

def Twist (τ σ : R →+* S) (a : ZMod m) : Prop :=
  ∀ x, x^m = 1 → τ x = σ x ^ a.val

theorem Twist.of_generator (hz : IsPrimitiveRoot ζ m) (ha : τ ζ = σ ζ ^ a.val) : Twist τ σ a := by
  intro x hx
  obtain ⟨i,-,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow,map_pow,ha,←pow_mul,Nat.mul_comm,pow_mul]

theorem Twist.exists_unit (hz : IsPrimitiveRoot ζ m) (ht : Injective τ) (hs : Injective σ) :
    ∃ a : (ZMod m)ˣ, Twist τ σ a.val := by
  have ht' := hz.map_of_injective ht
  have hs' := hz.map_of_injective hs
  obtain ⟨i,hi,he⟩ := hs'.eq_pow_of_pow_eq_one ht'.pow_eq_one
  have hc := (hs'.pow_iff_coprime (NeZero.pos m) i).mp (he.symm ▸ ht')
  refine ⟨ZMod.unitOfCoprime i hc,Twist.of_generator hz ?_⟩
  rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hi,he]

theorem Twist.unique (hz : IsPrimitiveRoot ζ m) (hs : Injective σ)
    (ha : Twist τ σ a) (hb : Twist τ σ b) : a = b := by
  apply ZMod.val_injective
  exact (hz.map_of_injective hs).pow_inj a.val_lt b.val_lt
    ((ha _ hz.pow_eq_one).symm.trans (hb _ hz.pow_eq_one))

theorem Twist.down {t : ℕ} [NeZero t] (ha : Twist τ σ a) (hd : t ∣ m) :
    Twist τ σ (ZMod.castHom hd (ZMod t) a) := by
  intro x hx
  rw [ha _ (by obtain ⟨k,hk⟩ := hd; rw [hk,pow_mul,hx,one_pow])]
  apply pow_congr (m:=t) (by rw [←map_pow,hx,map_one])
  rw [ZMod.natCast_zmod_val]
  exact (ZMod.cast_eq_val a).symm

theorem Twist.post {T : Type*} [CommRing T] [IsDomain T]
    (ha : Twist τ σ a) (g : S →+* T) : Twist (g.comp τ) (g.comp σ) a :=
  fun x hx => by rw [RingHom.comp_apply,RingHom.comp_apply,ha _ hx,map_pow]

theorem Twist.trans {υ : R →+* S} (ha : Twist τ σ a) (hb : Twist σ υ b) : Twist τ υ (a*b) := by
  intro x hx
  rw [ha _ hx,hb _ hx,←pow_mul]
  apply pow_congr (m:=m) (by rw [←map_pow,hx,map_one])
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm]

theorem Twist.self (τ : R →+* S) : Twist τ τ (1 : ZMod m) := by
  intro x hx
  simpa using pow_congr (x:=τ x) (m:=m) (by rw [←map_pow,hx,map_one])
    (a:=1) (b:=(1:ZMod m).val) (by simp)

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

variable {R : Type v} [CommRing R] [IsDomain R]
    {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {m : ℕ} [NeZero m] {r : R →+* F} {f : R →+* E} {J : Type w} [Fintype J]

variable {S : Type*} [CommRing S] [IsDomain S] {τ σ : R →+* S} {ζ : R}
    {a b : ZMod m}

variable {s : J → ZMod m}

def degree (s : J → ZMod m) (a : ZMod m) : ℕ :=
  (∑ i, ((-a)*s i).val) / m

theorem degree_exact (hs : ∑ i,s i = 0) (a : ZMod m) :
    m * degree s a = ∑ i, ((-a)*s i).val := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val,←mul_sum,hs,mul_zero]

theorem degree_int (hs : ∑ i,s i = 0) (a : ZMod m) :
    (m:ℤ) * degree s a = total s (-a) + m := by
  rw [←Nat.cast_mul,degree_exact hs,total,sub_add_cancel,Nat.cast_sum]

theorem complement (hs : ∑ i,s i = 0) (hu : IsUnit a) :
    degree s a + degree s (-a) = count s := by
  apply mul_left_cancel₀ (NeZero.ne m)
  rw [mul_add,degree_exact hs,degree_exact hs,neg_neg,←sum_add_distrib]
  have he (i : J) : (-a*s i).val + (a*s i).val = if s i ≠ 0 then m else 0 := by
    by_cases h : s i ≠ 0
    · haveI : NeZero (a*s i) := ⟨fun h' => h (hu.mul_right_inj.mp (by rw [mul_zero,h']))⟩
      rw [neg_mul,ZMod.val_neg_of_ne_zero,Nat.sub_add_cancel (a*s i).val_lt.le,if_pos h]
    · simp [not_ne_iff.mp h]
  simp only [he,←sum_filter,sum_const,smul_eq_mul,count]
  rw [mul_comm]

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

variable {R : Type v} [CommRing R] [IsDomain R]
    {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {m : ℕ} [NeZero m] {r : R →+* F} {f : R →+* E} {J : Type w} [Fintype J]

variable {S : Type*} [CommRing S] [IsDomain S] {τ σ : R →+* S} {ζ : R}
    {a b : ZMod m}

variable {k : Type*} [Field k] {ρ : S →+* k} {ι : F →+* k} 
  {s : J → ZMod m} {g : S →+* E} {ψ : AddChar F E}
  {V : E → ℤ} [CharZero E]
namespace Regular
variable (h : Regular m r)

theorem residue_at (ha : Twist τ σ a) (hr : ∀ x, ρ (σ x) = ι (r x)) (b : ZMod m) :
    reduces g ρ ι (h.char (g.comp τ) b) (-a*b) := by
  intro x
  refine ⟨τ (h.lift x)^b.val,by rw [map_pow,h.eval,RingHom.comp_apply],?_⟩
  rw [ha _ (h.root_lift x),map_pow,map_pow,hr,h.image,←map_pow,←map_pow]
  apply congrArg ι
  unfold exponent
  rw [inv_pow,pow_mul,←pow_mul (x.val^_ : F)]
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_add]
  have hx : (x.val^((Fintype.card F-1)/m))^m = 1 := by
    rw [←pow_mul,Nat.div_mul_cancel h.divides,FiniteField.pow_card_sub_one_eq_one _ x.ne_zero]
  simpa using pow_congr hx (a:=a.val*b.val + (-a*b).val) (b:=0) (by simp)

theorem number (f : R →+* E) (s : J → ZMod m) :
    f (h.N s) = jac (h.char f) s * (Fintype.card F:E) := by
  rw [h.eval_N,jac,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem nonzero_N (f : R →+* E) (hψ : ψ.IsPrimitive) (hs : ∑ i, s i = 0) : h.N s ≠ 0 := by
  have he : f (h.N s) ≠ 0 := by
    rw [h.number]
    exact mul_ne_zero (jac_nz _ hs hψ) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  exact fun e => he (by rw [e,map_zero])

theorem opposite_N (hf : Injective f) (hm : Odd m) (hψ : ψ.IsPrimitive) (hs : ∑ i,s i = 0) :
    h.N s * h.N (-s) = (Fintype.card F:R)^count s := by
  apply hf
  rw [map_mul,h.number,h.number,mul_mul_mul_comm,←sq,map_pow,map_natCast,
    opposites hm (h.injective hf) hψ hs]

theorem value_N [CharP F p] (v : Order g ρ V) (hg : Injective g)
    (hζ : ∃ ζ : S, IsPrimitiveRoot ζ (Fintype.card F-1))
    (hψ : ψ.IsPrimitive) {n : ℕ} (hq : Fintype.card F = p^n)
    {u : (ZMod m)ˣ} (ha : Twist τ σ u.val)
    (hr : ∀ x, ρ (σ x) = ι (r x)) (hs : ∑ i,s i = 0) :
    V (g (τ (h.N s))) = (∑ j ∈ Finset.range n, (degree s (u.val*p^j):ℤ)) * V (p:E) := by
  have he := jac_value v hg hζ hψ hq h.divides (-u) (h.residue_at ha hr) hs
  rw [←RingHom.comp_apply, h.number, v.mul (jac_nz _ hs hψ) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  have hv : V (Fintype.card F:E) = n * V (p:E) := by
    rw [hq,Nat.cast_pow,v.pow (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℤ) ≠ 0)
  rw [hv,mul_add,he,←mul_assoc,←mul_assoc (m:ℤ),mul_sum]
  simp only [degree_int hs,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Units.val_neg,
    neg_mul,add_mul,mul_comm (m:ℤ)]

end Regular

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

variable {R : Type v} [CommRing R] [IsDomain R]
    {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {m : ℕ} [NeZero m] {r : R →+* F} {f : R →+* E} {J : Type w} [Fintype J]

variable {S : Type*} [CommRing S] [IsDomain S] {τ σ : R →+* S} {ζ : R}
    {a b : ZMod m}

theorem average {H : Type*} [Fintype H] (e : H ≃ H) (y : H → ℤ) (a : H → ZMod m)
    (d : ZMod m → ℤ) {z v : ℤ} {n h : ℕ} (hn : 0 < n) (hv : v ≠ 0)
    (he : ∀ i, y (e i) = y i) (ha : ∀ i, y i ≠ 0 → a (e i) = a i * p)
    (hs : ∑ i, y i = n * v * h)
    (hc : ∀ i, y i ≠ 0 → z = (∑ j ∈ Finset.range n, d (a i * p^j)) * v) :
    (∑ i, d (a i) * y i) = h * z := by
  have same (j : ℕ) : (∑ i, d (a i * p^j) * y i) = ∑ i, d (a i) * y i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [←ih,←Equiv.sum_comp e (fun i => d (a i * p^j) * y i)]
      apply sum_congr rfl
      intro i _
      rw [he]
      by_cases hi : y i = 0
      · rw [hi,mul_zero,mul_zero]
      rw [ha _ hi,pow_succ',mul_assoc]
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n:ℤ) ≠ 0) hv)
  calc (n:ℤ) * v * (∑ i, d (a i) * y i) =
      (∑ j ∈ Finset.range n, ∑ i, d (a i*p^j)*y i) * v := by
        simp only [same,sum_const,card_range,nsmul_eq_mul]
        ring
    _ = ∑ i, y i * z := by
      rw [sum_comm,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [←sum_mul]
      by_cases hi : y i = 0
      · rw [hi,mul_zero,zero_mul,zero_mul]
      rw [hc _ hi]
      ring
    _ = _ := by rw [←sum_mul,hs,mul_assoc]

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Twist.exists_unit
#print axioms BUFM.PoleProof.Jacobi.General.Regular.value_N
#print axioms BUFM.PoleProof.Jacobi.General.Regular.opposite_N
#print axioms BUFM.PoleProof.Jacobi.General.average

end


-- PencilJPrime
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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

abbrev PrimeOf (K : Type u) [Field K] := HeightOneSpectrum (𝓞 K)

def point (v : Place K) : PrimeOf K := ⟨v.val,v.property.1,v.property.2⟩

def primeOf (v : PrimeOf K) : Place K := ⟨v.asIdeal,v.isPrime,v.ne_bot⟩

abbrev kappa (v : PrimeOf K) := 𝓞 K ⧸ v.asIdeal

variable (v : PrimeOf K)

scoped instance kFin : Fintype (kappa v) := by
  haveI := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Fintype.ofFinite _

scoped instance kField : Field (kappa v) := Ideal.Quotient.field _

abbrev red := Ideal.Quotient.mk v.asIdeal

abbrev over := ringChar (kappa v)

theorem over_card : ∃ n : ℕ, 0 < n ∧ Nat.Prime (over v) ∧ Fintype.card (kappa v) = over v ^ n := by
  obtain ⟨n,hp,h⟩ := FiniteField.card (kappa v) (over v)
  exact ⟨n,n.prop,hp,h⟩

theorem norm_card : Ideal.absNorm v.asIdeal = Fintype.card (kappa v) :=
  @Nat.card_eq_fintype_card (kappa v) _

theorem prime_norm : Primes.norm (primeOf v) = Fintype.card (kappa v) :=
  @Nat.card_eq_fintype_card (kappa v) _

theorem power_principal : ∃ x : 𝓞 K, v.asIdeal ^ classNumber K = Ideal.span {x} := by
  have h := mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot
  have hh := pow_mem h (classNumber K)
  have hp : Submodule.IsPrincipal (v.asIdeal ^ classNumber K) := by
    apply (ClassGroup.mk0_eq_one_iff hh).mp
    change ClassGroup.mk0 ((⟨v.asIdeal,h⟩ : (Ideal (𝓞 K))⁰)^classNumber K) = 1
    rw [map_pow]
    exact pow_card_eq_one
  exact hp.principal

def generator : 𝓞 K := (power_principal v).choose

theorem gen_power : Ideal.span {generator v} = v.asIdeal ^ classNumber K :=
  (power_principal v).choose_spec.symm

theorem gen_nz : generator v ≠ 0 := by
  rw [Ne,←Ideal.span_singleton_eq_bot,gen_power]
  exact pow_ne_zero _ v.ne_bot

theorem gen_norm : (Algebra.norm ℤ (generator v)).natAbs =
    (Fintype.card (kappa v)) ^ classNumber K := by
  rw [←Ideal.absNorm_span_singleton,gen_power,map_pow,norm_card]

theorem gen_div (x : 𝓞 K) (hx : x ∈ v.asIdeal) : generator v ∣ x ^ classNumber K := by
  rw [←Ideal.mem_span_singleton,gen_power]
  exact Ideal.pow_mem_pow hx _

end General
end Jacobi
end BUFM.PoleProof
end

end


-- PencilJIdeal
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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open FractionalIdeal
variable (v : PrimeOf K)

def ord (x : K) : ℤ := FractionalIdeal.count K v (spanSingleton (𝓞 K)⁰ x)

abbrev inc (K : Type u) [Field K] := algebraMap (𝓞 K) K

theorem ord_nonneg (x : 𝓞 K) : 0 ≤ ord v (inc K x) := by
  rw [ord,inc,←coeIdeal_span_singleton]
  exact count_coe_nonneg _ _ _

theorem ord_mem {x : 𝓞 K} (hx : x ≠ 0) (n : ℕ) :
    (n:ℤ) ≤ ord v (inc K x) ↔ x ∈ v.asIdeal ^ n := by
  have hi : Ideal.span {x} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hx
  rw [ord,inc,←coeIdeal_span_singleton,count_coe K v hi,Int.ofNat_le,
    ← Associates.le_singleton_iff x n v.asIdeal,
    Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr hx) v.associates_irreducible]

theorem ord_pos {x : 𝓞 K} (hx : x ≠ 0) :
    0 < ord v (inc K x) ↔ red v x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ←show v.asIdeal^1 = v.asIdeal from pow_one _,
    ←ord_mem v hx]
  omega

theorem ord_eq {x : 𝓞 K} (hx : x ≠ 0) :
    ord v (inc K x) = 0 ↔ red v x ≠ 0 := by
  rw [Ne,←ord_pos v hx]
  have hn := ord_nonneg v x
  omega

theorem orderAt : Order (inc K) (red v) (ord v) where
  mul ha hb := by
    rw [ord,ord,ord,←spanSingleton_mul_spanSingleton]
    exact count_mul _ v (mt spanSingleton_eq_zero_iff.mp ha) (mt spanSingleton_eq_zero_iff.mp hb)
  unit {x} hx := (ord_eq v (fun h => hx (by rw [h,map_zero]))).mpr hx

theorem ord_prime (hp : over v = p) : 0 < ord v (p:K) := by
  rw [← map_natCast (inc K),ord_pos v (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero),
    map_natCast,←hp,CharP.cast_eq_zero]

theorem same_principal {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ w : PrimeOf K, ord w x = ord w y) :
    spanSingleton (𝓞 K)⁰ x = spanSingleton (𝓞 K)⁰ y := by
  rw [←finprod_heightOneSpectrum_factorization' K (mt spanSingleton_eq_zero_iff.mp hx),
    ←finprod_heightOneSpectrum_factorization' K (mt spanSingleton_eq_zero_iff.mp hy)]
  apply finprod_congr
  intro w
  exact congrArg ((w.asIdeal:FractionalIdeal (𝓞 K)⁰ K)^·) (h w)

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open FractionalIdeal
variable (v : PrimeOf K)

theorem downstairs (hp : over v = p) : Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = p := by
  have hd : v.asIdeal.under ℤ = Ideal.span {(p:ℤ)} := by
    ext x
    rw [Ideal.under_def,Ideal.mem_comap,←Ideal.Quotient.eq_zero_iff_mem,
      show algebraMap ℤ (𝓞 K) x = (x:𝓞 K) by simp,map_intCast,Ideal.mem_span_singleton,←hp]
    exact CharP.intCast_eq_zero_iff (kappa v) (over v) x
  rw [hd,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_eq_fintype_card,ZMod.card]

theorem frobenius [IsGalois ℚ K] (hp : over v = p) :
    ∃ g : K ≃ₐ[ℚ] K, ∀ x : 𝓞 K, red v (RingOfIntegers.mapRingHom g x) = (red v x)^p := by
  haveI : Finite (𝓞 K ≃ₐ[ℤ] 𝓞 K) :=
    Finite.of_surjective _ (galRestrict ℤ ℚ K (𝓞 K)).surjective
  haveI := Algebra.isInvariant_of_isGalois' ℤ ℚ K (𝓞 K)
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨f,hf⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (𝓞 K ≃ₐ[ℤ] 𝓞 K) v.asIdeal
  obtain ⟨g,rfl⟩ := (galRestrict ℤ ℚ K (𝓞 K)).surjective f
  refine ⟨g,fun x => ?_⟩
  have he : RingOfIntegers.mapRingHom g x = galRestrict ℤ ℚ K (𝓞 K) g x :=
    RingOfIntegers.ext (algebraMap_galRestrict_apply ℤ g x).symm
  rw [he,←map_pow]
  apply Ideal.Quotient.eq.mpr
  rw [←downstairs v hp]
  exact hf x

variable {g : K ≃ₐ[ℚ] K}
    (hg : ∀ x : 𝓞 K, red v (RingOfIntegers.mapRingHom g x) = (red v x)^p)

include hg in
theorem fixes_ideal : v.asIdeal.map (RingOfIntegers.mapRingEquiv g) = v.asIdeal := by
  ext x
  obtain ⟨y,rfl⟩ := (RingOfIntegers.mapRingEquiv g).surjective x
  rw [Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv g).surjective]
  have he : RingOfIntegers.mapRingEquiv g y ∈ v.asIdeal ↔ y ∈ v.asIdeal := by
    change RingOfIntegers.mapRingHom g y ∈ v.asIdeal ↔ _
    rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,hg y,
      pow_eq_zero_iff (Fact.out : p.Prime).ne_zero]
  rw [he]
  exact ⟨fun ⟨z,hz,h⟩ => (RingOfIntegers.mapRingEquiv g).injective h ▸ hz,fun h => ⟨y,h,rfl⟩⟩

include hg in
theorem fixes_order (x : 𝓞 K) (hx : x ≠ 0) :
    ord v (g x) = ord v x := by
  let e := RingOfIntegers.mapRingEquiv g
  change ord v (inc K (e x)) = ord v (inc K x)
  have hf (n : ℕ) : (n:ℤ) ≤ ord v (inc K (e x)) ↔ (n:ℤ) ≤ ord v (inc K x) := by
    rw [ord_mem v ((map_ne_zero_iff e e.injective).mpr hx),ord_mem v hx]
    have he : (v.asIdeal^n).map e = v.asIdeal^n := by rw [Ideal.map_pow,fixes_ideal v hg]
    conv_lhs => rw [←he,Ideal.mem_map_iff_of_surjective _ e.surjective]
    exact ⟨fun ⟨z,hz,h⟩ => e.injective h ▸ hz,fun h => ⟨x,h,rfl⟩⟩
  have h₁ := hf (ord v (inc K x)).toNat
  have h₂ := hf (ord v (inc K (e x))).toNat
  have h₃ := ord_nonneg v x
  have h₄ := ord_nonneg v (e x)
  omega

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

variable [Algebra K L] [IsGalois ℚ L] {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]

theorem lift_emb (σ : K →ₐ[ℚ] E) : ∃ t : L →ₐ[ℚ] E, ∀ x : K, t (algebraMap K L x) = σ x := by
  letI : Algebra K E := σ.toRingHom.toAlgebra
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K _
  let t : L →ₐ[K] E := IsAlgClosed.lift
  exact ⟨t.restrictScalars ℚ,fun x => t.commutes x⟩

theorem cover_emb (η : L →ₐ[ℚ] E) : Bijective fun σ : K →ₐ[ℚ] L => η.comp σ := by
  constructor
  · intro a b h
    exact AlgHom.ext (fun x => η.injective (DFunLike.congr_fun h x))
  intro σ
  obtain ⟨t,ht⟩ := lift_emb (L:=L) σ
  letI : Algebra L E := η.toRingHom.toAlgebra
  refine ⟨(t.restrictNormal L).comp (IsScalarTower.toAlgHom ℚ K L),?_⟩
  ext x
  exact (t.restrictNormal_commutes L (algebraMap K L x)).trans (ht x)

def all_emb (η : L →ₐ[ℚ] E) : (K →ₐ[ℚ] L) ≃ (K →ₐ[ℚ] E) :=
  Equiv.ofBijective _ (cover_emb η)

theorem norm_prod (x : 𝓞 K) :
    ∏ σ : K →ₐ[ℚ] L, σ x = (Algebra.norm ℤ x : L) := by
  let η : L →ₐ[ℚ] AlgebraicClosure L := IsScalarTower.toAlgHom ℚ L _
  apply η.injective
  rw [map_prod,map_intCast]
  have he := Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ ℤ⁰ x
  rw [Fintype.prod_equiv (all_emb (K:=K) η) (fun σ => η.toRingHom (σ x)) (fun t => t x) (fun _ => rfl),
    ← Algebra.norm_eq_prod_embeddings ℚ (AlgebraicClosure L),RingOfIntegers.coe_eq_algebraMap,he]
  simp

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open FractionalIdeal
variable (v : PrimeOf K)

variable [Algebra K L] [IsGalois ℚ L] (w : PrimeOf L)

theorem embedding_sum {n : ℕ} (hq : Fintype.card (kappa v) = p^n) :
    (∑ σ : K →ₐ[ℚ] L, ord w (σ (generator v))) = (n:ℤ) * ord w (p:L) * classNumber K := by
  rw [←(orderAt w).prod (fun σ : K →ₐ[ℚ] L => σ (generator v))
    (fun σ => (map_ne_zero_iff σ σ.injective).mpr
      (RingOfIntegers.coe_ne_zero_iff.mpr (gen_nz v))),norm_prod]
  have he := gen_norm v
  rw [hq] at he
  have hp : (p:L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rcases Int.natAbs_eq_iff.mp he with eq|eq
  · rw [eq,Int.cast_natCast,Nat.cast_pow,Nat.cast_pow,
      (orderAt w).pow (pow_ne_zero n hp),(orderAt w).pow hp,mul_comm]
  · rw [eq,Int.cast_neg,Int.cast_natCast,Nat.cast_pow,Nat.cast_pow,
      (orderAt w).neg (pow_ne_zero _ (pow_ne_zero _ hp)),
      (orderAt w).pow (pow_ne_zero n hp),(orderAt w).pow hp,mul_comm]

theorem embedding_residue {σ : K →ₐ[ℚ] L} (hx : ord w (σ (generator v)) ≠ 0) :
    ∃ ι : kappa v →+* kappa w, ∀ x, red w (RingOfIntegers.mapRingHom σ x) = ι (red v x) := by
  let e := RingOfIntegers.mapRingHom σ
  have hy : red w (e (generator v)) = 0 := by
    by_contra h
    exact hx ((orderAt w).unit h)
  have hm : ∀ x ∈ v.asIdeal, (red w).comp e x = 0 := by
    intro x hx
    apply pow_eq_zero (n:=classNumber K)
    rw [←map_pow]
    obtain ⟨b,hb⟩ := gen_div v x hx
    rw [hb,RingHom.comp_apply,map_mul,map_mul,hy,zero_mul]
  exact ⟨Ideal.Quotient.lift v.asIdeal ((red w).comp e) hm,fun _ => rfl⟩

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.embedding_sum
#print axioms BUFM.PoleProof.Jacobi.General.embedding_residue
#print axioms BUFM.PoleProof.Jacobi.General.frobenius
#print axioms BUFM.PoleProof.Jacobi.General.same_principal

end


-- PencilJSupport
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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

theorem primitive_of_root {F : Type u} [Field F] [Finite F]
    {E : Type*} [Field E] {ζ : E} (hz : IsPrimitiveRoot ζ (ringChar F)) :
    ∃ ψ : AddChar F E, ψ.IsPrimitive := by
  let p := ringChar F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  let φ := AddChar.zmodChar p hz.pow_eq_one
  have hp : φ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hz
  letI : Algebra (ZMod p) F := ZMod.algebra _ _
  refine ⟨φ.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one ?_⟩
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  intro he
  have hh := DFunLike.congr_fun he a
  exact ha ((hp.zmod_char_eq_one_iff p _).mp hh)

variable (v : PrimeOf K)

theorem primitive_exists {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] :
    ∃ ψ : AddChar (kappa v) E, ψ.IsPrimitive := by
  obtain ⟨n,hn,hp,h⟩ := over_card v
  haveI : Fact (over v).Prime := ⟨hp⟩
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E (over v)
  exact primitive_of_root hz

theorem residue_injective {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [CharZero L]
    (τ : K →ₐ[ℚ] L) : Injective (RingOfIntegers.mapRingHom τ) :=
  fun _ _ h => RingOfIntegers.ext (τ.injective (congrArg Subtype.val h))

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

abbrev extInt {E : Type*} [Field E] [CharZero E] (σ : K →ₐ[ℚ] E) := RingOfIntegers.mapRingHom σ

structure Indices (m : ℕ) [NeZero m] (τ : K →ₐ[ℚ] L) where
  primitive : ∃ ζ : 𝓞 K, IsPrimitiveRoot ζ m
  a : (K →ₐ[ℚ] L) → (ZMod m)ˣ
  twist : ∀ σ, Twist (extInt τ) (extInt σ) (a σ).val

namespace Indices

variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

def of_root (τ : K →ₐ[ℚ] L) {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) : Indices m τ where
  primitive := ⟨ζ,hz⟩
  a σ := (Twist.exists_unit hz (residue_injective τ) (residue_injective σ)).choose
  twist σ := (Twist.exists_unit hz (residue_injective τ) (residue_injective σ)).choose_spec

def product (s : J → ZMod m) (x : 𝓞 K) : 𝓞 L :=
  ∏ σ : K →ₐ[ℚ] L, extInt σ x ^ degree s (d.a σ).val

theorem nonzero (s : J → ZMod m) {x : 𝓞 K} (hx : x ≠ 0) : d.product s x ≠ 0 := by
  unfold product
  exact prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _
    ((map_ne_zero_iff _ (residue_injective σ)).mpr hx)

theorem mul (s : J → ZMod m) (x y : 𝓞 K) : d.product s (x*y) = d.product s x * d.product s y := by
  simp only [product,map_mul,mul_pow,prod_mul_distrib]

theorem pow (s : J → ZMod m) (x : 𝓞 K) (n : ℕ) :
    d.product s (x^n) = d.product s x ^ n := by
  simp only [product,map_pow,←pow_mul,←Finset.prod_pow]
  simp only [←pow_mul,Nat.mul_comm n]

theorem value (w : PrimeOf L) (s : J → ZMod m) {x : 𝓞 K} (hx : x ≠ 0) :
    ord w (inc L (d.product s x)) =
      ∑ σ : K →ₐ[ℚ] L, (degree s (d.a σ).val : ℤ) * ord w (σ x) := by
  have h (σ : K →ₐ[ℚ] L) : inc L (extInt σ x) ≠ 0 :=
    (map_ne_zero_iff _ σ.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)
  rw [product,map_prod]
  simp only [map_pow]
  rw [(orderAt w).prod _ (fun σ => pow_ne_zero _ (h σ))]
  simp only [(orderAt w).pow (h _)]
  rfl

end Indices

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

def pre (g : L ≃ₐ[ℚ] L) : (K →ₐ[ℚ] L) ≃ (K →ₐ[ℚ] L) :=
  (AlgEquiv.refl : K ≃ₐ[ℚ] K).arrowCongr g.symm

variable (w : PrimeOf L) {g : L ≃ₐ[ℚ] L}
  (hg : ∀ x : 𝓞 L, red w (RingOfIntegers.mapRingHom g x) = (red w x)^p)

include hg in
theorem invariant {x : 𝓞 K} (hx : x ≠ 0) (σ : K →ₐ[ℚ] L) :
    ord w (pre g σ x) = ord w (σ x) := by
  have hn := (map_ne_zero_iff _ (residue_injective (pre g σ))).mpr hx
  have he := fixes_order w hg (extInt (pre g σ) x) hn
  change ord w (g (g.symm (σ x))) = ord w (pre g σ x) at he
  rw [g.apply_symm_apply] at he
  exact he.symm

include hg in
theorem rotation (hm : (m:kappa w) ≠ 0) (σ : K →ₐ[ℚ] L) :
    (d.a (pre g σ)).val = (d.a σ).val * p := by
  obtain ⟨ζ,hz⟩ := d.primitive
  have ht := hz.map_of_injective (residue_injective τ)
  have hs := hz.map_of_injective (residue_injective σ)
  let f := RingOfIntegers.mapRingHom g
  have hτ : f (extInt τ ζ) = extInt τ ζ ^ p := by
    apply roots_inj (red w) hm
    · rw [←map_pow,ht.pow_eq_one,map_one]
    · rw [←pow_mul,Nat.mul_comm,pow_mul,ht.pow_eq_one,one_pow]
    · rw [hg,map_pow]
  have hσ : f (extInt (pre g σ) ζ) = extInt σ ζ := RingOfIntegers.ext (g.apply_symm_apply _)
  apply ZMod.val_injective
  apply hs.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have he := congrArg f (d.twist (pre g σ) ζ hz.pow_eq_one)
  rw [hτ,map_pow,hσ,d.twist σ ζ hz.pow_eq_one,←pow_mul] at he
  rw [←he]
  exact pow_congr hs.pow_eq_one (by simp)

end Indices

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L] {v : PrimeOf K}
   (h : Regular m (red v)) (hs : ∑ i,s i = 0)
   (hζ : ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ (Fintype.card (kappa v)-1))
   (hψ : ∃ ψ : AddChar (kappa v) L, ψ.IsPrimitive)

include hs hζ hψ in
theorem at_over (w : PrimeOf L) (he : over w = over v) :
    ord w (inc L (d.product s (generator v))) =
      classNumber K * ord w (inc L (extInt τ (h.N s))) := by
  obtain ⟨n,hn,hp,hq⟩ := over_card v
  haveI : Fact (over v).Prime := ⟨hp⟩
  obtain ⟨ψ,hψ⟩ := hψ
  obtain ⟨g,hg⟩ := frobenius w he
  have hm : (m:kappa w) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ (over w),he,←CharP.cast_eq_zero_iff (kappa v)]
    exact h.nonzero
  rw [d.value w s (gen_nz v)]
  refine average (p:=over v) (pre (K:=K) g) (fun σ => ord w (σ (generator v))) (fun σ => (d.a σ).val)
    (fun a => degree s a) hn (ord_prime w he).ne'
    (invariant w hg (gen_nz v)) (fun σ _ => d.rotation w hg hm σ)
    (embedding_sum v w hq) ?_
  intro σ hx
  obtain ⟨ι,hι⟩ := embedding_residue v w hx
  exact h.value_N (orderAt w) (FaithfulSMul.algebraMap_injective _ _) hζ hψ hq (d.twist σ) hι hs

include hs hψ in
theorem away_over (hm : Odd m) (w : PrimeOf L) (he : over w ≠ over v) :
    ord w (inc L (d.product s (generator v))) =
      classNumber K * ord w (inc L (extInt τ (h.N s))) := by
  obtain ⟨n,hn,hp,hq⟩ := over_card v
  haveI : Fact (over v).Prime := ⟨hp⟩
  obtain ⟨ψ,hψ⟩ := hψ
  have hu : red w (extInt τ (h.N s)) ≠ 0 := by
    have hi := τ.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    have hh := h.opposite_N (f:=τ.toRingHom.comp (inc K)) hi hm hψ hs
    intro hz
    have h₀ := congrArg ((red w).comp (extInt τ)) hh
    rw [map_mul,RingHom.comp_apply,hz,zero_mul,map_pow,map_natCast,hq,Nat.cast_pow] at h₀
    exact he (CharP.ringChar_of_prime_eq_zero hp (pow_eq_zero (pow_eq_zero h₀.symm)))
  rw [(orderAt w).unit hu,mul_zero,d.value w s (gen_nz v)]
  apply sum_eq_zero
  intro σ _
  suffices ord w (σ (generator v)) = 0 from mul_eq_zero_of_right _ this
  by_contra hx
  obtain ⟨ι,hι⟩ := embedding_residue v w hx
  apply he
  apply CharP.ringChar_of_prime_eq_zero hp
  rw [← map_natCast ι, CharP.cast_eq_zero, map_zero]

end Indices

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L] {v : PrimeOf K}
   (h : Regular m (red v)) (hs : ∑ i,s i = 0)
   (hζ : ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ (Fintype.card (kappa v)-1))
   (hψ : ∃ ψ : AddChar (kappa v) L, ψ.IsPrimitive)

include hs hζ in
theorem generator_value (hm : Odd m) (hp : ∃ ζ : L, IsPrimitiveRoot ζ (over v))
    (w : PrimeOf L) :
    ord w (inc L (d.product s (generator v))) =
      classNumber K * ord w (inc L (extInt τ (h.N s))) := by
  obtain ⟨ζ,hp⟩ := hp
  have hψ : ∃ ψ : AddChar (kappa v) L, ψ.IsPrimitive := primitive_of_root hp
  by_cases he : over w = over v
  · exact d.at_over h hs hζ hψ w he
  exact d.away_over h hs hψ hm w he

include hs hζ in
theorem generator_principal (hm : Odd m) (hp : ∃ ζ : L, IsPrimitiveRoot ζ (over v)) :
    Ideal.span {d.product s (generator v)} =
      Ideal.span {extInt τ (h.N s)} ^ classNumber K := by
  have hn : h.N s ≠ 0 := by
    obtain ⟨ζ,hp⟩ := hp
    obtain ⟨ψ,hψ⟩ : ∃ ψ : AddChar (kappa v) L, ψ.IsPrimitive := primitive_of_root hp
    exact h.nonzero_N (τ.toRingHom.comp (inc K)) hψ hs
  have he := (map_ne_zero_iff _ (residue_injective τ)).mpr hn
  rw [Ideal.span_singleton_pow]
  apply FractionalIdeal.coeIdeal_injective (K:=L)
  simp only [FractionalIdeal.coeIdeal_span_singleton,map_pow]
  apply same_principal (RingOfIntegers.coe_ne_zero_iff.mpr (d.nonzero s (gen_nz v)))
    (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.mpr he))
  intro w
  rw [(orderAt w).pow (RingOfIntegers.coe_ne_zero_iff.mpr he)]
  exact d.generator_value h hs hζ hm hp w

end Indices

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Indices.generator_principal
#print axioms BUFM.PoleProof.Jacobi.General.Indices.generator_value

end


-- PencilJAbs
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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L] (φ : L →+* ℂ)

theorem star_root {z : ℂ} (hz : z^m = 1) : z * starRingEnd ℂ z = 1 := by
  have ho : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,NeZero.pos m,hz⟩
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ho.norm_eq_one,one_pow,Complex.ofReal_one]

theorem complex_power {z : ℂ} (hz : z^m = 1) (a : ZMod m) :
    (starRingEnd ℂ z)^(-a).val = z^a.val := by
  have hh := pow_congr hz (a:=(-a).val+a.val) (b:=0) (by simp)
  rw [pow_zero,pow_add] at hh
  calc _ = (starRingEnd ℂ z)^(-a).val * (z^(-a).val*z^a.val) := by rw [hh,mul_one]
       _ = _ := by rw [←mul_assoc,←mul_pow,mul_comm _ z,star_root hz,one_pow,one_mul]

def conjugate : (K →ₐ[ℚ] L) ≃ (K →ₐ[ℚ] L) :=
  let e := all_emb (K:=K) φ.toRatAlgHom
  (e.trans ((AlgEquiv.refl : K ≃ₐ[ℚ] K).arrowCongr (Complex.conjAe.restrictScalars ℚ))).trans e.symm

theorem conjugate_eq (σ : K →ₐ[ℚ] L) (x : K) :
    φ (conjugate φ σ x) = starRingEnd ℂ (φ (σ x)) := by
  let e := all_emb (K:=K) φ.toRatAlgHom
  let c := (AlgEquiv.refl : K ≃ₐ[ℚ] K).arrowCongr (Complex.conjAe.restrictScalars ℚ)
  exact DFunLike.congr_fun (e.apply_symm_apply (c (e σ))) x

theorem conjugate_index (σ : K →ₐ[ℚ] L) :
    (d.a (conjugate φ σ)).val = -(d.a σ).val := by
  obtain ⟨ζ,hz⟩ := d.primitive
  apply Twist.unique hz (residue_injective (conjugate φ σ)) (d.twist _)
  apply Twist.of_generator hz
  let f := φ.comp (inc L)
  apply (φ.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 L) L))
  change f (extInt τ ζ) = f _
  rw [map_pow,d.twist σ ζ hz.pow_eq_one,map_pow]
  have he : f (extInt (conjugate φ σ) ζ) = starRingEnd ℂ (f (extInt σ ζ)) := conjugate_eq φ σ ζ
  rw [he,complex_power (m:=m)]
  rw [←map_pow,←map_pow,hz.pow_eq_one,map_one,map_one]

end Indices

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L] (φ : L →+* ℂ)

theorem product_abs (hs : ∑ i, s i = 0) (x : 𝓞 K) :
    ‖φ (d.product s x)‖ ^ 2 = (Ideal.absNorm (Ideal.span {x}):ℝ) ^ count s := by
  let P (σ : K →ₐ[ℚ] L) := φ (σ x)^degree s (d.a σ).val
  have he : φ (d.product s x) = ∏ σ, P σ := by
    change φ ((inc L) (d.product s x)) = _
    rw [product,map_prod,map_prod]
    simp only [map_pow]
    rfl
  have hh (σ : K →ₐ[ℚ] L) : P (conjugate φ σ) * starRingEnd ℂ (P σ) =
      (starRingEnd ℂ (φ (σ x))) ^ count s := by
    unfold P
    rw [conjugate_eq,conjugate_index,map_pow,←pow_add,add_comm,
      complement hs (d.a σ).isUnit]
  have hp : (∏ σ, P σ) * starRingEnd ℂ (∏ σ,P σ) =
      starRingEnd ℂ (φ (∏ σ : K →ₐ[ℚ] L,σ x)) ^ count s := by
    conv_lhs => lhs; rw [←Equiv.prod_comp (conjugate φ) P]
    rw [map_prod,←prod_mul_distrib,map_prod,map_prod,←Finset.prod_pow]
    exact prod_congr rfl (fun σ _ => hh σ)
  rw [he,sq]
  conv_lhs => rhs; rw [←Complex.norm_conj (∏ σ,P σ)]
  rw [←norm_mul,hp,
    norm_pow,Complex.norm_conj,norm_prod,map_intCast,Complex.norm_intCast,
    Ideal.absNorm_span_singleton,Int.cast_natAbs,Int.cast_abs]

end Indices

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Regular
variable {v : PrimeOf K} (h : Regular m (red v)) (hs : ∑ i,s i = 0)

include hs in
theorem nonzero_number : h.N s ≠ 0 := by
  obtain ⟨ψ,hψ⟩ := primitive_exists (E:=AlgebraicClosure K) v
  exact h.nonzero_N ((algebraMap K (AlgebraicClosure K)).comp (inc K)) hψ hs

include hs in
theorem opposite_number (hm : Odd m) :
    h.N s * h.N (-s) = (Fintype.card (kappa v):𝓞 K)^count s := by
  obtain ⟨ψ,hψ⟩ := primitive_exists (E:=AlgebraicClosure K) v
  exact h.opposite_N (f:=(algebraMap K (AlgebraicClosure K)).comp (inc K))
    ((algebraMap K _).injective.comp (FaithfulSMul.algebraMap_injective _ _)) hm hψ hs

theorem star_number (φ : 𝓞 K →+* ℂ) (s : J → ZMod m) :
    starRingEnd ℂ (φ (h.N s)) = φ (h.N (-s)) := by
  let f := (starRingEnd ℂ).comp φ
  change f (h.N s) = φ (h.N (-s))
  unfold N
  rw [map_num φ (Y:=fun i x => φ (h.table (-s) i x)) (fun _ _ => rfl)]
  apply map_num
  intro i x
  by_cases hx : x = 0
  · simp [hx, table]
  let u := Units.mk0 x hx
  change f (h.table s i u.val) = φ (h.table (-s) i u.val)
  rw [table_coe,table_coe,RingHom.comp_apply,map_pow,map_pow,map_pow,Pi.neg_apply]
  have h₀ := Indices.complex_power
    (show φ (h.lift u)^m = 1 by rw [←map_pow,h.root_lift,map_one]) (-(s i))
  rw [neg_neg] at h₀
  exact h₀

include hs in
theorem abs_number (hm : Odd m) (φ : 𝓞 K →+* ℂ) :
    ‖φ (h.N s)‖ ^ 2 = (Ideal.absNorm v.asIdeal:ℝ) ^ count s := by
  rw [sq,norm_card]
  conv_lhs => rhs; rw [←Complex.norm_conj]
  rw [←norm_mul,h.star_number,←map_mul,h.opposite_number hs hm,map_pow,map_natCast,
    norm_pow,Complex.norm_natCast]

end Regular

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
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

theorem torsion_ratio {x y : 𝓞 K} (hx : x ≠ 0)
    (hi : Ideal.span {x} = Ideal.span {y})
    (ha : ∀ φ : K →+* ℂ, ‖φ x‖ ^ 2 = ‖φ y‖ ^ 2) :
    ∃ u : 𝓞 K, IsOfFinOrder u ∧ y = x*u := by
  obtain ⟨u,rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp hi
  have hu : u ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion, InfinitePlace.eq_iff_eq]
    intro φ
    have h := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp (ha φ)
    change ‖φ (inc K x)‖ = ‖φ (inc K (x*u.val))‖ at h
    rw [map_mul,map_mul,norm_mul] at h
    have hh : ‖φ (inc K x)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero_iff _ φ.injective).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr hx))
    exact (mul_left_cancel₀ hh (h.symm.trans (mul_one _).symm))
  obtain ⟨n,hn,he⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _ u).mp hu)
  exact ⟨u.val,isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,by rw [←Units.val_pow_eq_pow_val,he,Units.val_one]⟩,rfl⟩

theorem spans_of_power {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (he : Ideal.span {x} ^ n = Ideal.span {y} ^ n) : Ideal.span {x} = Ideal.span {y} := by
  have h₁ := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have h₂ := RingOfIntegers.coe_ne_zero_iff.mpr hy
  apply FractionalIdeal.coeIdeal_injective (K:=K)
  simp only [FractionalIdeal.coeIdeal_span_singleton]
  apply same_principal h₁ h₂
  intro w
  have hh := congrArg (fun I : Ideal (𝓞 K) =>
    FractionalIdeal.count K w (I:FractionalIdeal (𝓞 K)⁰ K)) he
  simp only [Ideal.span_singleton_pow,FractionalIdeal.coeIdeal_span_singleton,map_pow] at hh
  change ord w (inc K x ^ n) = ord w (inc K y ^ n) at hh
  rw [(orderAt w).pow h₁,(orderAt w).pow h₂] at hh
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℤ) ≠ 0) hh

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Regular.abs_number
#print axioms BUFM.PoleProof.Jacobi.General.Indices.product_abs
#print axioms BUFM.PoleProof.Jacobi.General.torsion_ratio

end
