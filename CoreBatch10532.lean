import CoreBatch10205
import CoreBatch10248
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CoreBatch10201


-- KDFrame
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Fibres
open Vector
variable {X Y : Type u} [MulAction G X]

structure Frame (G X Y : Type u) [Group G] [MulAction G X] where
  atX : Y → X
  t : Y → G
  stab : ∀ y g, g • atX y = atX y ↔ g = 1 ∨ g = t y
  separate : ∀ y z (g : G), g • atX y = atX z → y = z
  cover : ∀ x, ∃ y, ∃ g : G, g • atX y = x

abbrev sectionSet (X : Type u) [MulAction G X] (A : Action G M) :=
  {f : X → M // ∀ (g : G) x, f (g • x) = A g (f x)}

namespace Frame
variable (P : Frame G X Y) (A : Action G M)
abbrev fixed (y : Y) := {m : M // A (P.t y) m = m}

def read : sectionSet X A → ∀ y, P.fixed A y :=
  fun f y => ⟨f.val (P.atX y),by
    rw [← f.property, (P.stab y (P.t y)).mpr (.inr rfl)]⟩

lemma along (f : ∀ y, P.fixed A y) (y z : Y) (a b : G)
    (e : a • P.atX y = b • P.atX z) : A a (f y) = A b (f z) := by
  have h : (b⁻¹*a) • P.atX y = P.atX z := by rw [mul_smul,e,inv_smul_smul]
  obtain rfl := P.separate y z _ h
  have he : A (b⁻¹*a) (f y) = f y := by
    rcases (P.stab y _).mp h with h|h
    · rw [h,map_one,AddMonoid.End.one_apply]
    rw [h]
    exact (f y).property
  have t := congrArg (A b) he
  rw [← act_mul,mul_inv_cancel_left] at t
  exact t

lemma bij : Function.Bijective (P.read A) := by
  constructor
  · intro f g h
    apply Subtype.ext
    funext x
    obtain ⟨y,a,rfl⟩ := P.cover x
    rw [f.property,g.property]
    exact congrArg (A a) (congrArg Subtype.val (congrFun h y))
  · intro f
    choose y a ha using P.cover
    let m := fun x => A (a x) (f (y x))
    have h (x) (b : G) (z : Y) (hz : b • P.atX z = x) : m x = A b (f z) :=
      P.along A f _ _ _ _ ((ha x).trans hz.symm)
    have he : ∀ g x, m (g • x) = A g (m x) := by
      intro g x
      rw [h (g • x) (g*a x) (y x) (by rw [mul_smul,ha]),act_mul]
    refine ⟨⟨m,he⟩,funext fun z => Subtype.ext ?_⟩
    change m (P.atX z) = _
    rw [h _ 1 z (one_smul _ _),map_one,AddMonoid.End.one_apply]

lemma count [Fintype Y] [Finite M] :
    Nat.card (sectionSet X A) = ∏ y, Nat.card (P.fixed A y) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (P.bij A)),Nat.card_pi]
end Frame
end Fibres
end BUFM.PositiveBG.Signed
end

end


-- KDFrameInduced
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Fibres
open Vector
variable {X Y : Type u} [MulAction G X]
variable {J E : Type u} [Group J] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [MulAction J Y] {π : G →* E}
    {H : Subgroup E} {V : J →* G} {r : J →* H} {e : Y ≃ X}
    (a : ∀ j y, e (j • y) = V j • e y) (b : ∀ j, π (V j) = (r j).val)
    (c : V.range = H.comap π) (hs : Function.Surjective π) (D : Action H M)

include a b c hs in
lemma distributed :
    Nat.card (sectionSet X ((Vector.act D).comp π)) = Nat.card (sectionSet Y (D.comp r)) := by
  let t : sectionSet X ((Vector.act D).comp π) → sectionSet Y (D.comp r) :=
    fun v => ⟨fun y => v.val (e y) (origin H),fun j y => by
      change v.val (e (j • y)) (origin H) = _
      rw [a,v.property,MonoidHom.comp_apply,b,step_base];rfl⟩
  choose s h using fun i : X₀ H => hs (rep H i)
  have ht : Function.Bijective t := by
    constructor
    · intro v w hv
      apply Subtype.ext
      funext x i
      obtain ⟨y,hy⟩ := e.surjective ((s i)⁻¹ • x)
      have hy' : s i • e y = x := by rw [hy,smul_inv_smul]
      rw [← hy',v.property,w.property,MonoidHom.comp_apply,h,anchor,anchor]
      exact congrFun (congrArg Subtype.val hv) y
    · intro m
      let d := m.val ∘ e.symm
      have hd (j : J) (x : X) : d (V j • x) = D (r j) (d x) := by
        obtain ⟨y,rfl⟩ := e.surjective x
        rw [← a]
        simp only [d,Function.comp_apply,e.symm_apply_apply,m.property,MonoidHom.comp_apply]
      have hv (k : G) (z : H) (hz : π k = z.val) (x : X) :
          d (k • x) = D z (d x) := by
        obtain ⟨j,rfl⟩ := c.ge (show π k ∈ H by rw [hz];exact z.property)
        rw [hd,show r j = z from Subtype.ext ((b j).symm.trans hz)]
      let w := fun x : X => fun i : X₀ H => d ((s i)⁻¹ • x)
      have hw (g : G) (x : X) : w (g • x) = Vector.act D (π g) (w x) := by
        funext k
        obtain ⟨i,rfl⟩ := (MulAction.toPerm (π g)).surjective k
        change w (g • x) (π g • i) = Vector.act D (π g) (w x) (π g • i)
        rw [step]
        change d ((s _)⁻¹ • (g • x)) = D _ (d ((s i)⁻¹ • x))
        rw [← hv ((s (π g • i))⁻¹ * (g * s i)) _ (by rw [map_mul,map_inv,map_mul,h,h];rfl),
          mul_smul,mul_smul,smul_inv_smul]
      refine ⟨⟨w,hw⟩,Subtype.ext (funext fun y => ?_)⟩
      change d ((s (origin H))⁻¹ • e y) = m.val y
      rw [hv _ 1 (by rw [map_inv,h,rep_origin,inv_one];rfl),map_one,AddMonoid.End.one_apply]
      exact congrArg m.val (e.symm_apply_apply y)
  exact Nat.card_congr (Equiv.ofBijective t ht)
end Fibres
end BUFM.PositiveBG.Signed
end

end


-- KDFrameCharge
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Fibres
open Vector
variable {X Y : Type u} [MulAction G X]
variable {E : Type u} [Group E] [MulAction E Y]
lemma pulled (π : G →* E) (hs : Function.Surjective π) (f : X → Y)
    (hf : Function.Surjective f) (he : ∀ g x, f (g • x) = π g • f x)
    (hk : ∀ x y, f x = f y → ∃ g, π g = 1 ∧ g • x = y) (D : Action E M) :
    Nat.card (sectionSet X (D.comp π)) = Nat.card (sectionSet Y D) := by
  let j : sectionSet Y D → sectionSet X (D.comp π) := fun t =>
    ⟨t.val ∘ f,fun g x => (congrArg t.val (he g x)).trans (t.property _ _)⟩
  have h : Function.Bijective j := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext y
      obtain ⟨x,rfl⟩ := hf y
      exact congrFun (congrArg Subtype.val h) x
    intro a
    have hf0 := hf
    choose v hv using hf0
    have h (x) : a.val (v (f x)) = a.val x := by
      obtain ⟨g,hg,ht⟩ := hk x _ (hv (f x)).symm
      rw [← ht,a.property,MonoidHom.comp_apply,hg,map_one,AddMonoid.End.one_apply]
    refine ⟨⟨a.val ∘ v,?_⟩,Subtype.ext (funext h)⟩
    intro g y
    obtain ⟨g,rfl⟩ := hs g
    obtain ⟨x,rfl⟩ := hf y
    simp only [Function.comp_apply,← he,h,a.property,MonoidHom.comp_apply]
  exact (Nat.card_congr (Equiv.ofBijective j h)).symm

def sections (X : Type u) [MulAction G X] (A : Action G M) (N : Type u) [AddCommGroup N] :
    invariants (dual A (Orbit.base G X N)) ≃ sectionSet X (dual A (LocalRank.trivial G N)) where
  toFun f := ⟨fun x => AddMonoidHom.mk' (fun m => f.val m x)
    (fun a b => congrFun (f.val.map_add a b) x),fun g x => AddMonoidHom.ext fun m => by
      have h := congrFun (DFunLike.congr_fun ((mem_invariants _).mp f.property g) m) (g • x)
      change f.val (A g⁻¹ m) (g⁻¹ • (g • x)) = f.val m (g • x) at h
      rw [inv_smul_smul] at h
      exact h.symm⟩
  invFun t := ⟨AddMonoidHom.mk' (fun m x => t.val x m)
    (fun a b => funext fun x => map_add _ _ _),(mem_invariants _).mpr fun g =>
      AddMonoidHom.ext fun m => funext fun x => by
        have h := DFunLike.congr_fun (t.property g (g⁻¹ • x)) m
        rw [smul_inv_smul] at h
        exact h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma charge_sections [Finite M] [Finite N] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : p.Coprime (Nat.card G)) (A : Action G M) (B : Action G N)
    (U : Type u) [AddCommGroup U] :
    (charge hp A B).value (Orbit.base G X U) =
      (Nat.card (sectionSet X (dual (dual A B) (LocalRank.trivial G U))) : ℚ) :=
  congrArg Nat.cast (Nat.card_congr (sections X (dual A B) U))
end Fibres
end BUFM.PositiveBG.Signed
end

end


-- DPeriodAdic
section


/-! # Successive lifts in a principal adic topology -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

abbrev Adic (a : R) := IsAdicComplete (Ideal.span {a}) R

def Approx (a : R) (f : ℕ → R) (x : R) : Prop :=
  ∀ n, a^n ∣ x - f n

variable {a x y : R} {b : S} {f : ℕ → R}

theorem Approx.map (h : Approx a f x) (j : R →+* S) (ha : j a = b) :
    Approx b (fun n ↦ j (f n)) (j x) := by
  intro n
  simpa only [map_pow,map_sub,ha] using map_dvd j (h n)

theorem Approx.shift (h : Approx a f x) (k : ℕ) :
    Approx a (fun n ↦ f (n+k)) x := fun n ↦
  (pow_dvd_pow a (Nat.le_add_right n k)).trans (h (n+k))

theorem Approx.mul (h : Approx a f x) (z : R) : Approx a (fun n ↦ z * f n) (z*x) := by
  intro n
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (h n) _

variable [Adic a]

theorem adic_zero (h : ∀ n : ℕ, a^n ∣ x) : x = 0 := by
  apply IsHausdorff.haus' (I:=Ideal.span {a})
  intro n
  rw [SModEq.sub_mem,sub_zero,Ideal.smul_eq_mul,Ideal.mul_top,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact h n

theorem Approx.unique (h : Approx a f x) (h' : Approx a f y) : x = y :=
  sub_eq_zero.mp (adic_zero (a:=a) fun n ↦
    by simpa only [sub_sub_sub_cancel_right] using dvd_sub (h n) (h' n))

theorem limit (a : R) [Adic a] (f : ℕ → R) (h : ∀ n, a^n ∣ f (n+1) - f n) :
    ∃ x, Approx a f x := by
  let I := Ideal.span {a}
  have hc (m n : ℕ) (k : m ≤ n) : f m ≡ f n [SMOD I^m • (⊤ : Ideal R)] := by
    rw [Ideal.smul_eq_mul,Ideal.mul_top]
    induction n,k using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      apply ih.trans
      apply SModEq.symm
      rw [SModEq.sub_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact (pow_dvd_pow _ hn).trans (h n)
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' f (hc _ _)
  refine ⟨x,fun n ↦ ?_⟩
  have ht := (hx n).symm
  rwa [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at ht

theorem unit_of_near (h : a ∣ x-1) : IsUnit x := by
  let v : ℕ → R := Nat.rec 0 (fun n z ↦ z + (1-x)^n)
  have ht (n : ℕ) : v (n+1) = v n + (1-x)^n := rfl
  have hv (n : ℕ) : x * v n = 1 - (1-x)^n := by
    induction n with
    | zero => change x * 0 = _; simp
    | succ n ih => rw [ht,mul_add,ih,pow_succ]; ring
  have hd : a ∣ 1-x := by rwa [← neg_sub x 1,dvd_neg]
  obtain ⟨y,hy⟩ := limit a v fun n ↦ by
    rw [ht,add_sub_cancel_left]
    exact pow_dvd_pow_of_dvd hd _
  have he : x*y = 1 := (hy.mul x).unique fun n ↦ by
    rw [hv,sub_sub_cancel]
    exact pow_dvd_pow_of_dvd hd _
  exact isUnit_of_mul_eq_one x y he

end BUFM.Periods.DivisionTower
end

end


-- DPeriodStep
section

/-! # The Lubin–Tate polynomial gains one digit for nearby arguments -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q : ℕ} {a x y : R}

def step (a : R) (q : ℕ) (x : R) : R := a*x + x^q

theorem step.map (j : R →+* S) (a x : R) (q : ℕ) :
    j (step a q x) = step (j a) q (j x) := by
  rw [step,step,map_add,map_mul,map_pow]

theorem remainder (x z : R) (n : ℕ) :
    ∃ u : R, (x+z)^(n+1) = x^(n+1) + ((n+1:ℕ) : R) * x^n * z + z^2*u := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(n+1)*x^n + u*(x+z),?_⟩
    rw [pow_succ (x+z),hu,pow_succ x (n+1),pow_succ x n]
    simp only [Nat.cast_add,Nat.cast_one]
    ring

theorem step.gain (hq : 0 < q) (hq' : a ∣ (q:R)) {n : ℕ} (hn : 0 < n)
    (h : a^n ∣ x - y) : a^(n+1) ∣ step a q x - step a q y := by
  let z := x-y
  have hz : a^n ∣ z := h
  have hs : a ∣ z := (show a ∣ a^n from dvd_pow_self _ hn.ne').trans hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨u,hu⟩ := remainder y z k
  have hx : x = y+z := by unfold z; ring
  rw [step,step,hx,hu,pow_succ' a]
  rw [show a * (y+z) + (y^(k+1) + ((k+1:ℕ):R)*y^k*z + z^2*u) -
      (a*y + y^(k+1)) = a*z + ((k+1:ℕ):R)*y^k*z + z*z*u by ring]
  exact dvd_add (dvd_add (mul_dvd_mul_left _ hz)
    (mul_dvd_mul (dvd_mul_of_dvd_left hq' _) hz))
      (dvd_mul_of_dvd_left (mul_dvd_mul hs hz) _)

theorem step.iterate_map (j : R →+* S) (a x : R) (q n : ℕ) :
    j ((step a q)^[n] x) = (step (j a) q)^[n] (j x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',map,ih,Function.iterate_succ_apply']

theorem step.iterate_gain (hq : 0 < q) (hq' : a ∣ (q:R))
    (n : ℕ) (h : a ∣ x-y) :
    a^(n+1) ∣ (step a q)^[n] x - (step a q)^[n] y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact gain hq hq' (Nat.succ_pos _) ih

end BUFM.Periods.DivisionTower
end

end


-- DPeriodLift
section

/-! # Frobenius-compatible lifts of division chains in the relative Witt ring -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q : ℕ} {a x y : R}

theorem fixed [Adic a] {g : R → R} (z : R) (h₀ : a ∣ g z - z)
    (hg : ∀ (n : ℕ), 0 < n → ∀ x y : R, a^n ∣ x-y → a^(n+1) ∣ g x - g y) :
    ∃! x : R, a ∣ x-z ∧ g x = x := by
  let f := fun n : ℕ ↦ g^[n] z
  have hs : ∀ n, a^(n+1) ∣ f (n+1) - f n := by
    intro n
    induction n with
    | zero => rw [pow_one]; exact h₀
    | succ n ih =>
      have he (k : ℕ) : f (k+1) = g (f k) := Function.iterate_succ_apply' _ _ _
      rw [he (n+1),he n]
      rw [he n] at ih
      exact hg _ (Nat.succ_pos _) _ _ ih
  obtain ⟨x,hx⟩ := limit a f fun n ↦ (pow_dvd_pow _ (Nat.le_succ _)).trans (hs n)
  have ha : a ∣ x-z := by
    have h := dvd_add (hx 1) (hs 0)
    rw [sub_add_sub_cancel,pow_one] at h
    exact h
  have he : g x = x := by
    apply sub_eq_zero.mp
    apply adic_zero (a:=a)
    intro n
    have h := dvd_sub (hg _ (Nat.succ_pos n) _ _ (hx (n+1))) (hx (n+2))
    change a^(n+2) ∣ g x - g (f (n+1)) - (x - f (n+2)) at h
    rw [show f (n+2) = g (f (n+1)) from Function.iterate_succ_apply' _ _ _,
      sub_sub_sub_cancel_right] at h
    exact (pow_dvd_pow _ (Nat.le_add_right _ _)).trans h
  refine ⟨x,⟨ha,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  apply sub_eq_zero.mp
  apply adic_zero (a:=a)
  intro n
  have hl : a^(n+1) ∣ y-x := by
    induction n with
    | zero => simpa only [Nat.zero_add,pow_one,sub_sub_sub_cancel_right] using dvd_sub hy ha
    | succ n ih =>
      simpa only [hy',he] using hg _ (Nat.succ_pos _) _ _ ih
  exact (pow_dvd_pow _ (Nat.le_succ _)).trans hl

theorem lift [Adic a] (φ : R ≃+* R) (ha : φ a = a)
    (hq : 0 < q) (hq' : a ∣ (q:R)) (z : R) (hz : a ∣ z^q-φ z) :
    ∃! x : R, a ∣ x-z ∧ φ x = step a q x := by
  let g := fun x ↦ φ.symm (step a q x)
  have hi : φ.symm a = a := φ.symm_apply_eq.mpr ha.symm
  have hg : a ∣ g z - z := by
    have h := map_dvd φ.symm (dvd_add (dvd_mul_right a z) hz)
    rwa [hi,←add_sub_assoc,map_sub,RingEquiv.symm_apply_apply] at h
  have hs (n : ℕ) (hn : 0 < n) (x y : R) (h : a^n ∣ x-y) :
      a^(n+1) ∣ g x - g y := by
    have t := map_dvd φ.symm (step.gain hq hq' hn h)
    rwa [map_pow,hi,map_sub] at t
  have he (x : R) : g x = x ↔ φ x = step a q x := by
    rw [eq_comm (a:=φ x)]
    exact φ.symm_apply_eq
  simp_rw [←he]
  exact fixed z hg hs

theorem iterate_phi (φ : R →+* R) (ha : φ a = a) (hx : φ x = step a q x) (n : ℕ) :
    φ^[n] x = (step a q)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,step.iterate_map,ha,hx,Function.iterate_succ_apply]

theorem theta_zero (φ : R ≃+* R) (ha : φ a = a) (hx : φ x = step a q x)
    (j : R →+* S) [Adic (j a)] (hq : 0 < q) (hq' : j a ∣ (q:S))
    (z : ℕ → S) (hz : ∀ n, (step (j a) q)^[n] (z n) = 0)
    (h : ∀ n, j a ∣ j (φ.symm^[n] x) - z n) : j x = 0 := by
  apply adic_zero (a:=j a)
  intro n
  have hg := step.iterate_gain hq hq' n (h n)
  rw [hz,sub_zero,←step.iterate_map] at hg
  have he : (step a q)^[n] (φ.symm^[n] x) = x := by
    clear hg
    induction n with
    | zero => rfl
    | succ n ih =>
      have he (k : ℕ) (x : R) :
          φ.symm ((step a q)^[k] x) = (step a q)^[k] (φ.symm x) := by
        have h' := step.iterate_map φ.symm.toRingHom a x q k
        change _ = (step (φ.symm a) q)^[k] (φ.symm x) at h'
        rwa [show φ.symm a = a from φ.symm_apply_eq.mpr ha.symm] at h'
      have hy : step a q (φ.symm x) = x := by
        simpa only [Function.iterate_one,←hx,RingEquiv.symm_apply_apply] using
          (he 1 x).symm
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ n,
        ←he,ih,hy]
  rw [he] at hg
  exact (pow_dvd_pow _ (Nat.le_succ _)).trans hg

end BUFM.Periods.DivisionTower
end

end


-- DPeriodLog
section

/-! # Integral normalization of the iterated Lubin–Tate polynomial -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Log
open scoped Classical
universe u v
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q : ℕ} {a x y : R}

def exponent (q n : ℕ) : ℕ := (n+2)*(q-1) - 1

theorem lower (hq : 2 ≤ q) (n : ℕ) : n+1 ≤ exponent q n := by
  have h : n+2 ≤ (n+2)*(q-1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold exponent
  omega

theorem shift (hq : 2 ≤ q) (n : ℕ) : exponent q (n+1) + 1 = exponent q n + q := by
  have h := lower hq n
  unfold exponent at *
  rw [show n+1+2 = (n+2)+1 by omega,add_mul,one_mul]
  omega

theorem total (hq : 2 ≤ q) (n : ℕ) : (n+2)*q = n+3 + exponent q n := by
  have h := lower hq n
  unfold exponent at *
  have he : (n+2)*q = (n+2) + (n+2)*(q-1) := by
    conv_lhs => rw [show q = 1+(q-1) by omega,mul_add,mul_one]
  omega

def seq (a : R) (q : ℕ) (x : R) : ℕ → R
| 0 => x
| n+1 => seq a q x n + a^(exponent q n) * (seq a q x n)^q

@[simp] theorem zero (a : R) (q : ℕ) (x : R) : seq a q x 0 = x := rfl
theorem succ (a : R) (q : ℕ) (x : R) (n : ℕ) :
    seq a q x (n+1) = seq a q x n + a^exponent q n * (seq a q x n)^q := rfl

theorem normalize (a : R) (hq : 2 ≤ q) (x : R) (n : ℕ) :
    (step a q)^[n] (a^2*x) = a^(n+2) * seq a q x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,step,succ,mul_pow,←pow_mul,total hq n,
      pow_add _ (n+3),pow_succ' a (n+2)]
    ring

theorem step_dvd (a : R) (hq : 2 ≤ q) (x : R) (n : ℕ) :
    a^(n+1) ∣ seq a q x (n+1) - seq a q x n := by
  rw [succ,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow a (lower hq n)) _

theorem map (j : R →+* S) (a x : R) (q n : ℕ) :
    j (seq a q x n) = seq (j a) q (j x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ,map_add,map_mul,map_pow,map_pow,ih,succ]

theorem isometry (hq : 2 ≤ q) {k : ℕ} (h : a^k ∣ x-y) (n : ℕ) :
    a^(k+1) ∣ (seq a q x n - seq a q y n) - (x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : a^k ∣ seq a q x n - seq a q y n := by
      have he := dvd_add ((pow_dvd_pow a (Nat.le_succ k)).trans ih) h
      rwa [sub_add_cancel] at he
    have hd := mul_dvd_mul (show a ∣ a^exponent q n from
      dvd_pow_self a ((Nat.succ_pos n).trans_le (lower hq n)).ne')
      (hl.trans (sub_dvd_pow_sub_pow _ _ q))
    rw [succ,succ]
    rw [←pow_succ'] at hd
    convert dvd_add ih hd using 1
    ring

theorem scale (hq : 2 ≤ q) (φ : R →+* R) (ha : φ a = a)
    (hx : φ x = a * seq a q x 1) (n : ℕ) :
    φ (seq a q x n) = a * seq a q x (n+1) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    conv_lhs => rw [succ _ _ _ n]
    rw [succ _ _ _ (n+1),map_add,map_mul,map_pow,map_pow,ih,ha,
      mul_pow,←mul_assoc (a^_),←pow_add,←shift hq n,pow_succ']
    ring

end BUFM.Periods.DivisionTower.Log
end

end


-- DPeriodLogUnit
section

/-! # The normalized logarithm is injective and differs from its argument by a unit -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Log
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q : ℕ} {a x y : R}

def factor (a : R) (q : ℕ) (x : R) : ℕ → R
| 0 => 1
| n+1 => factor a q x n * (1 + a^exponent q n * (seq a q x n)^(q-1))

theorem factor_dvd (a : R) (hq : 2 ≤ q) (x : R) (n : ℕ) :
    a^(n+1) ∣ factor a q x (n+1) - factor a q x n := by
  rw [factor,mul_add,mul_one,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow a (lower hq n)) _) _

theorem seq_factor (a : R) (hq : 2 ≤ q) (x : R) (n : ℕ) :
    seq a q x n = x * factor a q x n := by
  induction n with
  | zero => rw [zero,factor,mul_one]
  | succ n ih =>
    rw [succ,factor,←mul_assoc,←ih,mul_add,mul_one,mul_left_comm (seq a q x n),
      ←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q)]

def Value (a : R) (q : ℕ) (x y : R) : Prop := Approx a (seq a q x) y

theorem Value.map (h : Value a q x y) (j : R →+* S) :
    Value (j a) q (j x) (j y) := by
  intro n
  rw [←Log.map]
  exact Approx.map h j rfl n

variable [Adic a]

theorem exists_value (hq : 2 ≤ q) (x : R) : ∃ y, Value a q x y := by
  exact limit a (seq a q x) fun n ↦ (pow_dvd_pow _ (Nat.le_succ _)).trans (step_dvd a hq x n)

theorem Value.associated (h : Value a q x y) (hq : 2 ≤ q) : Associated x y := by
  obtain ⟨u,hu⟩ := limit a (factor a q x) fun n ↦
    (pow_dvd_pow _ (Nat.le_succ _)).trans (factor_dvd a hq x n)
  have hv : IsUnit u := unit_of_near (a:=a) (by
    have hd := dvd_add (hu 1) (factor_dvd a hq x 0)
    rw [sub_add_sub_cancel,pow_one] at hd
    exact hd)
  refine ⟨hv.unit,Approx.unique (a:=a) (f:=seq a q x) ?_ h⟩
  intro n
  rw [seq_factor a hq x n]
  exact hu.mul x n

theorem Value.injective (hq : 2 ≤ q) {z : R} (h : Value a q x z) (h' : Value a q y z) :
    x = y := by
  apply sub_eq_zero.mp
  apply adic_zero (a:=a)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := dvd_sub (h' (n+1)) (h (n+1))
    rw [sub_sub_sub_cancel_left] at ha
    simpa using dvd_sub ha (isometry hq ih (n+1))

theorem Value.eigen (hq : 2 ≤ q) (φ : R →+* R) (ha : φ a = a)
    (hx : φ x = a * seq a q x 1) (h : Value a q x y) : φ y = a*y := by
  apply (Approx.map h φ ha).unique
  intro n
  dsimp only
  rw [scale hq φ ha hx]
  exact ((Approx.shift h 1).mul a) n

theorem Value.eigen_of_divisible (hq : 2 ≤ q) (φ : R →+* R) (ha : φ a = a)
    (hr : IsLeftRegular a) (hx : φ (a^2*x) = step a q (a^2*x))
    (h : Value a q x y) : φ y = a*y := by
  apply h.eigen hq φ ha
  apply hr.pow 2
  dsimp only
  rw [←mul_assoc,←pow_succ,
    show a^2 * φ x = φ (a^2*x) by rw [map_mul,map_pow,ha],
    hx]
  exact normalize a hq x 1

#print axioms Value.eigen_of_divisible
end BUFM.Periods.DivisionTower.Log
end

end


-- DPeriodEigen
section

/-! # Producing an eigenvector and identifying its stabilizer -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q : ℕ} {a x y : R}

theorem mod_first (a : R) (q : ℕ) (x : R) (n : ℕ) :
    a ∣ (step a q)^[n] x - x^(q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,pow_succ, pow_mul,add_sub_assoc]
    exact dvd_add (dvd_mul_right _ _) (ih.trans (sub_dvd_pow_sub_pow _ _ _))

theorem deep (hq : 2 ≤ q) (h : ∃ n : ℕ, a ∣ x^n) :
    ∃ n : ℕ, a^2 ∣ (step a q)^[n] x := by
  obtain ⟨n,hn⟩ := h
  have hl : n ≤ q^n := (Nat.lt_two_pow_self (n:=n)).le.trans
    (Nat.pow_le_pow_left hq n)
  have hd := dvd_add (mod_first a q x n) (hn.trans (pow_dvd_pow _ hl))
  rw [sub_add_cancel] at hd
  refine ⟨n+1,?_⟩
  rw [Function.iterate_succ_apply',step]
  exact dvd_add (by rw [pow_two]; exact mul_dvd_mul_left a hd)
    ((pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow _ hq))

variable [Adic a] {φ : R →+* R}

theorem eigen (hq : 2 ≤ q) (ha : φ a = a) (hr : IsLeftRegular a)
    (hx : φ x = step a q x) (h : ∃ n : ℕ, a ∣ x^n) :
    ∃ (n : ℕ) (y : R), φ y = a*y ∧ Associated (φ^[n] x) (a^2*y) ∧
      ∀ g : R →+* R, g a = a → (g y = y ↔ g (φ^[n] x) = φ^[n] x) := by
  obtain ⟨n,z,hz⟩ := deep hq h
  rw [←iterate_phi φ ha hx] at hz
  have hj : φ (a^2*z) = step a q (a^2*z) := by
    rw [←hz,←Function.iterate_succ_apply' (φ : R → R) n x,iterate_phi φ ha hx (n+1),
      iterate_phi φ ha hx n,Function.iterate_succ_apply']
  obtain ⟨y,hy⟩ := Log.exists_value (a:=a) hq z
  refine ⟨n,y,hy.eigen_of_divisible hq φ ha hr hj,?_,?_⟩
  · rw [hz]
    exact Associated.mul_left _ (hy.associated hq)
  intro g hg
  have ht := hy.map g
  rw [hg] at ht
  rw [hz,map_mul,map_pow,hg,(hr.pow 2).eq_iff]
  constructor
  · intro hv
    rw [hv] at ht
    exact Log.Value.injective hq ht hy
  intro hv
  rw [hv] at ht
  exact Approx.unique ht hy

theorem lifted_eigen {b : S} [Adic b] (hq : 2 ≤ q) (ha : φ a = a)
    (hr : IsLeftRegular a) (ψ : S ≃+* S) (hb : ψ b = b) (hd : b ∣ (q:S))
    (j : S →+* R) (hs : Function.Injective j) (hj : j b = a)
    (hφ : ∀ w, φ (j w) = j (ψ w))
    (w : S) (hw : b ∣ w^q - ψ w) (hn : ∃ n : ℕ, a ∣ (j w)^n) :
    ∃ (v : S) (n : ℕ) (y : R), b ∣ v-w ∧ ψ v = step b q v ∧
      φ y = a*y ∧ Associated (j (ψ^[n] v)) (a^2*y) ∧
      ∀ (g : R →+* R) (k : S →+* S), g a = a → k b = b →
        (∀ u, g (j u) = j (k u)) → (∀ u, k (ψ u) = ψ (k u)) →
          (g y = y ↔ b ∣ k w - w) := by
  have hq₀ : 0 < q := by omega
  obtain ⟨v,⟨hv,he⟩,hu⟩ := lift ψ hb hq₀ hd w hw
  have hx : φ (j v) = step a q (j v) := by rw [hφ,he,step.map,hj]
  have hh : ∃ n : ℕ, a ∣ (j v)^n := by
    obtain ⟨n,hn⟩ := hn
    have ht := map_dvd j hv
    rw [hj,map_sub] at ht
    exact ⟨n,by simpa using dvd_add (ht.trans (sub_dvd_pow_sub_pow _ _ n)) hn⟩
  obtain ⟨n,y,hy,hz,hg⟩ := eigen hq ha hr hx hh
  have hm : ∀ n, φ^[n] (j v) = j (ψ^[n] v) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,hφ,Function.iterate_succ_apply']
  refine ⟨v,n,y,hv,he,hy,by rwa [←hm],?_⟩
  intro g k hga hkb hgj hkψ
  have hk : ∀ n, k (ψ^[n] v) = ψ^[n] (k v) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',hkψ,ih,Function.iterate_succ_apply']
  rw [hg g hga,hm,hgj,hs.eq_iff,hk,(ψ.injective.iterate n).eq_iff]
  have ht := map_dvd k hv
  rw [hkb,map_sub] at ht
  constructor
  · intro e
    rw [e] at ht
    simpa using dvd_sub hv ht
  intro h
  apply hu
  exact ⟨by simpa using dvd_add ht h, by rw [←hkψ,he,step.map,hkb]⟩

#print axioms lifted_eigen
end BUFM.Periods.DivisionTower
end

end


-- DPeriodTiltSequence
section

/-! # Interpolating q-power reduction along the p-power tilt -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q p f e : ℕ} {a x y : R}

theorem power_gain (hq : 0 < q) (hd : a ∣ (q:R)) (h : a ∣ x-y) (m : ℕ) :
    a^(m+1) ∣ x^(q^m) - y^(q^m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hs := step.gain hq hd (Nat.succ_pos _) ih
    rw [step,step,add_sub_add_comm,←mul_sub] at hs
    rw [pow_succ q,pow_mul,pow_mul]
    have ha := mul_dvd_mul_left a ih
    rw [←pow_succ'] at ha
    exact (dvd_add_right ha).mp hs

theorem approximate (hq : 0 < q) (hd : a ∣ (q:R)) (ha : (p:R) ∣ a^e)
    (z : ℕ → R) (h : ∀ n, step a q (z (n+1)) = z n) :
    ∃ w : ℕ → R, (∀ n, a ∣ w n - z n) ∧
      (∀ n, (p:R) ∣ (w (n+1))^q - w n) ∧
      (∀ n, w n = z (n+e)^(q^e)) := by
  have hm (n k : ℕ) : (step a q)^[k] (z (n+k)) = z n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show n+(k+1) = n+k+1 from rfl,Function.iterate_succ_apply,h,ih]
  refine ⟨fun n ↦ z (n+e)^(q^e),?_,?_,fun _ ↦ rfl⟩
  · intro n
    have h₀ := mod_first a q (z (n+e)) e
    rwa [hm,dvd_sub_comm] at h₀
  intro n
  have hz : a ∣ z (n+1+e)^q - z (n+e) := by
    rw [show n+1+e = n+e+1 by omega,dvd_sub_comm]
    conv_rhs => lhs; rw [←h (n+e),step]
    rw [add_sub_cancel_right]
    exact dvd_mul_right _ _
  rw [←pow_mul,mul_comm,pow_mul]
  exact ha.trans ((pow_dvd_pow a (Nat.le_succ _)).trans (power_gain hq hd hz e))

theorem interpolate (hp : 0 < f) (w : ℕ → S) (hw : ∀ n, (w (n+1))^(p^f) = w n) :
    ∃ z : ℕ → S, (∀ n, z (n+1)^p = z n) ∧
      (∀ n, z (f*n) = w n) ∧ (∀ n, z n = w n ^ (p^(n*(f-1)))) := by
  have hi (k n : ℕ) : w (n+k) ^ ((p^f)^k) = w n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n+(k+1) = n+k+1 from rfl,pow_succ' (p^f),pow_mul,hw,ih]
  refine ⟨fun n ↦ w n ^ (p^(n*(f-1))),?_,?_,fun _ ↦ rfl⟩
  · intro n
    rw [←pow_mul,←pow_succ,show (n+1)*(f-1)+1=f+n*(f-1) by rw [add_mul]; omega,
      pow_add,pow_mul,hw]
  · intro n
    have ht := hi (n*(f-1)) n
    rw [←pow_mul,←mul_assoc] at ht
    rw [show n+n*(f-1) = f*n by
      conv_rhs => rw [←Nat.sub_add_cancel hp,add_mul]
      rw [mul_comm (f-1),Nat.succ_mul,zero_mul,zero_add,add_comm]] at ht
    exact ht

end BUFM.Periods.DivisionTower
end

end


-- DPeriodPartition
section



/-! # Idempotents detected by the closed points of an adically complete ring -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000
variable {R : Type u} [CommRing R] {a x : R} {f : ℕ}

/-- In an adically complete ring every homomorphism onto a field kills the parameter. -/
theorem closed_zero (a : R) [Adic a] {E : Type v} [Field E] (j : R →+* E)
    (hs : Function.Surjective j) : j a = 0 := by
  by_contra hn
  obtain ⟨y,hy⟩ := hs (j a)⁻¹
  have hh : IsUnit (1-a*y) := unit_of_near (a:=a) (by
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact dvd_mul_right _ _)
  have hu := hh.map j
  rw [map_sub,map_mul,map_one,hy,mul_inv_cancel₀ hn,sub_self] at hu
  exact hu.ne_zero rfl

theorem idem_zero (h : IsIdempotentElem x)
    (hc : ∀ (E : Type u) [Field E] (j : R →+* E), Function.Surjective j → j x = 0) :
    x = 0 := by
  have hu : IsUnit (1-x) := by
    by_contra hn
    obtain ⟨m,hm,hx⟩ := exists_max_ideal_of_mem_nonunits (a:=1-x) hn
    letI := Ideal.Quotient.field m
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [map_sub,map_one,hc _ _ Ideal.Quotient.mk_surjective,sub_zero] at he
    exact one_ne_zero he
  exact hu.mul_right_eq_zero.mp (by rw [sub_mul,one_mul,show x*x=x from h,sub_self])

structure Partition (d : ℕ → R) (f : ℕ) : Prop where
  idem : ∀ i, IsIdempotentElem (d i)
  orthogonal : ∀ i < f, ∀ j < f, i ≠ j → d i * d j = 0
  full : ∑ i ∈ Finset.range f, d i = 1

theorem partition {d : ℕ → R} (hd : ∀ i, IsIdempotentElem (d i))
    (hc : ∀ (E : Type u) [Field E] (j : R →+* E), Function.Surjective j →
       ∃ k < f, ∀ i < f, j (d i) = if i = k then 1 else 0) : Partition d f := by
  have ho (i : ℕ) (hi : i < f) (m : ℕ) (hm : m < f) (h : i ≠ m) : d i*d m=0 := by
    apply idem_zero
    · change d i*d m*(d i*d m)=d i*d m
      rw [mul_mul_mul_comm,show d i*d i=d i from hd i,show d m*d m=d m from hd m]
    intro E _ j hj
    obtain ⟨k,hk,he⟩ := hc E j hj
    rw [map_mul,he i hi,he m hm]
    split_ifs with h₁ h₂ <;> simp_all only [one_mul,mul_zero,zero_mul] <;> omega
  refine ⟨hd,ho,?_⟩
  let y := ∑ i ∈ Finset.range f, d i
  have he : y*y=y := by
    unfold y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
    · exact hd i
    · exact fun m hm h ↦ ho i (Finset.mem_range.mp hi) m (Finset.mem_range.mp hm) h.symm
  apply Eq.symm
  apply sub_eq_zero.mp
  apply idem_zero
  · change (1-y)*(1-y)=1-y
    rw [sub_mul,mul_sub y,he,mul_one,sub_self,sub_zero,one_mul]
  intro E _ j hj
  obtain ⟨k,hk,h⟩ := hc E j hj
  rw [map_sub,map_one,map_sum,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · rw [h k hk,if_pos rfl,sub_self]
  · exact fun m hm h' ↦ (h m (Finset.mem_range.mp hm)).trans (if_neg h')

end BUFM.Periods.DivisionTower
end

end


-- DPeriodOrbit
section


/-! # Product over the residue labels -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {f : ℕ}
    {d : ℕ → R} {x y a : R}

def patch (d y : R) : R := 1-d+d*y

theorem patch_map (j : R →+* S) (d y : R) : j (patch d y) = patch (j d) (j y) := by
  rw [patch,map_add,map_sub,map_mul,map_one,patch]

theorem patch_mul {d : R} (h : IsIdempotentElem d) (x y : R) :
    patch d (x*y) = patch d x * patch d y := by
  have he : d*d=d := h
  unfold patch
  linear_combination -(1-x)*(1-y)*he

theorem patch_unit {d : R} (h : IsIdempotentElem d) (u : IsUnit x) :
    IsUnit (patch d x) := by
  obtain ⟨v,rfl⟩ := u
  apply isUnit_of_mul_eq_one _ (patch d (v⁻¹).val)
  rw [←patch_mul h,Units.mul_inv,patch,mul_one,sub_add_cancel]

theorem patch_complement {d : R} (h : IsIdempotentElem d) (x : R) :
    patch d x * (d+(1-d)*x) = x := by
  have he : d*d=d := h
  unfold patch
  linear_combination -(1-x)*(1-x)*he

def assemble (d y : ℕ → R) (f : ℕ) : R :=
  ∏ i ∈ Finset.range f, patch (d i) (y i)

theorem Partition.atIndex (h : Partition d f) (y : ℕ → R) (i : ℕ) (hi : i < f) :
    d i * assemble d y f = d i * y i := by
  have he : d i * patch (d i) (y i) = d i * y i := by
    rw [patch,mul_add,mul_sub,mul_one,←mul_assoc,show d i*d i=d i from h.idem i,
      sub_self,zero_add]
  have hs : ∀ s : Finset ℕ, (∀ j ∈ s, j < f ∧ i ≠ j) →
      d i * ∏ j ∈ s, patch (d j) (y j) = d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      intro H
      obtain ⟨hj₁,hj₂⟩ := H j (Finset.mem_insert_self _ _)
      have hk : d i * patch (d j) (y j) = d i := by
        rw [patch,mul_add,mul_sub,mul_one,←mul_assoc,h.orthogonal i hi j hj₁ hj₂,
          sub_zero,zero_mul,add_zero]
      rw [Finset.prod_insert hj,←mul_assoc,hk]
      exact ih fun k hk ↦ H k (Finset.mem_insert_of_mem hk)
  unfold assemble
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi),mul_comm (patch _ _),
    ←mul_assoc,hs _ (by
      intro j hj
      exact ⟨Finset.mem_range.mp (Finset.mem_of_mem_erase hj),(Finset.ne_of_mem_erase hj).symm⟩),he]

theorem Partition.ext (h : Partition d f) (he : ∀ i < f, d i*x = d i*y) : x=y := by
  have hk : (∑ i ∈ Finset.range f,d i)*x = (∑ i ∈ Finset.range f,d i)*y := by
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ he i (Finset.mem_range.mp hi)
  rwa [h.full,one_mul,one_mul] at hk

theorem Partition.equal (h : Partition d f) (x : R) :
    assemble d (fun _ ↦ x) f = x :=
  h.ext (h.atIndex _)

end BUFM.Periods.DivisionTower
end

end


-- DPeriodAdvance
section

/-! # Cyclic passage between the relative and absolute Frobenius equations -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {f : ℕ}
    {d : ℕ → R} {x y a b : R}

theorem Partition.map (h : Partition d f) (j : R →+* S) :
    Partition (fun i ↦ j (d i)) f := by
  refine ⟨fun i ↦ ?_,fun i hi k hk h' ↦ ?_,?_⟩
  · change j (d i)*j (d i)=j (d i)
    rw [←map_mul,show d i*d i=d i from h.idem i]
  · rw [←map_mul,h.orthogonal i hi k hk h',map_zero]
  · rw [←map_sum,h.full,map_one]

theorem assemble_map (d y : ℕ → R) (f : ℕ) (j : R →+* S) :
    j (assemble d y f) = assemble (fun i ↦ j (d i)) (fun i ↦ j (y i)) f := by
  simp only [assemble,map_prod,patch_map]

theorem assemble_unit (hd : Partition d f) (y : ℕ → R) (hy : ∀ i, IsUnit (y i)) :
    IsUnit (assemble d y f) := by
  exact IsUnit.prod_iff.mpr fun i _ ↦ patch_unit (hd.idem i) (hy i)

theorem assemble_eq (hd : Partition d f) {y z : ℕ → R}
    (h : ∀ i < f, d i * y i = d i * z i) :
    assemble d y f = assemble d z f := by
  apply hd.ext
  intro i hi
  rw [hd.atIndex _ i hi,hd.atIndex _ i hi,h _ hi]

theorem assemble_eigen (hd : Partition d f) (j : R →+* R)
    (hj : ∀ i, j (d i)=d i) (y : ℕ → R) (h : ∀ i < f, d i * j (y i) = d i * (a * y i)) :
    j (assemble d y f) = a * assemble d y f := by
  rw [assemble_map,funext hj]
  apply hd.ext
  intro i hi
  rw [hd.atIndex _ i hi,h i hi,mul_left_comm (d i) a (y i),mul_left_comm (d i) a (assemble d y f),hd.atIndex _ i hi]

theorem advance {d y : ℕ → R} (hd : Partition d f) (hf : 0 < f) (j : R →+* R)
    (hs : ∀ i, j (d i)=d (i+1)) (hy : ∀ i, j (y i)=y (i+1))
    (hr : d f=d 0) (he : y f = a*y 0) :
    j (assemble d y f) = patch (d 0) a * assemble d y f := by
  let P := fun i ↦ patch (d i) (y i)
  have ej : ∀ i, j (P i) = P (i+1) := by intro i; unfold P; rw [patch_map,hs,hy]
  have ef : P f = patch (d 0) a * P 0 := by
    unfold P
    rw [hr,he,patch_mul (hd.idem 0)]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  change j (∏ i ∈ Finset.range (n+1), P i) = patch (d 0) a * ∏ i ∈ Finset.range (n+1), P i
  rw [map_prod,Finset.prod_range_succ,Finset.prod_range_succ',ej,ef]
  simp only [ej]
  ac_rfl

end BUFM.Periods.DivisionTower
end

end


-- DPeriodAverage
section




/-! # The average of a ratio of Teichmüller representatives -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000
variable {R : Type u} [CommRing R] {m f p : ℕ}
    {x y d w : R} {S : Type v} [CommRing S]

structure Average (x : R) (m : ℕ) (d : R) : Prop where
  inv : IsUnit (m:R)
  root : x^m=1
  value : d*m=∑ i ∈ Finset.range m, x^i

theorem average (h : IsUnit (m:R)) (hx : x^m=1) : ∃ d, Average x m d := by
  obtain ⟨u,hu⟩ := h
  exact ⟨(∑ i ∈ Finset.range m, x^i) * (u⁻¹).val,⟨⟨u,hu⟩,hx,by rw [←hu,mul_assoc,Units.inv_mul,mul_one]⟩⟩

namespace Average
variable (h : Average x m d)
include h

theorem onRatio : d*x = d := by
  apply h.inv.mul_right_cancel
  rw [mul_right_comm,h.value]
  exact sub_eq_zero.mp (by simpa only [mul_sub,mul_one,h.root,sub_self] using geom_sum_mul x m)

theorem onPower (n : ℕ) : d*x^n=d := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,←mul_assoc,ih,h.onRatio]

theorem idem : IsIdempotentElem d := by
  change d*d=d
  apply h.inv.mul_right_cancel
  rw [mul_assoc,h.value,Finset.mul_sum]
  conv_rhs => rw [←h.value]
  simp only [h.onPower,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

theorem unique {d' : R} (h' : Average x m d') : d=d' :=
  h.inv.mul_right_cancel (h.value.trans h'.value.symm)

theorem map (j : R →+* S) : Average (j x) m (j d) := by
  refine ⟨by simpa only [map_natCast] using h.inv.map j,by rw [←map_pow,h.root,map_one],?_⟩
  simpa only [map_mul,map_natCast,map_sum,map_pow] using congrArg j h.value

theorem test (j : R →+* S) (he : j x=1) : j d=1 := by
  have k := h.map j
  apply k.inv.mul_right_cancel
  rw [k.value,he,one_mul]
  simp

theorem fixed (j : R →+* R) (he : j x=x) : j d=d :=
  (show Average x m (j d) from he ▸ h.map j).unique h

theorem detect {E : Type v} [Field E] (j : R →+* E) (he : j x≠1) : j d=0 :=
  (mul_eq_zero.mp (show j d*(j x-1)=0 by rw [mul_sub,(h.map j).onRatio,mul_one,sub_self])).resolve_right
    (sub_ne_zero.mpr he)

end Average

variable [Fact p.Prime]

theorem unit_order (R : Type u) [CommRing R] [Adic (p:R)] (hf : 0 < f) :
    IsUnit ((p^f-1:ℕ):R) := by
  have hp := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one,←neg_sub]
  apply IsUnit.neg
  exact unit_of_near (a:=(p:R)) (by
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact dvd_pow_self _ hf.ne')

theorem index_inj {F : Type w} [Field F] {z : F} (hz : IsPrimitiveRoot z (p^f-1))
    {i j : ℕ} (hi : i < f) (hj : j < f) (he : z^(p^i) = z^(p^j)) : i=j := by
  have h₀ := Fact.out (p:=p.Prime)
  have hlt (k : ℕ) (hk : k < f) : p^k-1 < p^f-1 := by
    have h := Nat.pow_lt_pow_right h₀.one_lt hk
    have h₁ := pow_pos h₀.pos k
    omega
  have e : p ^ i - 1 = p ^ j - 1 := by
    apply hz.pow_inj (hlt i hi) (hlt j hj)
    apply mul_right_cancel₀ (hz.ne_zero (by have := hlt i hi; omega))
    rw [←pow_succ,←pow_succ,Nat.sub_add_cancel (Nat.one_le_pow _ _ h₀.pos),
      Nat.sub_add_cancel (Nat.one_le_pow _ _ h₀.pos),he]
  rcases lt_trichotomy i j with h|h|h
  · have h' := Nat.pow_lt_pow_right h₀.one_lt h
    have h₁ := pow_pos h₀.pos i
    omega
  · exact h
  · have h' := Nat.pow_lt_pow_right h₀.one_lt h
    have h₁ := pow_pos h₀.pos j
    omega

end BUFM.Periods.DivisionTower
end

end


-- DPeriodMarker
section

/-! # A complete decomposition from a primitive residue root -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000
variable {R : Type u} [CommRing R] {f p : ℕ}
    {x y d w : R} {S : Type v} [CommRing S]
    [Fact p.Prime] {F : Type w} [Field F] [CharP F p] [Finite F]

theorem marker (h : Average x (p^f-1) d) (φ : ℕ → R →+* R)
    (hy : IsUnit y) (hw : ∀ i, φ i x * y = w^(p^i)) {z : F}
    (hz : IsPrimitiveRoot z (p^f-1)) (hf : f = Nat.log p (Nat.card F))
    (hc : ∀ (E : Type u) [Field E] (j : R →+* E), Function.Surjective j →
      ∃ (s t : F →+* E), j y = s z ∧ j w = t z) :
    Partition (fun i ↦ φ i d) f := by
  refine partition (fun i ↦ (h.map (φ i)).idem) ?_
  intro E _ j hj
  obtain ⟨s,t,hs,ht⟩ := hc E j hj
  obtain ⟨k,hk⟩ := CoefficientLabels.residue_exponent (p:=p) t s
  refine ⟨k.val,hf.symm ▸ k.isLt,fun i hi ↦ ?_⟩
  have he : j (φ i x) = 1 ↔ i = k.val := by
    have hr : j (φ i x) * j y = (t z)^(p^i) := by rw [←map_mul,hw,map_pow,ht]
    rw [←(hy.map j).mul_left_inj,hr,one_mul,hs,hk,←map_pow,←map_pow,t.injective.eq_iff]
    exact ⟨index_inj hz hi (hf.symm ▸ k.isLt),by rintro rfl; rfl⟩
  split_ifs with h'
  · exact (h.map (φ i)).test _ (he.mpr h')
  · exact (h.map (φ i)).detect _ (mt he.mp h')

end BUFM.Periods.DivisionTower
end

end


-- DPeriodUnitLift
section


/-! # Successive correction of a principal unit by an additive Frobenius difference -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 185000
variable {R : Type u} [CommRing R] {a x u : R}

def AdditiveSurj (φ : R →+* R) (a : R) := ∀ x, ∃ y, a ∣ φ y-y-x

theorem correct (φ : R →+* R) (ha : φ a = a) (h : AdditiveSurj φ a)
    (hu : a ∣ u-1) (n : ℕ) (hx : a^n ∣ φ x-u*x) :
    ∃ y, a^n ∣ y-x ∧ a^(n+1) ∣ φ y-u*y := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨t,ht⟩ := h (-z)
  refine ⟨x+a^n*t,by rw [add_sub_cancel_left];exact dvd_mul_right _ _,?_⟩
  rw [map_add,map_mul,map_pow,ha,pow_succ]
  have he : φ x+a^n*φ t-u*(x+a^n*t) = a^n * (φ t - t - -z - (u-1)*t) := by
    linear_combination hz
  rw [he]
  exact mul_dvd_mul_left _ (dvd_sub ht (dvd_mul_of_dvd_left hu _))

theorem principal_unit [Adic a] (φ : R →+* R) (ha : φ a = a)
    (h : AdditiveSurj φ a) (hu : a ∣ u-1) : ∃ x, IsUnit x ∧ φ x=u*x := by
  let X := fun n : ℕ ↦ {x : R // a^(n+1) ∣ φ x-u*x}
  let f : ∀ n : ℕ, X n := fun n ↦ Nat.rec (motive:=X)
    ⟨1,by rw [pow_one,map_one,mul_one,←neg_sub u 1,dvd_neg];exact hu⟩
    (fun i t ↦ ⟨_,(correct φ ha h hu (i+1) t.property).choose_spec.2⟩) n
  have hs (n : ℕ) : a^(n+1) ∣ (f (n+1)).val - (f n).val :=
    (correct φ ha h hu (n+1) (f n).property).choose_spec.1
  obtain ⟨x,hx⟩ := limit a (fun n ↦ (f n).val) fun n ↦ (pow_dvd_pow _ (Nat.le_succ n)).trans (hs n)
  refine ⟨x,unit_of_near (a:=a) ?_,sub_eq_zero.mp ?_⟩
  · have ht := dvd_add (hx 1) (hs 0)
    simp only [zero_add,sub_add_sub_cancel,pow_one] at ht
    exact ht
  · apply adic_zero (a:=a)
    intro n
    have ht := (hx.map φ ha) n
    have ht' := (hx.mul u) n
    have hc : a^n ∣ φ (f n).val-u*(f n).val :=
      (pow_dvd_pow _ (Nat.le_succ n)).trans (f n).property
    have hz := dvd_sub (dvd_add ht hc) ht'
    rwa [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hz

end BUFM.Periods.DivisionTower
end

end
