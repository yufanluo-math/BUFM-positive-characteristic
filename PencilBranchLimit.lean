import PencilBranchFamily

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

variable {A : Type u} [CommRing A] [Algebra R A]
    {S : Type w} [Finite S]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra K A] [IsScalarTower K R A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

theorem expansion_line (n : ℕ) : Expansion (line n) (parameter n) := by
  have h := (Expansion.const 1).sub (Expansion.id.pow n)
  rw [map_one] at h
  exact h

def Family.of_route [Module.Finite R A] (q : K[X]) [IsLocalization.Away q R]
    {Y : Type v} {c d : ℂ → S → Y}
    (j : Y → A →+* ℂ) (hj : Injective j)
    (hb : ∀ y a, j y (algebraMap K A a) = β a)
    (hp : Charts c d (fun t f => ∀ x, j (f x) (coord K R A) = t))
    (hi : Charts c d (fun _ u => Injective u))
    (hσ : σ ^ n = 1)
    (hr : ∀ x, Regular (fun t => j (route n σ c d x t))) : Family K R A β σ n := by
  have ht := route_proj (n:=n) (σ:=σ) (p:=fun y => j y (coord K R A)) hp
  refine ⟨fun x => evaluate (hr x),?_,?_,?_,?_⟩
  · intro x y h
    letI := Module.Finite.finiteType (R:=R) A
    have he := evaluate_equal R (hr x) (hr y) (by
      filter_upwards [ht] with t et
      exact over_eq (R:=R) q (fun a => (hb _ a).trans (hb _ a).symm)
        ((et x).trans (et y).symm)) h
    obtain ⟨t,hu,h'⟩ := (he.and (route_inj (n:=n) (σ:=σ) hi)).exists
    exact h' (hj hu)
  · intro x a
    exact ((evaluate_value (hr x) _).iff (Expansion.const (β a))).mpr
      (Eventually.of_forall fun _ => hb _ a)
  · intro x
    exact ((evaluate_value (hr x) _).iff (expansion_line n)).mpr (ht.mono fun _ h => h x)
  · intro x a
    have h := evaluate_spin (hr x) (hr (σ x)) (root n) (by
      filter_upwards [self_mem_nhdsWithin] with t h
      exact congrArg j (route_turn hσ h x))
    exact DFunLike.congr_fun h.symm a


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

variable {A : Type u} [CommRing A] [Algebra R A]
    {S : Type w} [Finite S]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra K A] [IsScalarTower K R A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

variable (b : Family K R A β σ n) {τ : ℂ →+* ℂ} {γ : Equiv.Perm S}
    (hγ : ∀ x a, b.val (γ x) a = conjugate τ (b.val x a))

omit [NeZero n] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A] [Finite S] in
theorem Family.loop_pow (k : ℕ) (x : S) (a : A) :
    b.val ((σ^k) x) a = spin ((root n)^k) (b.val x a) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,spin_one];rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,b.loop,ih,spin_mul]

include hγ in
omit [NeZero n] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A] [Finite S] in
theorem Family.twist_loop {k : ℕ} (hk : τ (root n).val = (root n).val ^ k) (x : S) :
    γ (σ x) = (σ^k) (γ x) := by
  apply b.inj
  ext a
  have e : Units.map τ.toMonoidHom (root n) = (root n)^k := by
    ext
    rw [Units.val_pow_eq_pow_val]
    exact hk
  rw [hγ,b.loop,conjugate_spin,e,b.loop_pow,hγ]

include hγ in
omit [NeZero n] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A] [Finite S] in
theorem Family.natural {B : Type u} [CommRing B] [Algebra R B] [Algebra K B]
    {T : Type w} {ω : Equiv.Perm T} (b' : Family K R B β ω n)
    {γ' : Equiv.Perm T}
    (hγ' : ∀ x a, b'.val (γ' x) a = conjugate τ (b'.val x a))
    (p : S → T) (q : B →+* A) (hq : ∀ x a, b'.val (p x) a = b.val x (q a))
    (x : S) : p (γ x) = γ' (p x) := by
  apply b'.inj
  ext a
  rw [hγ',hq,hq,hγ]


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

variable {A : Type u} [CommRing A] [Algebra R A]
    {S : Type w} [Finite S]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra K A] [IsScalarTower K R A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

abbrev high := (Ultrafilter.of (atTop : Filter ℕ)).toFilter

def degree (j : ℕ) := j.factorial

instance positive (j : ℕ) : NeZero (degree j) := ⟨Nat.factorial_ne_zero _⟩

theorem eventually_divisible (n : ℕ) [NeZero n] : ∀ᶠ j in high, n ∣ degree j :=
  ((eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)).mono
    fun _ hj => Nat.dvd_factorial (NeZero.pos n) hj

theorem eventually_one (σ : Equiv.Perm S) : ∀ᶠ j in high, σ ^ degree j = 1 := by
  letI := NeZero.of_pos (orderOf_pos σ)
  filter_upwards [eventually_divisible (orderOf σ)] with j hj
  exact orderOf_dvd_iff_pow_eq_one.mp hj

theorem exists_power (τ : ℂ →+* ℂ) (n : ℕ) [NeZero n] :
    ∃ i : ℕ, τ (root n).val = (root n).val ^ i := by
  have h : (τ (root n).val)^n = 1 := by rw [←map_pow,root_pow,map_one]
  obtain ⟨i,_,hi⟩ := primitive.eq_pow_of_pow_eq_one h
  exact ⟨i,hi.symm⟩

theorem lesser_power {m k : ℕ} [NeZero m] (hd : m ∣ n) {τ : ℂ →+* ℂ}
    (he : τ (root n).val = (root n).val ^ k) :
    τ (root m).val = (root m).val ^ k := by
  have hp : (root m).val ^ n = 1 := by
    obtain ⟨c,rfl⟩ := hd
    rw [pow_mul,root_pow,one_pow]
  obtain ⟨i,_,hi⟩ := primitive.eq_pow_of_pow_eq_one hp
  rw [←hi,map_pow,he,←pow_mul,←pow_mul,mul_comm]

theorem same_power {M : Type*} [Monoid M] {x : M} (he : x ^ n = 1) {i k : ℕ}
    (h : (root n).val ^ i = (root n).val ^ k) : x ^ i = x ^ k := by
  rw [pow_eq_pow_mod i root_pow,pow_eq_pow_mod k root_pow] at h
  have hp := primitive.pow_inj (Nat.mod_lt _ (NeZero.pos n)) (Nat.mod_lt _ (NeZero.pos n)) h
  rw [pow_eq_pow_mod _ he,pow_eq_pow_mod k he,hp]


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

variable {A : Type u} [CommRing A] [Algebra R A]
    {S : Type w} [Finite S]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra K A] [IsScalarTower K R A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

variable (b : ∀ j : ℕ, σ ^ degree j = 1 → Family K R A β σ (degree j))
    (τ : ℂ →+* ℂ)

def Lifts (γ : Equiv.Perm S) : Prop :=
  ∀ᶠ j in high, ∃ h : σ ^ degree j = 1,
    ∀ x a, (b j h).val (γ x) a = conjugate τ ((b j h).val x a)

theorem exists_lift [Module.Finite R A] [Algebra R Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic R Ω] [FaithfulSMul R Ω]
    (e : S ≃ (A →ₐ[R] Ω)) (d : K[X]) [IsLocalization.Away d R]
    (hτ : ∀ a, τ (β a) = β a) :
    ∃ γ : Equiv.Perm S, Lifts b τ γ := by
  unfold Lifts high
  apply Ultrafilter.eventually_exists_iff.mp
  filter_upwards [eventually_one σ] with j hj
  obtain ⟨γ,hγ⟩ := (b j hj).twist e d τ hτ
  exact ⟨γ,hj,hγ⟩

omit [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A] [Finite S] in
theorem Lifts.action {γ : Equiv.Perm S} (hγ : Lifts b τ γ)
    {k : ℕ} (hσ : σ ^ n = 1) (hk : τ (root n).val = (root n).val ^ k) (x : S) :
    γ (σ x) = (σ ^ k) (γ x) := by
  obtain ⟨j,⟨h,he⟩,hd⟩ := (Filter.Eventually.and hγ (eventually_divisible n)).exists
  obtain ⟨i,hi⟩ := exists_power τ (degree j)
  have ht := (b j h).twist_loop he hi x
  rw [same_power hσ ((lesser_power hd hi).symm.trans hk)] at ht
  exact ht

omit [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A] [Finite S] in
theorem Lifts.natural {γ : Equiv.Perm S} (hγ : Lifts b τ γ)
    {B : Type u} [CommRing B] [Algebra R B] [Algebra K B]
    {T : Type w} {ω : Equiv.Perm T}
    (b' : ∀ j : ℕ, ω ^ degree j = 1 → Family K R B β ω (degree j))
    {γ' : Equiv.Perm T} (hγ' : Lifts b' τ γ')
    (p : S → T) (q : B →+* A)
    (hq : ∀ j h h' x a, (b' j h').val (p x) a = (b j h).val x (q a))
    (x : S) : p (γ x) = γ' (p x) := by
  obtain ⟨j,⟨h,he⟩,⟨h',he'⟩⟩ := (Filter.Eventually.and hγ hγ').exists
  exact (b j h).natural he (b' j h') he' p q (hq j h h') x


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.exists_lift
#print axioms BUFM.PoleProof.Branch.Lifts.action
#print axioms BUFM.PoleProof.Branch.Lifts.natural
