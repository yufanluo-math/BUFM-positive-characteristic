import PencilHorizonSeries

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
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] {β : K →+* ℂ}
    (B : Atlas σ p U V) (h : Bounds β R A p m)

variable (hm : 1 < m)

variable [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]

variable [Finite S] {τ δ : ℂ →+* ℂ} {γ ρ : Equiv.Perm S}

def Acts (τ : ℂ →+* ℂ) (γ : Equiv.Perm S) : Prop :=
  ∀ k : ℕ, [NeZero k] → ∀ e : turn σ ^ (m*k) = 1, ∀ x a,
    value B h hm e (γ x) a = conjugate τ (value B h hm e x a)

omit [Finite S] [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R] in
theorem acts_iff (e : turn σ ^ (m*k) = 1) :
    Acts B h hm τ γ ↔ ∀ x a, value B h hm e (γ x) a =
      conjugate τ (value B h hm e x a) := by
  constructor
  · exact fun t => t k e
  · intro hc l hl el x a
    have he : ∀ u : ℕ, [NeZero u] → ∀ t : turn σ ^ (m*u) = 1, u = k*l →
        value B h hm t (γ x) a = conjugate τ (value B h hm t x a) := by
      rintro u _ t rfl
      rw [value_refine B h hm e l t,value_refine B h hm e l t,hc,subst_conjugate]
    have hu : turn σ ^ (m*(l*k)) = 1 := by rw [←mul_assoc,pow_mul,el,one_pow]
    have h' := he (l*k) hu (mul_comm _ _)
    rw [value_refine B h hm el k hu,value_refine B h hm el k hu,←subst_conjugate] at h'
    exact (substPower k).injective h'

theorem indices (σ : ZMod m → Equiv.Perm S) :
    ∀ᶠ j in high, turn σ ^ (m*degree j) = 1 := by
  filter_upwards [eventually_one (turn σ)] with j h
  rw [mul_comm,pow_mul,h,one_pow]

variable {Ω : Type*} [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
    (e : S ≃ (A →ₐ[R] Ω))

include e in
theorem exists_acts (hτ : ∀ c, τ (β c) = β c) :
    ∃ γ, Acts B h hm τ γ := by
  obtain ⟨j,hj⟩ := (indices σ).exists
  let b := value B h hm hj
  have hb : Injective b := value_inj B h hm hj
  have hh (x : S) : ∃! y, b y = (conjugate τ).comp (b x) := by
    let g := (conjugate τ).comp (b x)
    let r := g.comp (algebraMap R A)
    have hx : g (coord K R A) = (embed X ^ degree j)⁻¹ := by
      unfold g b
      rw [RingHom.comp_apply,value_point,map_inv₀,map_pow,conjugate_X]
    have hc (c : K) : g (algebraMap K A c) = scalar (β c) := by
      unfold g b
      rw [RingHom.comp_apply,value_const,conjugate_scalar,hτ]
    have hi : Injective r := point_injective (m:=m) (β:=β) r
      (fun a => by rw [RingHom.comp_apply,←IsScalarTower.algebraMap_apply,hc]) hx
    exact exhaustive e r hi b hb (fun y =>
      over_eq (R:=R) ((Polynomial.X:K[X])^m-1)
        (fun a => (value_const B h hm hj y a).trans (hc a).symm)
        ((value_point B h hm hj y).trans hx.symm)) g (fun _ => rfl)
  choose γ hγ using fun x => (hh x).exists
  have hi : Injective γ := by
    intro x y h
    apply hb
    ext a
    apply (conjugate τ).injective
    exact DFunLike.congr_fun ((hγ x).symm.trans ((congrArg b h).trans (hγ y))) a
  exact ⟨Equiv.ofBijective γ ⟨hi,Finite.surjective_of_injective hi⟩,
    (acts_iff B h hm hj).mpr (fun x a => DFunLike.congr_fun (hγ x) a)⟩


end Horizon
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
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] {β : K →+* ℂ}
    (B : Atlas σ p U V) (h : Bounds β R A p m)

variable (hm : 1 < m)

variable [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]

variable [Finite S] {τ δ : ℂ →+* ℂ} {γ ρ : Equiv.Perm S}

variable {Ω : Type*} [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
    (e : S ≃ (A →ₐ[R] Ω)) {C' : Type*} [Field C'] [IsAlgClosed C']
    (θ : C' →+* ℂ) (i : K →+* C') (hi : ∀ c, θ (i c) = β c)

omit [Finite S] [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R] in
theorem Acts.one : Acts B h hm (RingHom.id ℂ) 1 := by
  intro k _ hk x a
  rw [conjugate_one]
  rfl

omit [Finite S] [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R] in
theorem Acts.mul (hγ : Acts B h hm τ γ) (hρ : Acts B h hm δ ρ) :
    Acts B h hm (τ.comp δ) (γ*ρ) := by
  intro k _ hk x a
  rw [Equiv.Perm.mul_apply,hγ,hρ,conjugate_comp]
  rfl

include e hi in
theorem finite_control (hk : turn σ ^ (m*k) = 1) (x : S) (a : A) :
    ∃ I : Set C', I.Finite ∧ ∀ τ δ : ℂ →+* ℂ, (∀ c, τ (β c) = β c) →
    (∀ c, δ (β c) = β c) → ∀ γ ρ, Acts B h hm τ γ → Acts B h hm δ ρ →
      (∀ c ∈ I, τ (θ c) = δ (θ c)) →
      value B h hm hk (γ x) a = value B h hm hk (ρ x) a := by
  let T := {φ : ℂ →+* ℂ | ∀ c, φ (β c) = β c}
  have hT (φ : ℂ →+* ℂ) (h : ∀ c, φ (θ c) = θ c) : φ ∈ T := by
    intro c
    rw [←hi,h]
  have hq : ((fun φ => conjugate φ (value B h hm hk x a)) '' T).Finite := by
    apply (finite_range (fun y => value B h hm hk y a)).subset
    rintro _ ⟨φ,hφ,rfl⟩
    obtain ⟨r,hr⟩ := exists_acts B h hm e hφ
    exact ⟨r x,hr k hk x a⟩
  obtain ⟨I,hI,hc⟩ := support θ _ T hT hq
  exact ⟨I,hI,fun τ δ ht hd γ ρ hγ hρ hh =>
    (hγ k hk x a).trans ((hc _ ht _ hd hh).trans (hρ k hk x a).symm)⟩

include e hi in
theorem Acts.agree (ht : ∀ c, τ (β c) = β c) (hd : ∀ c, δ (β c) = β c)
    (hγ : Acts B h hm τ γ) (hρ : Acts B h hm δ ρ) (hh : ∀ c, τ (θ c) = δ (θ c)) :
    γ = ρ := by
  obtain ⟨j,hj⟩ := (indices σ).exists
  ext x
  apply value_inj B h hm hj
  ext a
  obtain ⟨_,_,hc⟩ := finite_control B h hm e θ i hi hj x a
  exact hc τ δ ht hd γ ρ hγ hρ (fun c _ => hh c)

include e hi in
theorem locally {G : Type*} [TopologicalSpace G]
    (τ : G → ℂ →+* ℂ) (ht : ∀ g c, τ g (β c) = β c)
    (hl : ∀ c, IsLocallyConstant (fun g => τ g (θ c)))
    (γ : G → Equiv.Perm S) (hγ : ∀ g, Acts B h hm (τ g) (γ g))
    (x : S) : IsLocallyConstant (fun g => γ g x) := by
  obtain ⟨j,hj⟩ := (indices σ).exists
  let f := value B h hm hj
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have he (a : A) : ∀ᶠ u in 𝓝 g, f (γ u x) a = f (γ g x) a := by
    obtain ⟨I,hI,hc⟩ := finite_control B h hm e θ i hi hj x a
    have hh : ∀ᶠ u in 𝓝 g, ∀ c ∈ I, τ u (θ c) = τ g (θ c) :=
      (eventually_all_finite hI).mpr fun c _ => (hl c).eventually_eq g
    exact hh.mono fun u hu => hc _ _ (ht u) (ht g) _ _ (hγ u) (hγ g) hu
  have hz : ∀ᶠ u in 𝓝 g, ∀ y, γ u x = y → y = γ g x := by
    apply eventually_all.mpr
    intro y
    by_cases hy : y = γ g x
    · exact Eventually.of_forall fun _ _ => hy
    have hh : ∃ a, f y a ≠ f (γ g x) a := by
      by_contra! hq
      exact hy (value_inj B h hm hj (RingHom.ext hq))
    obtain ⟨a,ha⟩ := hh
    filter_upwards [he a] with u hu
    exact fun e => (ha (e ▸ hu)).elim
  exact hz.mono fun u hu => hu _ rfl


end Horizon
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
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] {β : K →+* ℂ}
    (B : Atlas σ p U V) (h : Bounds β R A p m)

variable (hm : 1 < m)

variable [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]

variable [Finite S] {τ δ : ℂ →+* ℂ} {γ ρ : Equiv.Perm S}

variable {A' : Type u} [CommRing A'] [Algebra K A'] [Algebra R A']
    {Y' : Type v} [TopologicalSpace Y'] {p' : Y' → ℂ}
    {S' : Type w} [Finite S'] {σ' : ZMod m → Equiv.Perm S'}
    (B' : Atlas σ' p' U V) (h' : Bounds β R A' p' m)
    {γ' : Equiv.Perm S'} (μ : S' → S) (φ : A →+* A')

theorem natural (hγ : Acts B h hm τ γ) (hγ' : Acts B' h' hm τ γ')
    (hs : ∀ x z a, h.j (B.outer 0 z (μ x)) a = h'.j (B'.outer 0 z x) (φ a)) (x : S') :
    μ (γ' x) = γ (μ x) := by
  obtain ⟨j,hj,hj'⟩ := ((indices σ).and (indices σ')).exists
  have e (y : S') (a : A) :
      value B h hm hj (μ y) a = value B' h' hm hj' y (φ a) := by
    apply axis_unique (resolves B h hm hj _ _) (resolves B' h' hm hj' _ _)
    filter_upwards with z
    intro hz
    rw [B.positive_value hj _ hz,B'.positive_value hj' _ hz,hs]
  apply value_inj B h hm hj
  ext a
  rw [hγ,e,e,hγ']

omit [NeZero m] [Finite S] in
theorem first_turn (σ : ZMod m → Equiv.Perm S) (x : S) :
    (((turn σ)^1) (x,0)).1 = σ 0 x := by rw [pow_one];rfl

omit [Finite S] [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R] in
theorem change_spin (hk : turn σ ^ (m*k) = 1) {r : ℕ}
    (hr : (r : ZMod m) = 1) (x : S) (a : A) :
    spin (rot (m*k) r) (value B h hm hk x a) = spin (rot (m*k) 1)
      (value B h hm hk ((σ 0)⁻¹ (((turn σ)^r) (x,0)).1) a) := by
  apply axis_unique (scaled B h hm hk r _ _) (scaled B h hm hk 1 _ _)
  filter_upwards with z
  intro hz
  rw [B.rot_value hk r _ hz,B.rot_value hk 1 _ hz,first_turn,Equiv.Perm.apply_inv_self,hr,
    Nat.cast_one]

omit [NeZero n] in
theorem rot_conj (τ : ℂ →+* ℂ) {r : ℕ} (hr : τ (root n).val = (root n).val ^ r) :
    Units.map τ.toMonoidHom (rot n 1) = rot n r := by
  rw [rot,pow_one,rot,map_inv]
  congr 1
  ext
  rw [Units.val_pow_eq_pow_val]
  exact hr


end Horizon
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
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] {β : K →+* ℂ}
    (B : Atlas σ p U V) (h : Bounds β R A p m)

variable (hm : 1 < m)

variable [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]

variable [Finite S] {τ δ : ℂ →+* ℂ} {γ ρ : Equiv.Perm S}

variable {A' : Type u} [CommRing A'] [Algebra K A'] [Algebra R A']
    {Y' : Type v} [TopologicalSpace Y'] {p' : Y' → ℂ}
    {S' : Type w} [Finite S'] {σ' : ZMod m → Equiv.Perm S'}
    (B' : Atlas σ' p' U V) (h' : Bounds β R A' p' m)
    {γ' : Equiv.Perm S'} (μ : S' → S) (φ : A →+* A')

omit [Finite S] [Finite S'] in
theorem rotation (hγ : Acts B h hm τ γ) (hγ' : Acts B' h' hm τ γ')
    (hs : ∀ x z a, h.j (B.outer 1 ((root m).val * z) (μ x)) a = h'.j (B'.outer 0 z x) (φ a))
    (hk : turn σ ^ (m*k) = 1) (hk' : turn σ' ^ (m*k) = 1)
    (hτ : τ (root m).val = (root m).val) {r : ℕ}
    (hr : τ (root (m*k)).val = (root (m*k)).val ^ r) (x : S') :
    ((turn σ ^ r) (γ ((σ 0)⁻¹ (μ x)),0)).1 = μ (γ' x) := by
  have e (y : S') (a : A) :
      spin (rot (m*k) 1) (value B h hm hk ((σ 0)⁻¹ (μ y)) a) =
        value B' h' hm hk' y (φ a) := by
    apply axis_unique (scaled B h hm hk 1 _ _) (resolves B' h' hm hk' _ _)
    filter_upwards with z
    intro hz
    rw [B.rot_value hk 1 _ hz,B'.positive_value hk' _ hz,first_turn,Equiv.Perm.apply_inv_self,
      ray_nat,pow_one,Nat.cast_one,hs]
  have hr' : (r:ZMod m) = 1 := by
    have t := lesser_power (dvd_mul_right m k) hr
    rw [hτ,pow_eq_pow_mod r root_pow] at t
    have u := primitive.pow_inj (Nat.mod_lt r (NeZero.pos m)) hm
      (t.symm.trans (pow_one _).symm)
    rw [←Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact u.trans (Nat.mod_eq_of_lt hm).symm
  apply (σ 0)⁻¹.injective
  apply value_inj B h hm hk
  ext a
  have t := congrArg (conjugate τ) (e x a)
  rw [conjugate_spin,rot_conj τ hr,←hγ,←hγ',change_spin B h hm hk hr',←e] at t
  exact (spin _).injective t


end Horizon
end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.Horizon.rotation
#print axioms BUFM.PoleProof.Branch.Horizon.locally
#print axioms BUFM.PoleProof.Branch.Horizon.Acts.agree
