import PencilBranchRefine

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
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra R A]
    {S : Type w} [Finite S] [Algebra (Polynomial K) R] [Algebra K A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

structure System (K R A : Type u) [Field K] [CommRing R] [CommRing A]
    [Algebra (Polynomial K) R] [Algebra R A] [Algebra K A]
    (β : K →+* ℂ) (σ : Equiv.Perm S) where
  atIndex : ∀ n : ℕ, [NeZero n] → σ ^ n = 1 → Family K R A β σ n
  refine : ∀ (n : ℕ) [NeZero n] (h : σ ^ n = 1) (k : ℕ) [NeZero k]
    (h' : σ ^ (n*k) = 1) x a,
    (atIndex (n*k) h').val x a = substPower k ((atIndex n h).val x a)

def System.of_route [Module.Finite R A] [Algebra K R]
    [IsScalarTower K (Polynomial K) R] [IsScalarTower K R A]
    (q : Polynomial K) [IsLocalization.Away q R]
    {Y : Type v} {c d : ℂ → S → Y}
    (j : Y → A →+* ℂ) (hj : Injective j)
    (hb : ∀ y a, j y (algebraMap K A a) = β a)
    (hp : Charts c d (fun t f => ∀ x, j (f x) (coord K R A) = t))
    (hi : Charts c d (fun _ u => Injective u))
    (hr : ∀ n : ℕ, [NeZero n] → σ ^ n = 1 →
      ∀ x, Regular (fun t => j (route n σ c d x t))) : System K R A β σ where
  atIndex n _ h := Family.of_route q j hj hb hp hi h (hr n h)
  refine _ _ h k _ h' x a := evaluate_refine (j:=j) k h x (hr _ h x) (hr _ h' x) a

variable (b : System K R A β σ)
    {τ : ℂ →+* ℂ} {γ : Equiv.Perm S}

def System.Acts (τ : ℂ →+* ℂ) (γ : Equiv.Perm S) : Prop :=
  ∀ n : ℕ, [NeZero n] → ∀ h : σ ^ n = 1, ∀ x a,
    (b.atIndex n h).val (γ x) a = conjugate τ ((b.atIndex n h).val x a)

omit [Finite S] in
theorem System.act_iff {n : ℕ} [NeZero n] (h : σ ^ n = 1) :
    b.Acts τ γ ↔ ∀ x a, (b.atIndex n h).val (γ x) a =
      conjugate τ ((b.atIndex n h).val x a) := by
  constructor
  · exact fun t => t n h
  · intro e m hm hm' x a
    have he : ∀ u : ℕ, [NeZero u] → ∀ t : σ ^ u = 1, u = n*m →
        (b.atIndex u t).val (γ x) a = conjugate τ ((b.atIndex u t).val x a) := by
      rintro u _ t rfl
      rw [b.refine n h m t,b.refine n h m t,e,subst_conjugate]
    have hu : σ ^ (m*n) = 1 := by rw [pow_mul,hm',one_pow]
    have h' := he (m*n) hu (mul_comm _ _)
    rw [b.refine m hm' n hu,b.refine m hm' n hu,←subst_conjugate] at h'
    exact (substPower n).injective h'

theorem System.exists_action {Ω : Type v} [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
    [Module.Finite R A] [Algebra K R] [IsScalarTower K (Polynomial K) R] [IsScalarTower K R A]
    (e : S ≃ (A →ₐ[R] Ω)) (q : Polynomial K) [IsLocalization.Away q R]
    (hτ : ∀ c, τ (β c) = β c) :
    ∃ γ, b.Acts τ γ := by
  letI := NeZero.of_pos (orderOf_pos σ)
  obtain ⟨γ,hγ⟩ := (b.atIndex (orderOf σ) (pow_orderOf_eq_one _)).twist e q τ hτ
  exact ⟨γ,(b.act_iff (pow_orderOf_eq_one _)).mpr hγ⟩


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
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra R A]
    {S : Type w} [Finite S] [Algebra (Polynomial K) R] [Algebra K A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

variable (b : System K R A β σ)
    {τ : ℂ →+* ℂ} {γ : Equiv.Perm S}

omit [Finite S] in
theorem System.Acts.conjugacy (hγ : b.Acts τ γ) {n : ℕ} [NeZero n]
    (h : σ ^ n = 1) {k : ℕ} (hk : τ (root n).val = (root n).val ^ k) (x : S) :
    γ (σ x) = (σ ^ k) (γ x) :=
  (b.atIndex n h).twist_loop (hγ n h) hk x

theorem System.Acts.natural (hγ : b.Acts τ γ)
    {B : Type u} [CommRing B] [Algebra R B] [Algebra K B]
    {T : Type w} [Finite T] {ω : Equiv.Perm T} (b' : System K R B β ω)
    {γ' : Equiv.Perm T} (hγ' : b'.Acts τ γ')
    (p : S → T) (q : B →+* A)
    (hq : ∀ n : ℕ, [NeZero n] → ∀ h h' x a,
      (b'.atIndex n h').val (p x) a = (b.atIndex n h).val x (q a))
    (x : S) : p (γ x) = γ' (p x) := by
  obtain ⟨j,h,h'⟩ := ((eventually_one σ).and (eventually_one ω)).exists
  exact (b.atIndex _ h).natural (hγ _ h) (b'.atIndex _ h') (hγ' _ h') p q (hq _ h h') x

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
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra R A]
    {S : Type w} [Finite S] [Algebra (Polynomial K) R] [Algebra K A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

variable (b : System K R A β σ)
    {Ω : Type v} [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
    [Module.Finite R A] [Algebra K R] [IsScalarTower K (Polynomial K) R] [IsScalarTower K R A]
    (e : S ≃ (A →ₐ[R] Ω)) (q : Polynomial K) [IsLocalization.Away q R]
    {G : Type*} [TopologicalSpace G] {C' : Type*} [Field C'] [IsAlgClosed C']
    (θ : C' →+* ℂ) (i : K →+* C') (hi : ∀ c, θ (i c) = β c)
    (τ : G → ℂ →+* ℂ) (ht : ∀ g c, τ g (β c) = β c)
    (hl : ∀ c, IsLocallyConstant (fun g => τ g (θ c)))
    (γ : G → Equiv.Perm S) (hγ : ∀ g, b.Acts (τ g) (γ g))

include e q hi ht hl hγ in
theorem System.locally (x : S) : IsLocallyConstant (fun g => γ g x) := by
  let n := orderOf σ
  letI := NeZero.of_pos (orderOf_pos σ)
  have hn : σ ^ n = 1 := pow_orderOf_eq_one _
  let f := b.atIndex n hn
  let T := {δ : ℂ →+* ℂ | ∀ c, δ (β c) = β c}
  have hT (δ : ℂ →+* ℂ) (h : ∀ c, δ (θ c) = θ c) : δ ∈ T := by
    intro c
    rw [←hi,h]
  have hq (a : A) : ((fun δ => conjugate δ (f.val x a)) '' T).Finite := by
    apply (finite_range (fun y => f.val y a)).subset
    rintro _ ⟨δ,hδ,rfl⟩
    obtain ⟨r,hr⟩ := b.exists_action e q hδ
    exact ⟨r x,hr n hn x a⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have he (a : A) : ∀ᶠ u in 𝓝 g, f.val (γ u x) a = f.val (γ g x) a := by
    obtain ⟨I,hI,hc⟩ := support θ _ T hT (hq a)
    have hh : ∀ᶠ u in 𝓝 g, ∀ c ∈ I, τ u (θ c) = τ g (θ c) :=
      (eventually_all_finite hI).mpr fun c _ => (hl c).eventually_eq g
    filter_upwards [hh] with u hu
    exact (hγ u n hn x a).trans ((hc _ (ht u) _ (ht g) hu).trans (hγ g n hn x a).symm)
  have hz : ∀ᶠ u in 𝓝 g, ∀ y, γ u x = y → y = γ g x := by
    apply eventually_all.mpr
    intro y
    by_cases hy : y = γ g x
    · exact Eventually.of_forall fun _ _ => hy
    have hh : ∃ a, f.val y a ≠ f.val (γ g x) a := by
      by_contra! h
      exact hy (f.inj (RingHom.ext h))
    obtain ⟨a,ha⟩ := hh
    filter_upwards [he a] with u hu
    exact fun e => (ha (e ▸ hu)).elim
  exact hz.mono fun u hu => hu _ rfl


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
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra R A]
    {S : Type w} [Finite S] [Algebra (Polynomial K) R] [Algebra K A]
    {β : K →+* ℂ} {σ : Equiv.Perm S}

variable (b : System K R A β σ)
    {τ δ : ℂ →+* ℂ} {γ ρ : Equiv.Perm S}

theorem conjugate_one : conjugate (RingHom.id ℂ) = RingHom.id E := by
  apply IsFractionRing.ringHom_ext (A:=ℂ⟦X⟧)
  intro a
  change conjugate _ (embed a) = embed a
  rw [conjugate_val]
  rfl

theorem conjugate_comp (τ δ : ℂ →+* ℂ) :
    conjugate (τ.comp δ) = (conjugate τ).comp (conjugate δ) := by
  apply IsFractionRing.ringHom_ext (A:=ℂ⟦X⟧)
  intro a
  change conjugate _ (embed a) = conjugate τ (conjugate δ (embed a))
  rw [conjugate_val,conjugate_val,conjugate_val]
  rfl

omit [Finite S] in
theorem System.Acts.one : b.Acts (RingHom.id ℂ) 1 := by
  intro n _ h x a
  rw [conjugate_one]
  rfl

omit [Finite S] in
theorem System.Acts.mul (hγ : b.Acts τ γ) (hρ : b.Acts δ ρ) :
    b.Acts (τ.comp δ) (γ*ρ) := by
  intro n _ h x a
  rw [Equiv.Perm.mul_apply,hγ,hρ,conjugate_comp]
  rfl

variable {Ω : Type v} [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
    [Module.Finite R A] [Algebra K R] [IsScalarTower K (Polynomial K) R] [IsScalarTower K R A]
    (e : S ≃ (A →ₐ[R] Ω)) (q : Polynomial K) [IsLocalization.Away q R]
    {C' : Type*} [Field C'] [IsAlgClosed C']
    (θ : C' →+* ℂ) (i : K →+* C') (hi : ∀ c, θ (i c) = β c)

include e q hi in
theorem System.Acts.agree (ht : ∀ c, τ (β c) = β c) (hd : ∀ c, δ (β c) = β c)
    (hγ : b.Acts τ γ) (hρ : b.Acts δ ρ) (hh : ∀ c, τ (θ c) = δ (θ c)) : γ = ρ := by
  let n := orderOf σ
  letI := NeZero.of_pos (orderOf_pos σ)
  have hn : σ ^ n = 1 := pow_orderOf_eq_one _
  let f := b.atIndex n hn
  let T := {φ : ℂ →+* ℂ | ∀ c, φ (β c) = β c}
  have hT (φ : ℂ →+* ℂ) (h : ∀ c, φ (θ c) = θ c) : φ ∈ T := by
    intro c
    rw [←hi,h]
  ext x
  apply f.inj
  ext a
  have hq : ((fun φ => conjugate φ (f.val x a)) '' T).Finite := by
    apply (finite_range (fun y => f.val y a)).subset
    rintro _ ⟨φ,hφ,rfl⟩
    obtain ⟨r,hr⟩ := b.exists_action e q hφ
    exact ⟨r x,hr n hn x a⟩
  obtain ⟨I,_,hc⟩ := support θ _ T hT hq
  exact (hγ n hn x a).trans ((hc _ ht _ hd (fun c _ => hh c)).trans (hρ n hn x a).symm)


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.System.Acts.agree
#print axioms BUFM.PoleProof.Branch.System.locally
#print axioms BUFM.PoleProof.Branch.System.Acts.natural
