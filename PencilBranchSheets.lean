import PencilBranchSystem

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
variable {n : ℕ} [NeZero n] {S : Type w} {Y : Type v} [TopologicalSpace Y]
    {U V : Set ℂ} {p : Y → ℂ} {σ : Equiv.Perm S}

structure Sectors (U V : Set ℂ) : Prop where
  cu : IsOpen U
  cv : IsOpen V
  pu : PreconnectedSpace U
  pv : PreconnectedSpace V
  origin : (0:ℂ) ∈ U
  near : ∀ᶠ w : ℂ in 𝓝 0, (w ∈ slitPlane → 1 - w ∈ U) ∧ (w.re < 0 → 1 - w ∈ V)

theorem sector_near {I : Type u} [Finite I] {ζ : I → ℂ} {i : I}
    (hi : ζ i = 1) (hs : ∀ j, i ≠ j → (ζ i / ζ j).re < 1) :
    ∀ᶠ w : ℂ in 𝓝 0,
      (w ∈ slitPlane → ∀ j, ((1-w)/ζ j).re < 1 ∨ ((1-w)/ζ j).im ≠ 0) ∧
      (w.re < 0 → 1 < ((1-w)/ζ i).re ∧ ∀ j : {j // i ≠ j},
        ((1-w)/ζ j.val).re < ((1-w)/ζ i).re) := by
  have hh : ∀ᶠ w : ℂ in 𝓝 0, ∀ j, i ≠ j → ((1-w)/ζ j).re < 1 := by
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ he => (he e).elim
    have h : ((1-(0:ℂ))/ζ j).re < 1 := by rw [sub_zero,←hi];exact hs _ e
    have ht : Continuous fun w : ℂ => ((1-w)/ζ j).re :=
      Complex.continuous_re.comp ((continuous_const.sub continuous_id).div_const _)
    exact (ht.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hw _ => hw
  filter_upwards [hh] with w hw
  constructor
  · intro h j
    by_cases e : i = j
    · subst j
      rw [hi,div_one,sub_re,sub_im,one_re,one_im,zero_sub,neg_ne_zero]
      exact h.imp (fun u => by linarith) id
    exact Or.inl (hw _ e)
  intro h
  have e : 1 < ((1-w)/ζ i).re := by rw [hi,div_one,sub_re,one_re];linarith
  exact ⟨e,fun j => (hw _ j.prop).trans e⟩

def total {U : Set ℂ} (f : C(U,Y)) (y : Y) (t : ℂ) : Y :=
  if h : t ∈ U then f ⟨t,h⟩ else y

theorem total_val {t : ℂ} (h : t ∈ U) (f : C(U,Y)) (y : Y) :
    total f y t = f ⟨t,h⟩ := dif_pos h

theorem total_cont {t : ℂ} (h : t ∈ U) (ho : IsOpen U) (f : C(U,Y)) (y : Y) :
    ContinuousAt (total f y) t := by
  let j : ℂ → U := fun z => if h' : z ∈ U then ⟨z,h'⟩ else ⟨t,h⟩
  have he : Tendsto j (𝓝 t) (𝓝 (⟨t,h⟩ : U)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_id.congr'
    filter_upwards [ho.mem_nhds h] with z hz
    simp [j,hz]
  rw [ContinuousAt,total_val h]
  apply (f.continuous.continuousAt.tendsto.comp he).congr'
  filter_upwards [ho.mem_nhds h] with z hz
  simp [total,j,hz]

theorem total_over {t : ℂ} (h : t ∈ U) (ho : IsOpen U) (f : C(U,Y)) (y : Y)
    (hf : ∀ z : U, p (f z) = z.val) : ∀ᶠ z in 𝓝 t, p (total f y z) = z := by
  filter_upwards [ho.mem_nhds h] with z hz
  rw [total_val hz,hf]

theorem finite_constant {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f : Y → ℂ} (hf : Continuous f) (hh : (Set.range f).Finite) (u : C(T,Y))
    (s t : T) : f (u s) = f (u t) := by
  haveI : Finite (Set.range f) := hh
  let g (z : T) : Set.range f := ⟨f (u z),u z,rfl⟩
  have hg : Continuous g := (hf.comp u.continuous).subtype_mk _
  exact congrArg Subtype.val ((isPreconnected_range hg).subsingleton
    (mem_range_self s) (mem_range_self t))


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
variable {n : ℕ} [NeZero n] {S : Type w} {Y : Type v} [TopologicalSpace Y]
    {U V : Set ℂ} {p : Y → ℂ} {σ : Equiv.Perm S}

structure Sheets (σ : Equiv.Perm S) (p : Y → ℂ) (U V : Set ℂ) where
  sectors : Sectors U V
  start : S → Y
  main : S → C(U,Y)
  side : S → C(V,Y)
  marked : ∀ x, main x ⟨0,sectors.origin⟩ = start x
  main_proj : ∀ x t, p (main x t) = t.val
  side_proj : ∀ x t, p (side x t) = t.val
  main_inj : ∀ t, Injective fun x => main x t
  side_inj : ∀ t, Injective fun x => side x t
  below : ∀ x, ∃ z w, main x z = side x w
  above : ∀ x, ∃ z w, main (σ x) z = side x w
  meet : ∀ (t : ℂ) (h : t ∈ V) (x : S),
    (t.im < 0 → ∃ he : t ∈ U, main x ⟨t,he⟩ = side x ⟨t,h⟩) ∧
    (0 < t.im → ∃ he : t ∈ U, main (σ x) ⟨t,he⟩ = side x ⟨t,h⟩)

namespace Sheets
variable (B : Sheets σ p U V)
def c (t : ℂ) (x : S) := total (B.main x) (B.start x) t
def d (t : ℂ) (x : S) := total (B.side x) (B.start x) t

theorem matching : Matching σ B.c B.d := by
  filter_upwards [B.sectors.near] with w hw
  intro e x
  have h := B.meet _ (hw.2 e) x
  rw [sub_im,one_im,zero_sub,neg_neg_iff_pos,neg_pos] at h
  constructor
  · intro hu
    obtain ⟨he,ht⟩ := h.1 hu
    rw [d,c,total_val (hw.2 e),total_val he,ht]
  · intro hu
    obtain ⟨he,ht⟩ := h.2 hu
    rw [d,c,total_val (hw.2 e),total_val he,ht]

theorem proj : Charts B.c B.d (fun t f => ∀ x, p (f x) = t) := by
  filter_upwards [B.sectors.near] with w hw
  exact ⟨fun h x => by rw [c,total_val (hw.1 h),B.main_proj],
    fun h x => by rw [d,total_val (hw.2 h),B.side_proj]⟩

theorem inj : Charts B.c B.d (fun _ f => Injective f) := by
  filter_upwards [B.sectors.near] with w hw
  constructor
  · intro h x y e
    rw [c,c,total_val (hw.1 h),total_val (hw.1 h)] at e
    exact B.main_inj _ e
  intro h x y e
  rw [d,d,total_val (hw.2 h),total_val (hw.2 h)] at e
  exact B.side_inj _ e

theorem constant {f : Y → ℂ} (hf : Continuous f) (hh : (Set.range f).Finite) (x : S) :
    ∀ᶠ u : ℂ in 𝓝[≠] 0, f (route n σ B.c B.d x u) = f (B.start x) := by
  haveI := B.sectors.pu
  haveI := B.sectors.pv
  have h₀ (y : S) (t : U) : f (B.main y t) = f (B.start y) :=
    (finite_constant hf hh _ t _).trans (congrArg f (B.marked y))
  have h₁ (y : S) (t : V) : f (B.side y t) = f (B.start y) := by
    obtain ⟨u,v,e⟩ := B.below y
    exact (finite_constant hf hh (B.side y) t v).trans ((congrArg f e.symm).trans (h₀ y u))
  have hs (y : S) : f (B.start (σ y)) = f (B.start y) := by
    obtain ⟨u,v,e⟩ := B.above y
    exact (h₀ _ u).symm.trans ((congrArg f e).trans (h₁ _ v))
  have htag (t z : ℂ) : f (B.start (tag n σ t z x)) = f (B.start x) := by
    unfold tag
    induction exponent n (z/t) with
    | zero => rw [pow_zero];rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hs,ih]
  filter_upwards [((pow_tendsto n).eventually B.sectors.near).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hz
  unfold route line
  split_ifs with h
  · rw [c,total_val (ht.1 h),h₀,htag]
  rw [d,total_val (ht.2 (left_of_not_slit (pow_ne_zero _ hz) h)),h₁,htag]

end Sheets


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
variable {n : ℕ} [NeZero n] {S : Type w} {Y : Type v} [TopologicalSpace Y]
    {U V : Set ℂ} {p : Y → ℂ} {σ : Equiv.Perm S}

namespace Sheets
variable (B : Sheets σ p U V)

theorem local_diff {F : Y → ℂ}
    (h : ∀ t : ℂ, ∀ s : ℂ → Y, ContinuousAt s t → (∀ᶠ z in 𝓝 t, p (s z) = z) →
      DifferentiableAt ℂ (fun z => F (s z)) t) :
    ∀ᶠ w : ℂ in 𝓝 0, (w ∈ slitPlane →
        ∀ x, DifferentiableAt ℂ (fun t => F (B.c t x)) (1-w)) ∧
      (w.re < 0 → ∀ x, DifferentiableAt ℂ (fun t => F (B.d t x)) (1-w)) := by
  filter_upwards [B.sectors.near] with w hw
  exact ⟨fun e x => h _ _ (total_cont (hw.1 e) B.sectors.cu (B.main x) (B.start x))
    (total_over (hw.1 e) B.sectors.cu _ _ (B.main_proj x)),
    fun e x => h _ _ (total_cont (hw.2 e) B.sectors.cv (B.side x) (B.start x))
      (total_over (hw.2 e) B.sectors.cv _ _ (B.side_proj x))⟩

end Sheets

open scoped Polynomial

variable {K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra R A]
    [Finite S] [Algebra K[X] R] [Algebra K A] [Algebra K R]
    [Module.Finite R A] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    {β : K →+* ℂ} {m : ℕ}

structure Bounds (β : K →+* ℂ) (R A : Type u) [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] (p : Y → ℂ) (m : ℕ) where
  j : Y → A →+* ℂ
  inj : Injective j
  base : ∀ y a, j y (algebraMap K A a) = β a
  proj : ∀ y, j y (coord K R A) = p y
  regular : ∀ a, ∀ t : ℂ, ∀ s : ℂ → Y, ContinuousAt s t → (∀ᶠ z in 𝓝 t, p (s z) = z) →
    DifferentiableAt ℂ (fun z => j (s z) a) t
  away : ∀ y, p y ^ m ≠ 1
  gauge : ∀ a, ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
    ‖j y a‖ ≤ C * (max (max 1 ‖p y‖) ‖(p y ^ m - 1)⁻¹‖)^k

variable (b : Sheets σ p U V) (h : Bounds β R A p m)
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]

omit [Finite S] [Algebra K R] [Module.Finite R A] [IsScalarTower K K[X] R]
    [IsScalarTower K R A] [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R] in
theorem Bounds.poles (hσ : σ^n = 1) (x : S) :
    Regular fun t => h.j (route n σ b.c b.d x t) := by
  let D := fun t : ℂ => t^m - 1
  have hd : AnalyticAt ℂ D 1 := (analyticAt_id.pow m).sub analyticAt_const
  let H := fun t => max (max 1 ‖t‖) ‖(D t)⁻¹‖
  let M := fun t => max (‖D t‖ * max 1 ‖t‖) 1
  have hc : Continuous M := by
    have hh : Continuous D := (continuous_id.pow m).sub continuous_const
    exact (hh.norm.mul (continuous_const.max continuous_id.norm)).max continuous_const
  intro a
  refine exists_route (F:=fun y => h.j y a) (H:=H) (B:=M) hσ b.matching b.proj (b.local_diff (F:=fun y => h.j y a) (h.regular a))
    hd hc.continuousAt (fun y => sub_ne_zero.mpr (h.away y)) ?_ (h.gauge a) x
  intro z
  refine ⟨le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  unfold H M
  rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
  apply max_le (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [←norm_mul]
  by_cases e : D z = 0
  · simp [e]
  rw [mul_inv_cancel₀ e,norm_one]

def Bounds.system : System K R A β σ :=
  System.of_route ((Polynomial.X : K[X])^m - 1) h.j h.inj h.base
    (b.proj.project fun _ _ e x => (h.proj _).trans (e x)) b.inj (fun _ _ => h.poles b)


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
variable {n : ℕ} [NeZero n] {S : Type w} {Y : Type v} [TopologicalSpace Y]
    {U V : Set ℂ} {p : Y → ℂ} {σ : Equiv.Perm S}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra R A]
    [Finite S] [Algebra K[X] R] [Algebra K A] [Algebra K R]
    [Module.Finite R A] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    {β : K →+* ℂ} {m : ℕ}
    (b : Sheets σ p U V) (h : Bounds β R A p m)
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]

omit [Finite S] in
theorem Bounds.constant (hσ : σ^n = 1) (a : A) (hc : Continuous fun y => h.j y a)
    (ha : (Set.range fun y => h.j y a).Finite) (x : S) :
    ((h.system b).atIndex n hσ).val x a = scalar (h.j (b.start x) a) := by
  exact ((evaluate_value (h.poles b hσ x) a).iff (Expansion.const _)).mpr (b.constant hc ha x)

variable {B : Type u} [CommRing B] [Algebra R B] [Algebra K B]
    [Module.Finite R B] [IsScalarTower K R B] {S' : Type w} [Finite S']
    {Y' : Type v} [TopologicalSpace Y'] {p' : Y' → ℂ} {σ' : Equiv.Perm S'}
    (b' : Sheets σ' p' U V) (h' : Bounds β R B p' m)

omit [Finite S] [Finite S'] in
theorem Bounds.natural (φ : B →+* A) (μ : S → S') (F : Y → Y')
    (hF : ∀ y x, h'.j (F y) x = h.j y (φ x))
    (hs : ∀ x, μ (σ x) = σ' (μ x))
    (hf : ∀ x t, F (b.main x t) = b'.main (μ x) t)
    (hg : ∀ x t, F (b.side x t) = b'.side (μ x) t)
    (hσ : σ ^ n = 1) (hσ' : σ' ^ n = 1) (x : S) (a : B) :
    ((h'.system b').atIndex n hσ').val (μ x) a = ((h.system b).atIndex n hσ).val x (φ a) := by
  have he : ∀ᶠ u : ℂ in 𝓝[≠] 0, ∀ y,
      F (route n σ b.c b.d y u) = route n σ' b'.c b'.d (μ y) u := by
    apply route_nat hs
    filter_upwards [b.sectors.near] with w hw
    exact ⟨fun h y => by rw [Sheets.c,Sheets.c,total_val (hw.1 h),total_val (hw.1 h),hf],
      fun h y => by rw [Sheets.d,Sheets.d,total_val (hw.2 h),total_val (hw.2 h),hg]⟩
  have hh := evaluate_nat (h'.poles b' hσ' (μ x)) (h.poles b hσ x) φ (by
    filter_upwards [he] with u hu
    intro z
    rw [←hu,hF])
  exact DFunLike.congr_fun hh a


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.Bounds.system
#print axioms BUFM.PoleProof.Branch.Bounds.constant
#print axioms BUFM.PoleProof.Branch.Bounds.natural
