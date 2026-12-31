import MovingTriangular

/-! Local comparison on a disc with arithmetic at a split centre. -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

section
variable {k : Type u} [Field k] {M : Type v} [Field M] [Algebra k M] {N : Type w} [Field N]

theorem extend_over [Algebra.IsAlgebraic k M] [IsAlgClosed N] (i : k →+* N) :
    ∃ j : M →+* N, ∀ a, j (algebraMap k M a) = i a := by
  letI := i.toAlgebra
  let f : M →ₐ[k] N := IsAlgClosed.lift
  exact ⟨f.toRingHom, f.commutes⟩

theorem compare_over [_root_.Normal k M] (i j : M →+* N)
    (h : ∀ a, i (algebraMap k M a) = j (algebraMap k M a)) :
    ∃ g : M ≃ₐ[k] M, ∀ a, i a = j (g a) := by
  letI := j.toAlgebra
  letI := (j.comp (algebraMap k M)).toAlgebra
  letI : IsScalarTower k M N := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let f : M →ₐ[k] N := ⟨i,h⟩
  let g := f.restrictNormal M
  let e := AlgEquiv.ofBijective g (AlgHom.normal_bijective k M M g)
  exact ⟨e,fun a ↦ (f.restrictNormal_commutes M a).symm⟩
end

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

variable {c a : K} {hc : c ≠ 0} {ha : ‖a‖ < 1} {hn : a ≠ 0}

def centre (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] :=
  chart (show ‖(0:K)‖ < 1 by simp)

theorem centre_apply (x : B K) : centre K (inc K x) = series K x.val := by
  rw [centre,chart_inc,at_zero]
  rfl

theorem centre_step (ha : ‖a‖ < 1) (hn : a ≠ 0) (x : F K) :
    centre K (stepMap ha hn x) = magnify (pow_ne_zero 3 hn) (centre K x) := by
  suffices h : (centre K).comp (stepMap ha hn) =
      (magnify (pow_ne_zero 3 hn)).comp (centre K) from DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A:=B K)
  intro u
  change centre K (stepMap ha hn (inc K u)) = magnify (pow_ne_zero 3 hn) (centre K (inc K u))
  simp only [stepMap,RingHom.comp_apply,shrink_inc,centre_apply,magnify_series,scaling_at,
    PowerSeries.rescale_rescale]
  rw [pow_succ a 2,pow_two]

theorem commutative_square {j : A K →+* T K}
    (hj : ∀ x, j (ofF K x) = ofW K (centre K x))
    {s : F K →+* F K} {l : W K →+* W K} (he : ∀ x, centre K (s x) = l (centre K x))
    {j' : A K →+* T K} (hj' : ∀ x, j' (ofF K x) = ofW K (centre K x)) :
    ∃ (v : A K →+* A K), (∀ z, v (ofF K z) = ofF K (s z)) ∧
      ∀ z w, j z = ofW K w → j' (v z) = ofW K (l w) := by
  obtain ⟨v,hv⟩ := extend_over (M:=A K) ((ofF K).comp s)
  obtain ⟨m,hm⟩ := extend_over (M:=T K) ((ofW K).comp l)
  change ∀ z, v (ofF K z) = ofF K (s z) at hv
  change ∀ w, m (ofW K w) = ofW K (l w) at hm
  obtain ⟨g,hg⟩ := compare_over (k:=F K) (m.comp j) (j'.comp v) (by
    intro y
    change m (j (ofF K y)) = j' (v (ofF K y))
    rw [hj,hv,hj',he,hm])
  refine ⟨v.comp g.toRingHom,fun z ↦ ?_,fun z w hw ↦ ?_⟩
  · change v (g (algebraMap (F K) (A K) z)) = _
    rw [g.commutes,hv]
  change j' (v (g z)) = _
  exact (hg z).symm.trans ((congrArg m hw).trans (hm w))

end BUFM.Motion.Local
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

variable {c : K} (hc : c ≠ 0) (s : K →+* K) (hs : ∀ x, ‖s x‖ = ‖x‖)

include hc hs in
theorem act_inj : Function.Injective (act (s) (c/s c)) := by
  intro f g h
  ext i
  have he := congrArg (PowerSeries.coeff K i) h
  rw [coeff_act,coeff_act] at he
  have hu : c / s c ≠ 0 := norm_ne_zero_iff.mp (by
    rw [phase hs hc];exact one_ne_zero)
  exact (s).injective (mul_left_cancel₀ (pow_ne_zero i hu) he)

def turning (hc : c ≠ 0) (s : K →+* K) (hs : ∀ x, ‖s x‖ = ‖x‖) : W K →+* W K :=
  IsFractionRing.lift (g:=(series K).comp (act (s) (c/s c)))
    (series_inj.comp (act_inj hc s hs))

theorem turning_apply (f : PowerSeries K) :
    turning hc s hs (series K f) = series K (act (s) (c/s c) f) := by
  unfold turning series
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem turning_scale (f : PowerSeries K) :
    turning hc s hs (series K (PowerSeries.rescale c f)) =
      series K (PowerSeries.rescale c (PowerSeries.map (s) f)) := by
  rw [turning_apply]
  apply congrArg (series K)
  ext i
  rw [coeff_act,PowerSeries.coeff_rescale,map_mul,map_pow,PowerSeries.coeff_rescale,
    PowerSeries.coeff_map,← mul_assoc,← mul_pow,div_mul_cancel₀ _ ((map_ne_zero _).mpr hc)]

theorem turning_centre (x : F K) :
    centre K (twistF hs hc x) = turning hc s hs (centre K x) := by
  suffices h : (centre K).comp (twistF hs hc) =
      (turning hc s hs).comp (centre K) from DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A:=B K)
  intro u
  change centre K (twistF hs hc (inc K u)) =
    turning hc s hs (centre K (inc K u))
  rw [twistF_inc,centre_apply,centre_apply,turning_apply,twistB_val]

end BUFM.Motion.Local
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

/-- A family of elements of the algebraic closure encoding all marked
sheets and their functions, with a chosen expansion at the centre. -/
structure Sheet (θ : G K →* Γ) (w : X → PowerSeries K) (c : K) where
  element : X → A K
  mark : A K →+* T K
  above : ∀ x, mark (ofF K x) = ofW K (centre K x)
  germs : ∀ x, mark (element x) = ofW K (series K (PowerSeries.rescale c (w x)))
  move : ∀ g x, g (element x) = element (θ g • x)
  detects : ∀ g h : Γ, (∀ x, element (g • x) = element (h • x)) → g = h

namespace Sheet
variable (D : Sheet θ w c)

def Split : Prop := ∀ a, ∀ ha : ‖a‖ < 1, ∀ j : A K →+* T K,
  (∀ x, j (ofF K x) = ofW K (chart ha x)) →
  ∀ i, j (D.element i) ∈ Set.range (ofW K)

theorem unbranched (h : D.Split) : Unbranched θ := by
  intro a ha
  obtain ⟨j,hj⟩ := extend_over (M:=A K) ((ofW K).comp (chart ha))
  change ∀ x, j (ofF K x) = ofW K (chart ha x) at hj
  refine ⟨j,hj,fun g ↦ ?_⟩
  obtain ⟨t,ht⟩ := compare_over (k:=F K) (g.toRingHom.comp j) j (by
    intro z
    change g (j (ofF K z)) = _
    rw [hj,g.commutes])
  refine ⟨t,ht,D.detects _ _ ?_⟩
  intro i
  apply j.injective
  rw [one_smul,← D.move,← ht]
  change g (j (D.element i)) = j (D.element i)
  obtain ⟨y,hy⟩ := h a ha j hj i
  rw [← hy,g.commutes]

include D in
theorem normalizes (hc : c ≠ 0)
    (hw : ∀ s x, w (σ s • x) = PowerSeries.map (law L s) (w x)) :
    Conjugates θ L σ hc := by
  intro s
  obtain ⟨j,hj,he⟩ := commutative_square D.above (turning_centre hc (law L s) (isom L s)) D.above
  have hh (x : X) : j (D.element x) = D.element (σ s • x) := by
    apply D.mark.injective
    rw [he _ _ (D.germs x),D.germs,turning_scale,hw]
  refine ⟨j,hj,fun g ↦ ?_⟩
  obtain ⟨t,ht⟩ := compare_over (k:=F K) (g.toRingHom.comp j) j (by
    intro z
    change g (j (ofF K z)) = _
    rw [hj,g.commutes])
  refine ⟨t,ht,D.detects _ _ ?_⟩
  intro x
  have e := ht (D.element ((σ s)⁻¹ • x))
  change g (j _) = j (t _) at e
  rw [hh,smul_inv_smul,D.move,D.move,hh,← mul_smul,← mul_smul] at e
  simpa [mul_assoc] using e
end Sheet

end BUFM.Motion.Local
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

namespace Sheet
variable (D : Sheet θ w c)

include D in
theorem restrict (E : Sheet θ' w (c*a^3)) (ha : ‖a‖ < 1) (hn : a ≠ 0) :
    Restricts θ θ' ha hn := by
  obtain ⟨j,hj,he⟩ := commutative_square D.above (centre_step ha hn) E.above
  have hh (x : X) : j (D.element x) = E.element x := by
    apply E.mark.injective
    rw [he _ _ (D.germs x),E.germs,magnify_series,PowerSeries.rescale_rescale]
  refine ⟨j,hj,fun g ↦ ?_⟩
  obtain ⟨t,ht⟩ := compare_over (k:=F K) (g.toRingHom.comp j) j (by
    intro z
    change g (j (ofF K z)) = _
    rw [hj,g.commutes])
  refine ⟨t,ht,E.detects _ _ ?_⟩
  intro x
  have e := ht (D.element x)
  change g (j _) = j (t _) at e
  rwa [hh,E.move,D.move,hh] at e

theorem family {C α : ℕ → K} {Θ : ℕ → G K →* Γ}
    (sheet : ∀ r, Sheet (Θ r) w (C r))
    (hn : ∀ r, C r ≠ 0) (hs : ∀ r, C (r+1) = C r * α r ^ 3)
    (h₁ : ∀ r, ‖α r‖ < 1) (h₀ : ∀ r, α r ≠ 0)
    (hr : ∀ r, ‖α r‖^(p^r) ≤ (p:ℝ)⁻¹)
    (hΘ : ∀ r, Continuous (Θ r)) (h : ∀ r, (sheet r).Split)
    (hw : ∀ s x, w (σ s • x) = PowerSeries.map (law L s) (w x)) :
    Family p Θ L σ := by
  intro i
  have E := sheet (i+1)
  rw [hs] at E
  exact ⟨hΘ i,(sheet i).unbranched (h i),⟨_,hn i,(sheet i).normalizes (hn i) hw⟩,
    _,h₁ i,h₀ i,hr i,(sheet i).restrict E (h₁ i) (h₀ i)⟩
end Sheet

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

theorem centre_shrink (ha : ‖a‖ ≤ 1) (hn : a ≠ 0) (x : F K) :
    centre K (shrink ha hn x) = magnify hn (centre K x) := by
  simpa only [mul_zero] using chart_shrink (a:=(0:K)) (by simp) ha hn
    (by simp) x

namespace Sheet
variable (D : Sheet θ w c) (E : Sheet θ' w c')
include D E

theorem inside (ha : ‖a‖ ≤ 1) (hn : a ≠ 0) (heq : c' = c*a) :
    θ'.range ≤ θ.range := by
  obtain ⟨j,hj,he⟩ := commutative_square D.above (centre_shrink ha hn) E.above
  have hh (x : X) : j (D.element x) = E.element x := by
    apply E.mark.injective
    rw [he _ _ (D.germs x),E.germs,magnify_series,PowerSeries.rescale_rescale,heq]
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,ht⟩ := compare_over (k:=F K) (g.toRingHom.comp j) j (by
    intro z
    change g (j (ofF K z)) = _
    rw [hj,g.commutes])
  refine ⟨t,E.detects _ _ ?_⟩
  intro x
  have e := ht (D.element x)
  change g (j _) = j (t _) at e
  rw [hh,E.move,D.move,hh] at e
  exact e.symm

theorem subset (hn : c' ≠ 0) (hle : ‖c'‖ ≤ ‖c‖) : θ'.range ≤ θ.range := by
  have hpos := (norm_pos_iff.mpr hn).trans_le hle
  have hc := norm_pos_iff.mp hpos
  exact D.inside E (a:=c'/c) (by rw [norm_div];exact (div_le_one hpos).mpr hle)
    (div_ne_zero hn hc) (mul_div_cancel₀ _ hc).symm
end Sheet

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

/-- A summable sequence of losses of radius. The fixed inner radius
is independent of the number of steps, also for p=2. -/
theorem radii (hc : 0 < ‖(p:K)‖) (h₁ : ‖(p:K)‖ = (p:ℝ)⁻¹) {c : K} (hn : c ≠ 0) :
    ∃ α C : ℕ → K, C 0 = c ∧ (∀ r, C r ≠ 0) ∧
      (∀ r, C (r+1) = C r * α r ^ 3) ∧ (∀ r, ‖α r‖ < 1) ∧
      (∀ r, α r ≠ 0) ∧ (∀ r, ‖α r‖^(p^r) ≤ (p:ℝ)⁻¹) ∧
      ∀ r, ‖c * (p:K)^6‖ ≤ ‖C r‖ := by
  have hp' : ‖(p:K)‖ < 1 := h₁.trans_lt
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  choose z hz using fun t : K ↦ IsAlgClosed.exists_pow_nat_eq t hp.out.pos
  let α : ℕ → K := Nat.rec p (fun _ x ↦ z x)
  let D : ℕ → K := Nat.rec c (fun r x ↦ x * α r^3)
  have hs (r : ℕ) : α (r+1)^p = α r := hz _
  have ht (r : ℕ) : ‖α r‖^(p^r) = ‖(p:K)‖ := by
    induction r with
    | zero => rw [pow_zero,pow_one];rfl
    | succ r ih =>
        rw [pow_succ' p,pow_mul,← norm_pow,hs,ih]
  have hlt (r : ℕ) : ‖α r‖ < 1 := lt_of_pow_lt_pow_left₀ (p^r) zero_le_one
    (by rw [ht,one_pow];exact hp')
  have hne (r : ℕ) : α r ≠ 0 := by
    intro e
    have H := ht r
    rw [e,norm_zero,zero_pow (pow_ne_zero _ hp.out.ne_zero)] at H
    exact hc.ne H
  have hd (r : ℕ) : D r ≠ 0 := by
    induction r with
    | zero => exact hn
    | succ r ih => exact mul_ne_zero ih (pow_ne_zero _ (hne r))
  refine ⟨α,D,rfl,hd,fun _ ↦ rfl,hlt,hne,fun r ↦ ((ht r).trans h₁).le,?_⟩
  intro r
  have bound : ‖c * (p:K)^6‖ ≤ ‖D r‖*‖α r‖^6 := by
    induction r with
    | zero => rw [norm_mul,norm_pow];exact le_rfl
    | succ r ih =>
        apply ih.trans
        change _ ≤ ‖D r * α r ^ 3‖ * _
        rw [norm_mul,norm_pow,mul_assoc,show ‖α r‖^6 = ‖α r‖^3*‖α r‖^3 from pow_add _ 3 3]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
        have h := congrArg norm (hs r)
        rw [norm_pow] at h
        rw [← h,← pow_mul]
        exact pow_le_pow_of_le_one (norm_nonneg _) (hlt (r+1)).le (show 6 ≤ p*3 by have := hp.out.two_le;omega)
  exact bound.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (hlt _).le))

end BUFM.Motion.Local
end





set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

open BUFM.Sen BUFM.Sen.Rational
variable {M : ℕ} {χ : S →* ℚ_[p]} {ε : S → ℤ_[p]} {V : OpenSubgroup S} {d₀ : ℝ}
universe w'
variable {ι : Type w'} [Fintype ι] [DecidableEq ι]

def Supplied (Γ : Type v) [Group Γ] [TopologicalSpace Γ] [MulAction Γ X] (w : X → PowerSeries K) : Prop :=
  ∀ c : K, c ≠ 0 → ‖c‖ ≤ 1 → ∃ (φ : G K →* Γ) (D : Sheet φ w c), D.Split ∧ Continuous φ

theorem uniform (j : Scalars L p) (cyc : Cyclo L ε)
    (R : Roots K p) (hz : R.z ∈ L.K V) (hd : 0 ≤ d₀) (hA : L.Approx d₀)
    (hχ : Continuous χ) (hinf : (Set.range χ).Infinite) (hc : ∀ s, χ s = ↑(ε s))
    (M : ℕ) (σ : S → Γ) (hD : Supplied Γ w)
    (hw : ∀ s x, w (σ s • x) = PowerSeries.map (law L s) (w x)) :
    ∃ N : ℕ, ∀ (c : K), c ≠ 0 → ‖c‖ ≤ 1 →
      ∀ {θ : G K →* Γ}, Sheet θ w c →
      ∀ (ρ : Γ →* Matrix ι ι ℚ_[p]) (n : ι → ℕ), (∀ i, n i ≤ M) →
      (∀ i j, Continuous (fun g ↦ delta ρ g i j)) →
      (∀ s i j, χ s ^ n i * ρ (σ s) i j = (1 : Matrix ι ι ℚ_[p]) i j) →
      (∀ g ∈ θ.range, ∀ i j, Small N (delta ρ g i j)) →
      ∀ {b : K}, b ≠ 0 → ‖b‖ ≤ ‖c * (p:K)^6‖ →
        ∀ {θ' : G K →* Γ}, Sheet θ' w b →
        ∀ x ∈ θ'.range, ∀ i j, n j ≤ n i → ρ x i j = (1 : Matrix ι ι ℚ_[p]) i j := by
  obtain ⟨N, hN⟩ := triangular (ι:=ι) j cyc R hz hd hA hχ hinf hc M σ
  refine ⟨N,?_⟩
  intro c hn hle θ D ρ n h₁ h₂ h₃ h₄ b hb hbs θ' E x hx
  have hp₀ : 0 < ‖(p:K)‖ := norm_pos_iff.mpr (by exact_mod_cast hp.out.ne_zero)
  have hp₁ : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast j.val,j.norm,padicNormE.norm_p]
  obtain ⟨α,C,hc₀,hn',hs,ht,hu,hv,hbound⟩ := radii hp₀ hp₁ hn
  have hle' (r : ℕ) : ‖C r‖ ≤ 1 := by
    induction r with
    | zero => rwa [hc₀]
    | succ r ih =>
        rw [hs,norm_mul,norm_pow]
        exact mul_le_one₀ ih (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (ht _).le)
  choose Θ D' hsp hct using fun r ↦ hD (C r) (hn' r) (hle' r)
  have hθ := Sheet.family D' hn' hs ht hu hv hct hsp hw
  have hsub := D.subset (D' 0) (hn' 0) (by rw [hc₀])
  have z := hN Θ hθ ρ n h₁ h₂ h₃ (fun g hg ↦ h₄ g (hsub hg))
    x 1 (fun i j ij ↦ by rw [map_one, Matrix.one_apply_ne ij]) (fun r ↦ by
      rw [inv_one,mul_one]
      exact ((D' r).subset E hb (hbs.trans (hbound r))) hx)
  simpa only [map_one] using z

end BUFM.Motion.Local
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

variable (hc : c ≠ 0) (s : K →+* K) (hs : ∀ x, ‖s x‖ = ‖x‖)
open PowerSeries

theorem turn_chart (ha : ‖a‖ < 1) (hf : s (c*a) = c*a) (x : F K) :
    chart ha (twistF hs hc x) = turning hc s hs (chart ha x) := by
  have h : s a = (c/s c)*a := by
    rw [map_mul] at hf
    apply mul_left_cancel₀ (show s c ≠ 0 from (map_ne_zero _).mpr hc)
    rw [hf,← mul_assoc,mul_div_cancel₀ _ ((map_ne_zero _).mpr hc)]
  have hC (b : K) : twistB hs hc (const K b) = const K (s b) := by
    apply Subtype.ext
    rw [twistB_val]
    change act (s) _ (C K b) = C K (s b)
    rw [act,RingHom.comp_apply,map_C,rescale_constant]
  have hx : twistB hs hc (parameter K) = const K (c/s c) * parameter K := by
    apply Subtype.ext
    rw [twistB_val]
    change act (s) _ PowerSeries.X = C K _ * PowerSeries.X
    rw [act,RingHom.comp_apply,map_X,rescale_X]
  have ee : (expansion ha).comp (twistB hs hc) =
      (act (s) (c/s c)).comp (expansion ha) := by
    apply expansion_unique (b:=c/s c) ha
    · intro t
      rw [RingHom.comp_apply,hC,expansion_constant,RingHom.comp_apply,expansion_constant,
        act,RingHom.comp_apply,map_C,rescale_constant]
    · rw [RingHom.comp_apply,lin,map_sub,hx,hC,map_sub,map_mul,expansion_constant,
        expansion_parameter,expansion_constant,h,map_mul]
      ring
    · rw [RingHom.comp_apply,expansion_lin,act,RingHom.comp_apply,map_X,rescale_X]
  suffices ee' : (chart ha).comp (twistF hs hc) =
      (turning hc s hs).comp (chart ha) from DFunLike.congr_fun ee' x
  apply IsFractionRing.ringHom_ext (A:=B K)
  intro u
  change chart ha (twistF hs hc (inc K u)) =
    turning hc s hs (chart ha (inc K u))
  rw [twistF_inc,chart_inc,chart_inc,turning_apply]
  exact congrArg (series K) (DFunLike.congr_fun ee u)

theorem over_square {Z : F K →+* W K} {j : A K →+* T K}
    (hj : ∀ x, j (ofF K x) = ofW K (Z x))
    {s : F K →+* F K} {l : W K →+* W K} (he : ∀ x, Z (s x) = l (Z x))
    {j' : A K →+* T K} (hj' : ∀ x, j' (ofF K x) = ofW K (Z x)) :
    ∃ (v : A K →+* A K), (∀ z, v (ofF K z) = ofF K (s z)) ∧
      ∀ z w, j z = ofW K w → j' (v z) = ofW K (l w) := by
  obtain ⟨v,hv⟩ := extend_over (M:=A K) ((ofF K).comp s)
  obtain ⟨m,hm⟩ := extend_over (M:=T K) ((ofW K).comp l)
  change ∀ z, v (ofF K z) = ofF K (s z) at hv
  change ∀ w, m (ofW K w) = ofW K (l w) at hm
  obtain ⟨g,hg⟩ := compare_over (k:=F K) (m.comp j) (j'.comp v) (by
    intro y
    change m (j (ofF K y)) = j' (v (ofF K y))
    rw [hj,hv,hj',he,hm])
  refine ⟨v.comp g.toRingHom,fun z ↦ ?_,fun z w hw ↦ ?_⟩
  · change v (g (algebraMap (F K) (A K) z)) = _
    rw [g.commutes,hv]
  change j' (v (g z)) = _
  exact (hg z).symm.trans ((congrArg m hw).trans (hm w))


end BUFM.Motion.Local
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

open BUFM.Sen BUFM.Sen.Rational
variable {M : ℕ} {χ : S →* ℚ_[p]} {ε : S → ℤ_[p]} {V : OpenSubgroup S} {d₀ : ℝ}
universe w'
variable {ι : Type w'} [Fintype ι] [DecidableEq ι]

namespace Sheet
variable (D : Sheet θ w c)

def Branch (D : Sheet θ w c) (a : K) (z : X → PowerSeries K) : Prop :=
  ∃ (ha : ‖a‖ < 1) (j : A K →+* T K),
    (∀ x, j (ofF K x) = ofW K (chart ha x)) ∧
    ∀ i, j (D.element i) = ofW K (series K (PowerSeries.rescale c (z i)))

theorem compare (hc : c ≠ 0) {z : X → PowerSeries K} (hz : D.Branch a z)
    (s : K →+* K) (hs : ∀ x, ‖s x‖ = ‖x‖) (hf : s (c*a) = c*a)
    {x y : Γ} (hw : ∀ i, w (y • i) = PowerSeries.map (s) (w i))
    (ht : ∀ i, z (x • i) = PowerSeries.map (s) (z i)) :
    ∃ g ∈ θ.range, x = y*g := by
  obtain ⟨ha,i,hi,hz⟩ := hz
  obtain ⟨j,hj,hj'⟩ := commutative_square D.above (turning_centre hc s hs) D.above
  obtain ⟨k,hk,hk'⟩ := over_square hi (turn_chart hc s hs ha hf) hi
  have h₀ (t : X) : j (D.element t) = D.element (y • t) := by
    apply D.mark.injective
    rw [hj' _ _ (D.germs t),D.germs,turning_scale,hw]
  have h₁ (t : X) : k (D.element t) = D.element (x • t) := by
    apply i.injective
    rw [hk' _ _ (hz t),hz,turning_scale,ht]
  obtain ⟨g,hg⟩ := compare_over (k:=F K) k j (by intro t; exact (hk t).trans (hj t).symm)
  refine ⟨θ g,⟨g,rfl⟩,D.detects _ _ ?_⟩
  intro t
  rw [← h₁,hg,D.move,h₀,mul_smul]

theorem at_branch (hc : c ≠ 0) {z : X → PowerSeries K} (hz : D.Branch a z)
    (s : K →+* K) (hs : ∀ x, ‖s x‖ = ‖x‖) (hf : s (c*a) = c*a)
    {x y : Γ} (hw : ∀ i, w (y • i) = PowerSeries.map (s) (w i))
    (ht : ∀ i, z (x • i) = PowerSeries.map (s) (z i))
    (ρ : Γ →* Matrix ι ι ℚ_[p]) (n : ι → ℕ)
    (hy : ∀ i j, i ≠ j → ρ y i j = 0)
    (small : ∀ g ∈ θ.range, ∀ i j, n j ≤ n i → ρ g i j = (1 : Matrix ι ι ℚ_[p]) i j) :
    ∀ i j, n j ≤ n i → ρ x i j = ρ y i j := by
  obtain ⟨g,hg,rfl⟩ := D.compare hc hz s hs hf hw ht
  intro i j h
  rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single i,small g hg i j h,Matrix.one_apply]
  · by_cases e : i = j
    · simp [e]
    simp [e,hy _ _ e]
  · intro k _ hne
    rw [hy _ _ hne.symm,zero_mul]
  · simp
end Sheet

end BUFM.Motion.Local
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

open BUFM.Sen BUFM.Sen.Rational
variable {M : ℕ} {χ : S →* ℚ_[p]} {ε : S → ℤ_[p]} {V : OpenSubgroup S} {d₀ : ℝ}
universe w'
variable {ι : Type w'} [Fintype ι] [DecidableEq ι]

open Filter Topology
def Regular (f : PowerSeries K) : Prop :=
  ∀ᶠ c : K in 𝓝 0, FiniteNorm (PowerSeries.rescale c f)

theorem regular {f : PowerSeries K} (hn : c ≠ 0) (hf : FiniteNorm (PowerSeries.rescale c f)) :
    Regular f := by
  let x : B K := ⟨_,hf⟩
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨‖c‖,norm_pos_iff.mpr hn,?_⟩
  intro y hy
  rw [dist_zero_right] at hy
  have h : ‖y/c‖ ≤ 1 := by rw [norm_div];exact (div_le_one (norm_pos_iff.mpr hn)).mpr hy.le
  have hh := (scaling h x).property
  change FiniteNorm (PowerSeries.rescale (y/c) (PowerSeries.rescale c f)) at hh
  rw [PowerSeries.rescale_rescale,mul_div_cancel₀ _ hn] at hh
  exact hh

namespace Sheet
variable (D : Sheet θ w c)
include D

theorem constant_on {x : X} (hf : FiniteNorm (PowerSeries.rescale c (w x))) (g : G K) :
    w (θ g • x) = w x ∨ c = 0 := by
  by_cases hc : c = 0
  · exact .inr hc
  left
  let f : B K := ⟨_,hf⟩
  have hx : D.element x = ofF K (inc K f) := by
    apply D.mark.injective
    rw [D.germs,D.above,centre_apply]
  have he : D.element (θ g • x) = D.element x := by
    rw [← D.move,hx,g.commutes]
  have h := congrArg D.mark he
  rw [D.germs,D.germs] at h
  have h' := series_inj ((ofW K).injective h)
  ext i
  have hi := congrArg (PowerSeries.coeff K i) h'
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_rescale] at hi
  exact mul_left_cancel₀ (pow_ne_zero i hc) hi

theorem finite_test [CompactSpace Γ] (ho : ∀ x : X, IsOpen {g : Γ | w (g • x) ≠ w x})
    {U : Set Γ} (hU : U ∈ 𝓝 (1:Γ)) :
    ∃ I : Finset X, ∀ g : Γ, (∀ x ∈ I, w (g • x) = w x) → g ∈ U := by
  let E (x : X) := {g : Γ | w (g • x) ≠ w x}
  have cover : (interior U)ᶜ ⊆ ⋃ x, E x := by
    intro g hg
    by_contra e
    apply hg
    have eq : g = 1 := by
      apply D.detects
      intro i
      have hw : w (g • i) = w i := by
        by_contra h
        exact e (Set.mem_iUnion.mpr ⟨i,h⟩)
      apply D.mark.injective
      rw [D.germs,D.germs,one_smul,hw]
    rw [eq]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨I,hI⟩ := isOpen_interior.isClosed_compl.isCompact.elim_finite_subcover E ho cover
  refine ⟨I,fun g hg ↦ ?_⟩
  by_contra h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI (show g ∈ (interior U)ᶜ from fun h' ↦ h (interior_subset h')))
  obtain ⟨hij,hne⟩ := Set.mem_iUnion.mp hi
  exact hne (hg i hij)
end Sheet

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

open BUFM.Sen BUFM.Sen.Rational
variable {M : ℕ} {χ : S →* ℚ_[p]} {ε : S → ℤ_[p]} {V : OpenSubgroup S} {d₀ : ℝ}
universe w'
variable {ι : Type w'} [Fintype ι] [DecidableEq ι]

open Filter Topology
theorem initial [CompactSpace Γ] (j : Scalars L p)
    (hD : Supplied Γ w)
    (ho : ∀ x : X, IsOpen {g : Γ | w (g • x) ≠ w x}) (hr : ∀ x, Regular (w x))
    (N : ℕ) (ρ : Γ →* Matrix ι ι ℚ_[p]) (hρ : ∀ i j, Continuous (fun g ↦ delta ρ g i j)) :
    ∃ (m : ℕ) (θ : G K →* Γ), Nonempty (Sheet θ w ((p:K)^m)) ∧
      ∀ g ∈ θ.range, ∀ i j, Small N (delta ρ g i j) := by
  have h₀ : ∀ᶠ g in 𝓝 (1:Γ), ∀ i j, Small N (delta ρ g i j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
    have h := isOpen_lt (hρ i j).norm (continuous_const (y:=(p:ℝ)^(-(N:ℤ))))
    apply (h.eventually_mem (x:=(1:Γ)) ?_).mono
    · exact fun _ h ↦ le_of_lt h
    change ‖delta ρ 1 i j‖ < _
    simpa [delta] using (zpow_pos hp₀ (-(N:ℤ)))
  obtain ⟨φ,E,_⟩ := hD 1 one_ne_zero (norm_one).le
  obtain ⟨I,hI⟩ := E.finite_test ho (U:={g | ∀ i j, Small N (delta ρ g i j)}) h₀
  have hm : ∀ᶠ c : K in 𝓝 0, ∀ x ∈ I, FiniteNorm (PowerSeries.rescale c (w x)) :=
    (eventually_all_finset I).mpr (fun x _ ↦ hr x)
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hm
  have hp₁ : ‖(p:K)‖ < 1 := by
    rw [← map_natCast j.val,j.norm,padicNormE.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨m,h⟩ := exists_pow_lt_of_lt_one hd hp₁
  have hn := pow_ne_zero m (show (p:K) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  obtain ⟨θ,D,_⟩ := hD ((p:K)^m) hn (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hp₁.le)
  refine ⟨m,θ,⟨D⟩,?_⟩
  rintro _ ⟨g,rfl⟩
  apply hI
  intro x hx
  exact (D.constant_on (hd' (by rw [dist_zero_right,norm_pow];exact h) x hx) g).resolve_right hn

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

universe t
variable {X : Type t} [MulAction Γ X] {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ}
    {w : X → PowerSeries K} {c c' a : K}

open BUFM.Sen BUFM.Sen.Rational
variable {M : ℕ} {χ : S →* ℚ_[p]} {ε : S → ℤ_[p]} {V : OpenSubgroup S} {d₀ : ℝ}
universe w'
variable {ι : Type w'} [Fintype ι] [DecidableEq ι]

/-- Ordinary specialization on one fixed open disc for every marked germ.
The comparison allows any isometric field map preserving the point. -/
theorem ordinary [CompactSpace Γ] (j : Scalars L p) (cyc : Cyclo L ε)
    (R : Roots K p) (hz : R.z ∈ L.K V) (hd : 0 ≤ d₀) (hA : L.Approx d₀)
    (hχ : Continuous χ) (hinf : (Set.range χ).Infinite) (hc : ∀ s, χ s = ↑(ε s))
    (M : ℕ) (σ : S → Γ) (hD : Supplied Γ w)
    (hw : ∀ s x, w (σ s • x) = PowerSeries.map (law L s) (w x))
    (ho : ∀ x : X, IsOpen {g : Γ | w (g • x) ≠ w x}) (hr : ∀ x, Regular (w x))
    (ρ : Γ →* Matrix ι ι ℚ_[p]) (n : ι → ℕ) (hn : ∀ i, n i ≤ M)
    (hρ : ∀ i j, Continuous (fun g ↦ delta ρ g i j))
    (he : ∀ s i j, χ s ^ n i * ρ (σ s) i j = (1 : Matrix ι ι ℚ_[p]) i j) :
    ∃ m : ℕ, ∀ {b : K}, b ≠ 0 → ‖b‖ ≤ ‖(p:K)^m‖ →
      ∀ {θ' : G K →* Γ} (D : Sheet θ' w b),
      ∀ {a : K} {z : X → PowerSeries K}, D.Branch a z →
      ∀ (s : K →+* K), (∀ x, ‖s x‖ = ‖x‖) → s (b*a) = b*a →
      ∀ x y : Γ, (∀ i, w (y • i) = PowerSeries.map (s) (w i)) →
        (∀ i, z (x • i) = PowerSeries.map (s) (z i)) →
        (∀ i j, i ≠ j → ρ y i j = 0) →
        ∀ i j, n j ≤ n i → ρ x i j = ρ y i j := by
  obtain ⟨N,hN⟩ := uniform (ι:=ι) j cyc R hz hd hA hχ hinf hc M σ hD hw
  obtain ⟨m,θ,⟨E⟩,h₀⟩ := initial j hD ho hr N ρ hρ
  have hp₁ : ‖(p:K)‖ < 1 := by
    rw [← map_natCast j.val,j.norm,padicNormE.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hp₀ := pow_ne_zero m (show (p:K) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  refine ⟨m+6,?_⟩
  intro b hb hb' θ' D a z h₁ s hiso hs x y hy hx hy'
  rw [pow_add] at hb'
  have r := hN _ hp₀ (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hp₁.le) E ρ n hn hρ he h₀ hb hb' D
  exact D.at_branch hb h₁ s hiso hs hy hx ρ n hy' r

end BUFM.Motion.Local
end





#print axioms BUFM.Motion.Local.ordinary

