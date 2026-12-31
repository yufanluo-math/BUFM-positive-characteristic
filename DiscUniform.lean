import DiscKummerClasses
import SpectralEstimate

/-! # From the Sen estimate to a bound on Kummer classes

The scalar bound is uniform in the initial radius, the finite level,
and all twists in the indicated range. The three radius changes are
made independently of the Galois element indexing the eigenrelation.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable {s : K →+* K} (hs : ∀ x, ‖s x‖ = ‖x‖) {c : K} (hc : c ≠ 0)

include hs hc in
theorem phase : ‖c/s c‖ = 1 := by
  rw [norm_div,hs,div_self (norm_ne_zero_iff.mpr hc)]

include hs hc in
theorem shiftedBound (h : Ball D f) :
    Ball D (act s (c/s c) f) := by
  intro i
  rw [coeff_act,norm_mul,norm_pow,phase hs hc,one_pow,one_mul,hs]
  exact h _

def twistB (hs : ∀ x, ‖s x‖ = ‖x‖) (hc : c ≠ 0) : B K →+* B K :=
  ((act s (c/s c)).comp (boundedRing K).subtype).codRestrict _ (by
    rintro ⟨u,d,h⟩
    exact ⟨d,shiftedBound hs hc h⟩)

theorem twistB_val (x : B K) : (twistB hs hc x).val = act s (c/s c) x.val := rfl

theorem Normal.twist {x : B K} (h : Normal x) : Normal (twistB hs hc x) :=
  ⟨shiftedBound hs hc h.1,by rw [twistB_val,constant_act,h.2,map_one]⟩

theorem twistB_inj : Function.Injective (twistB hs hc) := by
  intro x y h
  have nz : c/s c ≠ 0 := norm_ne_zero_iff.mp (by rw [phase hs hc]; exact one_ne_zero)
  apply Subtype.ext
  ext j
  have he := congrArg (fun z : B K ↦ coeff K j z.val) h
  change coeff K j (twistB hs hc x).val = coeff K j (twistB hs hc y).val at he
  rw [twistB_val,twistB_val,coeff_act,coeff_act] at he
  exact s.injective (mul_left_cancel₀ (pow_ne_zero j nz) he)

def twistF (hs : ∀ x, ‖s x‖ = ‖x‖) (hc : c ≠ 0) : F K →+* F K :=
  IsFractionRing.lift (g:=(inc K).comp (twistB hs hc))
    ((inc_inj (K:=K)).comp (twistB_inj hs hc))

theorem twistF_inc (x : B K) :
    twistF hs hc (inc K x) = inc K (twistB hs hc x) := by
  unfold twistF inc
  rw [IsFractionRing.lift_algebraMap]
  rfl

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable {s : K →+* K} (hs : ∀ x, ‖s x‖ = ‖x‖) {c : K} (hc : c ≠ 0)

variable [CompleteSpace K]

theorem action_scale (ha : ‖a‖ ≤ 1) (hn : a ≠ 0) (x : B K) :
    scaling ha (twistB hs hc x) =
      twistB hs (mul_ne_zero hc hn) (scaling ha x) := by
  apply Subtype.ext
  ext i
  rw [scaling_at,twistB_val,twistB_val,scaling_at,coeff_rescale,coeff_act,coeff_act,
    coeff_rescale,map_mul,map_mul,map_pow,← mul_assoc,← mul_pow,← mul_assoc,← mul_pow]
  have sn := (map_ne_zero_iff s s.injective).mpr hn
  have sc := (map_ne_zero_iff s s.injective).mpr hc
  congr 2
  field_simp
  ring

theorem twistF_scale (ha : ‖a‖ ≤ 1) (hn : a ≠ 0) (x : F K) :
    shrink ha hn (twistF hs hc x) =
      twistF hs (mul_ne_zero hc hn) (shrink ha hn x) := by
  suffices h : (shrink ha hn).comp (twistF hs hc) =
      (twistF hs (mul_ne_zero hc hn)).comp (shrink ha hn) from DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A:=B K)
  intro y
  change shrink ha hn (twistF hs hc (inc K y)) =
      twistF hs (mul_ne_zero hc hn) (shrink ha hn (inc K y))
  rw [twistF_inc,shrink_inc,shrink_inc,twistF_inc,action_scale hs hc ha hn]

end BUFM.Motion.Disc
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable {S : Type v} {τ : S → K →+* K} {ψ : S → K}
    {hτ : ∀ s x, ‖τ s x‖ = ‖x‖} {c : K} {hc : c ≠ 0} {q : ℕ}
    {x y : F K}

/-- Transformation law of an eigenclass, before choosing integral representatives. -/
def Eigen (hτ : ∀ s x, ‖τ s x‖ = ‖x‖) (ψ : S → K) (hc : c ≠ 0) (q : ℕ) (x : F K) : Prop :=
  ∀ s, ∃ (e : ℕ) (z : F K), ‖(e:K)-ψ s‖ ≤ ‖(q:K)‖ ∧
    twistF (hτ s) hc x = x^e*z^q

theorem Eigen.shrink [CompleteSpace K] (h : Eigen hτ ψ hc q x)
    (ha : ‖a‖ ≤ 1) (hn : a ≠ 0) :
    Eigen hτ ψ (mul_ne_zero hc hn) q (Disc.shrink ha hn x) := by
  intro s
  obtain ⟨e,z,he,hz⟩ := h s
  refine ⟨e,Disc.shrink ha hn z,he,?_⟩
  rw [← twistF_scale,hz,map_mul,map_pow,map_pow]

theorem Eigen.cancel (h : Eigen hτ ψ hc q (x*y^q)) (hy : y ≠ 0) :
    Eigen hτ ψ hc q x := by
  intro s
  obtain ⟨e,z,he,hz⟩ := h s
  let σ := twistF (hτ s) hc
  refine ⟨e,y^e*z / σ y,he,?_⟩
  have hn : σ y ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hy
  rw [div_pow,mul_pow,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero q hn)).mpr
  rw [pow_right_comm y e q,← mul_assoc,← mul_pow,← map_pow,← map_mul]
  exact hz

theorem Normal.power {x : B K} (h : Normal x) (e : ℕ) : Normal (x^e) := by
  have hv : (x^e).val = x.val ^ e := map_pow (boundedRing K).subtype x e
  unfold Normal
  rw [hv,map_pow,h.2,one_pow]
  refine ⟨?_,rfl⟩
  clear hv
  induction e with
  | zero => rw [pow_zero]; exact unit_bound
  | succ n ih =>
      rw [pow_succ]
      simpa only [one_mul] using ih.mul h.1

end BUFM.Motion.Disc
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K] [IsAlgClosed K] {q : ℕ} {u v : B K} {x : F K}

theorem quotient (hu : Normal u) (hv : Normal v)
    (he : inc K u = inc K v * x^q) :
    ∃ w : B K, Dominant w.val ∧ x^q = inc K w := by
  let y : B K := ⟨v.val⁻¹,_,hv.dom.inv.bound⟩
  have hy : y*v = 1 := Subtype.ext (PowerSeries.inv_mul_cancel _ hv.dom.nz)
  refine ⟨y*u,hv.dom.inv.mul hu.dom,?_⟩
  rw [map_mul,he,← mul_assoc,← map_mul,hy,map_one,one_mul]

theorem regularize (hq : 0 < q) (hu : Normal u) (hv : Normal v)
    (he : inc K u = inc K v * x^q) (ha : ‖a‖ < 1) (hn : a ≠ 0) :
    ∃ w : B K, Dominant w.val ∧ scaling ha.le u = scaling ha.le v * w^q := by
  obtain ⟨w,hw,eq⟩ := quotient hu hv he
  obtain ⟨g,hg,he'⟩ := regular_root hq hw eq ha hn
  refine ⟨g,hg,inc_inj ?_⟩
  rw [← shrink_inc ha.le hn, he,map_mul,map_pow,shrink_inc,he',map_mul,map_pow]

theorem correct {h : K⟦X⟧} (hh : Dominant h)
    (hf : constantCoeff K f = 1) (hg : constantCoeff K g = 1) (he : f = g*h^q) :
    ∃ w : K⟦X⟧, Ball 1 w ∧ constantCoeff K w = 1 ∧ f = g*w^q := by
  have ht := hf
  rw [he,map_mul,hg,one_mul,map_pow] at ht
  refine ⟨_,hh.normalize,?_,?_⟩
  · rw [map_mul,constantCoeff_C,inv_mul_cancel₀ hh.nz]
  rw [mul_pow,← map_pow,inv_pow,ht,inv_one,map_one,one_mul]
  exact he

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable {S : Type v} {τ : S → K →+* K} {ψ : S → K}
    {hτ : ∀ s x, ‖τ s x‖ = ‖x‖} {c : K} {hc : c ≠ 0} {q : ℕ}
    {x y : F K}

variable [CompleteSpace K] [IsAlgClosed K]

theorem Eigen.integral {u : B K} (h : Eigen hτ ψ hc q (inc K u))
    (hq : 0 < q) (hu : Normal u) (ha : ‖a‖ < 1) (hn : a ≠ 0) :
    Equation τ ψ (c*a) q (scaling ha.le u).val := by
  intro s
  obtain ⟨e,z,he,hz⟩ := h s
  rw [twistF_inc,← map_pow] at hz
  obtain ⟨w,hw,eq⟩ := regularize hq (Normal.twist (hτ s) hc hu) (hu.power e) hz ha hn
  rw [action_scale _ _ _ hn, map_pow] at eq
  have heq : act (τ s) (c*a/τ s (c*a)) (scaling ha.le u).val =
      (scaling ha.le u).val ^ e * w.val ^ q := by
    have ht := congrArg (boundedRing K).subtype eq
    rw [map_mul,map_pow,map_pow] at ht
    exact ht
  obtain ⟨v,hv,hv',he'⟩ := correct hw
    (by rw [constant_act,(hu.scale ha.le).2,map_one])
    (by rw [map_pow,(hu.scale ha.le).2,one_pow]) heq
  exact ⟨v,e,hv,hv',he,he'⟩

theorem integral_rep (hx : x ≠ 0) (h : LocallyPower q x) (hq : 0 < q)
    (he : Eigen hτ ψ hc q x) (ha : ‖a‖ < 1) (hn : a ≠ 0) :
    ∃ (u : B K) (z : F K), Normal u ∧ Equation τ ψ (c*a*a) q u.val ∧
      shrink ha.le hn (shrink ha.le hn x) = inc K u * z ^ q := by
  obtain ⟨w,z,hw,hz⟩ := representative hq hx h ha hn
  have h0 : z ≠ 0 := by
    intro e
    rw [e,zero_pow hq.ne',mul_zero] at hz
    exact hx ((map_eq_zero_iff _ (shrink ha.le hn).injective).mp hz)
  have hy := he.shrink ha.le hn
  rw [hz] at hy
  exact ⟨_,shrink ha.le hn z,hw.scale ha.le,(hy.cancel h0).integral hq hw ha hn,
    by rw [hz,map_mul,shrink_inc,map_pow]⟩

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable {S : Type v} {τ : S → K →+* K} {ψ : S → K}
    {hτ : ∀ s x, ‖τ s x‖ = ‖x‖} {c : K} {hc : c ≠ 0} {q : ℕ}
    {x y : F K}

variable [CompleteSpace K] [IsAlgClosed K] {p r d b₀ : ℕ} [Fact p.Prime]

def stepMap (ha : ‖a‖ < 1) (hn : a ≠ 0) :=
  (shrink ha.le hn).comp ((shrink ha.le hn).comp (shrink ha.le hn))

/-- Three changes of radius suffice. The first removes the divisor,
the second gives integral equations for all conjugates at once,
and the third absorbs the denominators in the logarithmic derivative. -/
theorem smaller (comp : Compatible p K) (gap : Gap τ ψ ((p:ℝ)^b₀))
    (hx : x ≠ 0) (h : LocallyPower (p^d) x) (he : Eigen hτ ψ hc (p^d) x)
    (ha : ‖a‖ < 1) (hn : a ≠ 0) (hs : ‖a‖^(p^r) ≤ (p:ℝ)⁻¹) :
    ∃ z : F K, stepMap ha hn x = z ^ (p ^ (d - (b₀+1+r))) := by
  have hq : 0 < p^d := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨u,z,hu,eq,hz⟩ := integral_rep hx h hq he ha hn
  let j := d - (b₀+1+r)
  obtain ⟨g,hg,gb,he'⟩ := extract comp (mul_ne_zero (mul_ne_zero hc hn) hn)
    gap hu.1 hu.2 eq ha.le hs
  let v : B K := ⟨g,_,gb⟩
  have hv : scaling ha.le u = v^(p^j) := Subtype.ext (by
    rw [scaling_at, ← he']
    exact (map_pow (boundedRing K).subtype v (p^j)).symm)
  refine ⟨inc K v * (shrink ha.le hn z)^(p^(d-j)),?_⟩
  change shrink ha.le hn (shrink ha.le hn (shrink ha.le hn x)) = _ ^ (p^j)
  rw [hz,map_mul,map_pow,shrink_inc,hv,map_pow,mul_pow,← pow_mul,← pow_add,
    Nat.sub_add_cancel (Nat.sub_le _ _)]

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

open BUFM.Sen BUFM.Sen.Rational
variable [CompleteSpace K] [IsAlgClosed K] {G : Type v} [Group G] [TopologicalSpace G]
    [ContinuousInv G] [ContinuousMul G] [CompactSpace G] {p : ℕ} [Fact p.Prime]
    {A : Action G K} {V : OpenSubgroup G} {χ : G →* ℚ_[p]}

def law (A : Action G K) (g : G) : K →+* K := (A.act g).toRingHom

theorem isom (A : Action G K) : ∀ g x, ‖law A g x‖ = ‖x‖ := A.norm

theorem uniform (R : Roots K p) (hz : R.z ∈ A.K V) {d₀ : ℝ} (hd : 0 ≤ d₀)
    (hA : A.Approx d₀) (j : Scalars A p)
    (hc : Continuous χ) (hi : (Set.range χ).Infinite) (M : ℕ) :
    ∃ N : ℕ, ∀ (k : ℕ), k ≤ M → ∀ (r d : ℕ) (c a : K) (hc : c ≠ 0) (ha : ‖a‖ < 1)
      (hn : a ≠ 0), ‖a‖^(p^r) ≤ (p:ℝ)⁻¹ →
      ∀ x : F K, x ≠ 0 → LocallyPower (p^d) x →
      Eigen (isom A) (fun s ↦ j.val (χ s)^(k+1)) hc (p^d) x →
        ∃ z : F K, stepMap ha hn x = z ^ (p ^ (d-(N+r))) := by
  obtain ⟨b,hb⟩ := Spectral.simultaneous R hz hd hA j hc hi M
  have comp : Compatible p K := fun l ↦ by rw [← j.norm (l:ℚ_[p]),map_natCast]
  exact ⟨b+1,fun k hk _ _ _ _ _ ha hn h x hx h₁ h₂ ↦
    smaller comp (hb k hk) hx h₁ h₂ ha hn h⟩

end BUFM.Motion.Disc
end



#print axioms BUFM.Motion.Disc.uniform

