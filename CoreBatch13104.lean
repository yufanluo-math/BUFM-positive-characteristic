import Lean
import Verify
import IntegralTransport


-- CircleAtInfinity
section





/-! # The actual local monodromy operator on the unquotiented pencil -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
namespace Radial
variable {I : Type v} [Finite I] {ζ : I → ℂ}
variable {i : I} {z : ℂ} {t : ℝ}

variable {q : Y → ↥((Set.range ζ)ᶜ)}

def beyond (ζ : I → ℂ) (i : I) : Set ℂ := {z | 1 < (z / ζ i).re}

omit [Finite I] in
theorem half (h : Points ζ) (i : I) :
    Patch (Set.range ζ)ᶜ (beyond ζ i) := by
  have hc : IsLinearMap ℝ fun z : ℂ ↦ (z / ζ i).re :=
    ⟨fun _ _ ↦ by rw [add_div,Complex.add_re],
      fun _ _ ↦ by rw [smul_div_assoc,Complex.smul_re]⟩
  have hu : Continuous (fun z : ℂ ↦ (z / ζ i).re) :=
    Complex.continuous_re.comp (continuous_id.div_const _)
  refine ⟨?_,isOpen_lt continuous_const hu,2 • ζ i,?_,?_⟩
  · rintro _ h' ⟨j,rfl⟩
    apply (not_lt_of_ge ((Complex.re_le_norm _).trans ?_)) h'
    rw [norm_div,h.2,h.2,div_one]
  · change 1 < ((2 • ζ i) / ζ i).re
    rw [two_smul,add_div,div_self (h.nz _),Complex.add_re,Complex.one_re]
    exact lt_add_of_pos_right _ zero_lt_one
  · exact (convex_halfSpace_gt hc 1).starConvex
      (show 1 < ((2 • ζ i) / ζ i).re from by
        rw [two_smul,add_div,div_self (h.nz _),Complex.add_re,Complex.one_re]
        exact lt_add_of_pos_right _ zero_lt_one)

theorem enlarged (h : Points ζ) (hp : IsCoveringMap q) (s : Sheet q (cone ζ i)) :
    ∃ t : Sheet q (beyond ζ i), ∀ a : ↥(cone ζ i),
      s.f a = t.f ⟨a.val,a.prop.1⟩ := by
  let a : ↥(cone ζ i) := ⟨_,h.axis (r:=2) one_lt_two i⟩
  let d : cone ζ i ⊆ beyond ζ i := fun _ hz ↦ hz.1
  obtain ⟨t,ht⟩ := (half h i).through hp (x:=s.f a) (by rw [s.over]; exact d a.prop)
  let r : Sheet q (cone ζ i) :=
    ⟨⟨t.f ∘ Set.inclusion d,t.f.continuous.comp (continuous_inclusion d)⟩,
      fun b ↦ t.over (Set.inclusion d b)⟩
  have e : s = r := by
    apply Sheet.unique hp (h.cuts.side i) (a:=a) (b:=a)
    exact ht.symm.trans (congrArg t.f (Subtype.ext (s.over a)))
  exact ⟨t,fun b ↦ congrArg (fun v ↦ v.f b) e⟩

omit [Finite I] in
theorem meet_edge (h : Points ζ) (hp : IsCoveringMap q) (f : Front ζ i z)
    (hi : (z / ζ i).im ≠ 0) (s : Sheet q (slit ζ)) (r : Sheet q (beyond ζ i))
    (e : ∀ (a : ↥(slit ζ)) (b : ↥(beyond ζ i)), a.val = moved ζ i z 1 →
      b.val = a.val → s.f a = r.f b) :
    s.f ⟨z,f.slit h hi⟩ = r.f ⟨z,f.height⟩ := by
  let L := moved ζ i z '' Set.Ici 0
  have hL : IsPreconnected L :=
    isPreconnected_Ici.image _ (show Continuous (moved ζ i z)
      from continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have d : L ⊆ slit ζ ∩ beyond ζ i := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(f.strip h hi ht).1,?_⟩
    change 1 < (moved ζ i z t / ζ i).re
    rw [along h,Complex.add_re,Complex.ofReal_re]
    exact f.height.trans_le (le_add_of_nonneg_right ht)
  have ha : moved ζ i z 1 ∈ L := ⟨1,Set.mem_Ici.mpr zero_le_one,rfl⟩
  have hm : Meet s r L :=
    ⟨⟨_,(d ha).1⟩,⟨_,(d ha).2⟩,ha,e _ _ rfl rfl⟩
  have hz : z ∈ L := ⟨0,Set.mem_Ici.mpr le_rfl,by rw [moved,zero_smul,add_zero]⟩
  exact hm.everywhere hp hL d ⟨z,hz⟩

omit [Finite I] in
theorem extended (h : Points ζ) (hp : IsCoveringMap q)
    {x : Sheet q (slit ζ)} {s : Sheet q (cone ζ i)} {r : Sheet q (beyond ζ i)}
    (e : ∀ a : ↥(cone ζ i), s.f a = r.f ⟨a.val,a.prop.1⟩)
    (f : Front ζ i z) (hi : (z / ζ i).im ≠ 0)
    {L : Set ℂ} (hL : IsPreconnected L) (hs : L ⊆ slit ζ ∩ cone ζ i)
    (hx : Meet x s L) (hz : moved ζ i z 1 ∈ L) :
    x.f ⟨z,f.slit h hi⟩ = r.f ⟨z,f.height⟩ := by
  refine meet_edge h hp f hi x r ?_
  intro a b ha hb
  exact (congrArg x.f (Subtype.ext ha)).trans
    ((hx.everywhere hp hL hs ⟨_,hz⟩).trans
      ((e _).trans (congrArg r.f (Subtype.ext (hb.trans ha).symm))))

theorem chart (h : Points ζ) (hp : IsCoveringMap q) {w : ℂ}
    (f : Front ζ i z) (g : Front ζ i w)
    (hf : (z / ζ i).im < 0) (hg : 0 < (w / ζ i).im)
    {X : Type w} (b : X ≃ Cuts.Fibre q 0) (x : X) :
    ∃ r : Sheet q (beyond ζ i),
      (h.cuts.mark hp b x).f ⟨z,f.slit h hf.ne⟩ = r.f ⟨z,f.height⟩ ∧
      (h.cuts.mark hp b (h.cuts.meridian hp b i x)).f ⟨w,g.slit h hg.ne'⟩ =
        r.f ⟨w,g.height⟩ := by
  obtain ⟨s,hs,ht⟩ := (h.cuts.meridian_iff hp b i x _).mp rfl
  obtain ⟨r,hr⟩ := enlarged h hp s
  refine ⟨r,extended h hp hr f hf.ne (h.cuts.below i).isPreconnected
    (h.cuts.lower_subset i) hs ?_,extended h hp hr g hg.ne'
    (h.cuts.above i).isPreconnected (h.cuts.upper_subset i) ht ?_⟩
  · refine ⟨f.moves h zero_lt_one,?_⟩
    change (moved ζ i z 1 / ζ i).im < 0
    rwa [along h,Complex.add_im,Complex.ofReal_im,add_zero]
  · refine ⟨g.moves h zero_lt_one,?_⟩
    change 0 < (moved ζ i w 1 / ζ i).im
    rwa [along h,Complex.add_im,Complex.ofReal_im,add_zero]

omit [Finite I] in
theorem along_interval (hp : IsCoveringMap q) {a b : ℝ} (hab : a ≤ b)
    {c : ℝ → ℂ} (hc : Continuous c) (r : Sheet q (beyond ζ i))
    (h : ∀ t ∈ Icc a b, c t ∈ beyond ζ i)
    {F : ℝ → Y} (hf : Continuous F) (e : ∀ t, (q (F t)).val = c t)
    (hb : F b = r.f ⟨c b,h b (right_mem_Icc.mpr hab)⟩) :
    F a = r.f ⟨c a,h a (left_mem_Icc.mpr hab)⟩ := by
  let u : ↥(Icc a b) → ↥(beyond ζ i) := fun t ↦ ⟨c t.val,h _ t.prop⟩
  have hu : Continuous u := (hc.comp continuous_subtype_val).subtype_mk _
  have eq : q ∘ (F ∘ Subtype.val : ↥(Icc a b) → Y) = q ∘ r.f ∘ u :=
    funext fun t ↦ Subtype.ext ((e t.val).trans (r.over (u t)).symm)
  haveI : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have ht := hp.eq_of_comp_eq (hf.comp continuous_subtype_val) (r.f.continuous.comp hu)
    eq ⟨b,right_mem_Icc.mpr hab⟩ hb
  exact congrFun ht ⟨a,left_mem_Icc.mpr hab⟩

end Radial
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Compass
open Analytic.Radial Analytic.Rotation
variable {m : ℕ} [NeZero m] {k : ZMod m}
open Real
variable {z : ℂ} {a x : ℝ}

def phase (x : ℝ) := Complex.exp (x * Complex.I)
def instant (m n : ℕ) := (n : ℝ) * angle m

theorem phase_add (a x : ℝ) : phase (a+x) = phase a * phase x := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem phase_continuous : Continuous phase :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := by simp [phase,Complex.norm_exp]
theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_end : phase (2*π) = 1 := by
  rw [phase,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]

theorem instant_succ (m n : ℕ) : instant m (n+1) = instant m n + angle m := by
  rw [instant,Nat.cast_succ,add_mul,one_mul]; rfl
theorem instant_end (m : ℕ) [NeZero m] : instant m m = 2 * π := by
  rw [instant,angle,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

theorem at_instant (n : ℕ) : phase (instant m n) = ray.{u} m ⟨n⟩ := by
  induction n with
  | zero => simp [phase,instant,ray]
  | succ n ih =>
    rw [instant_succ,phase_add,ih,Nat.cast_succ]
    rw [mul_comm]
    exact ((div_eq_iff ((separated m).nz _)).mp (next.{u} m n)).symm

theorem cosine_pair (x a : ℝ) :
    cos (x-a) + cos x = 2 * cos (a/2) * cos (x - a/2) := by
  have h₁ := Real.cos_sub (x - a/2) (a/2)
  have h₂ := Real.cos_add (x - a/2) (a/2)
  rw [show x - a/2 - a/2 = x-a by ring] at h₁
  rw [sub_add_cancel] at h₂
  rw [h₁,h₂]
  ring

theorem angular_bound (ha : 0 ≤ a) (ha' : a ≤ π) (h : 0 ≤ x) (hx : x ≤ a) :
    1 + cos a ≤ cos (x-a) + cos x := by
  have hb : 0 ≤ cos (a/2) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hu := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (x-a/2))
    (show a/2 ≤ π by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have he := cosine_pair a a
  rw [sub_self,cos_zero,show a - a/2 = a/2 by ring] at he
  rw [cos_abs] at hu
  rw [cosine_pair,he]
  exact mul_le_mul_of_nonneg_left hu (mul_nonneg zero_le_two hb)

theorem before_phase (m : ℕ) [NeZero m] :
    phase (-(angle m)) = ray.{u} m ⟨0-1⟩ := by
  apply mul_right_cancel₀ (show unit m ≠ 0 from (primitive m).ne_zero (NeZero.ne m))
  change phase _ * phase _ = _
  rw [← phase_add,neg_add_cancel,phase_zero,mul_comm (ray _ _),
    ← (div_eq_iff ((separated m).nz _)).mp (next.{u} m (0-1)),sub_add_cancel]
  simp [ray]

theorem axis_phase (m : ℕ) [NeZero m] : axis m = phase (-(angle m)) + 1 := by
  rw [axis,before_phase.{0} m]
  simp [ray]

theorem arc_value (m : ℕ) [NeZero m] (n : ℕ) (T : ℝ) :
    phase (instant m n) * (T • axis m) =
      T • (ray.{u} m ⟨(n:ZMod m)-1⟩ + ray.{u} m ⟨n⟩) := by
  rw [at_instant.{u},axis_phase,before_phase.{u} m,mul_smul_comm,mul_add,mul_one,
    ← compose,← add_sub_assoc,add_zero]

theorem arc_height (m : ℕ) [NeZero m] (n : ℕ) (T t : ℝ) :
    (phase t * (T • axis m) / ray.{u} m ⟨n⟩).re =
      T * (cos (t - instant m n - angle m) + cos (t - instant m n)) := by
  have e : phase t = ray.{u} m ⟨n⟩ * phase (t - instant m n) := by
    rw [← at_instant,← phase_add,add_sub_cancel]
  rw [e,mul_assoc,mul_div_cancel_left₀ _ ((separated m).nz _),
    axis_phase,mul_smul_comm,mul_add,mul_one,← phase_add,← sub_eq_add_neg,
    Complex.smul_re,smul_eq_mul,Complex.add_re]
  simp [phase,Complex.exp_re]

theorem travels (hm : 2 < m) {T : ℝ} (ht : 0 < T)
    (hf : 1 < T * (1 + (unit m).re)) (n : ℕ) (t : ℝ)
    (e : t ∈ Set.Icc (instant m n) (instant m (n+1))) :
    phase t * (T • axis m) ∈ beyond (ray.{u} m) ⟨n⟩ := by
  change 1 < (_ / ray.{u} m ⟨n⟩).re
  rw [arc_height]
  rw [show (unit m).re = cos (angle m) by simp [unit,Complex.exp_re]] at hf
  refine hf.trans_le (mul_le_mul_of_nonneg_left (angular_bound
    (angle_pos m).le (angle_lt hm).le (sub_nonneg.mpr e.1) ?_) ht.le)
  rw [sub_le_iff_le_add',← instant_succ]
  exact e.2

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

variable {b : AlgebraicClosure K →+* ℂ} {B : CoverOn (chosen K m)}
    (P : PointedLine K m) (s : AnalyticAt b m) (h : 2 < m)

open Matrix
namespace Integral
variable {W : Type u} [Fintype W] [DecidableEq W] (V : Integral m W)

variable {q : Position b m}

def readAt (z : ↥(slit (ray.{u} m))) (x : W → ℤ) : V.Y :=
  ((separated m).cuts.mark V.cover V.base x).f z

def Clockwise (M : Matrix W W ℤ) : Prop :=
  ∃ z : ↥(slit (ray.{u} m)), 1 < ‖z.val‖ ∧
    ∀ x, ∃ F : ℝ → V.Y, Continuous F ∧ (∀ t, (V.p (F t)).val = phase t * z.val) ∧
      F (2*π) = V.readAt z x ∧ F 0 = V.readAt z (M *ᵥ x)

omit [Fintype W] [DecidableEq W] in
theorem extend_circle (z : ↥(slit (ray.{u} m))) (hz : 1 < ‖z.val‖) (x : W → ℤ) :
    ∃ F : ℝ → V.Y, Continuous F ∧ (∀ t, (V.p (F t)).val = phase t * z.val) ∧
      F (2*π) = V.readAt z x := by
  let p : ℝ → Plane.{u} m := fun t ↦ ⟨phase t * z.val,by
    rintro ⟨i,hi⟩
    have e := congrArg (fun z : ℂ ↦ ‖z‖) hi
    dsimp only at e
    rw [(separated m).2 i,norm_mul,phase_norm,one_mul] at e
    exact hz.ne e⟩
  have hp : Continuous p := (phase_continuous.mul continuous_const).subtype_mk _
  have e : V.p (V.readAt z x) = p (2*π) := by
    apply Subtype.ext
    change _ = phase (2*π) * z.val
    rw [phase_end,one_mul]
    exact ((separated m).cuts.mark V.cover V.base x).over z
  obtain ⟨f,⟨hf,ho⟩,_⟩ := V.cover.existsUnique_continuousMap_lifts
    ⟨p,hp⟩ (2*π) (V.readAt z x) e
  exact ⟨f,f.continuous,fun t ↦ congrArg Subtype.val (congrFun ho t),hf⟩

def vertex (q : Position b m) (n : ℕ) : ↥(slit (ray.{u} m)) :=
  (q.ordered s h).polygon.vertex n

theorem vertex_value (q : Position b m) (n : ℕ) :
    (vertex s h q n).val = phase (instant m n) * (q.T • axis m) := by
  rw [arc_value.{u}]
  change q.T • (ray.{u} m ⟨(n:ZMod m)-1⟩ + ray.{u} m ⟨n-1+1⟩) = _
  rw [sub_add_cancel]

omit [Fintype W] [DecidableEq W] in
theorem previous (q : Position b m) (n : ℕ)
    {F : ℝ → V.Y} (hc : Continuous F) (hp : ∀ t, (V.p (F t)).val = phase t * (q.T • axis m))
    (x : W → ℤ)
    (e : F (instant m (n+1)) = V.readAt (vertex s h q (n+1)) (V.turn n x)) :
    F (instant m n) = V.readAt (vertex s h q n) x := by
  let A := (q.ordered s h).polygon
  let z := vertex s h q n
  let w := vertex s h q (n+1)
  let i : RootIndex.{u} m := ⟨n⟩
  have f : Front (ray m) i z.val := A.before _
  have hf : (z.val / ray m i).im < 0 := A.below _
  have g : Front (ray m) i w.val := by
    change Front _ _ (A.v ((n+1:ℕ) : ZMod m))
    rw [Nat.cast_succ]
    exact A.after _
  have hg : 0 < (w.val / ray m i).im := by
    change 0 < (A.v ((n+1:ℕ) : ZMod m) / _).im
    rw [Nat.cast_succ]
    exact A.above _
  obtain ⟨r,hr,hr'⟩ := Radial.chart (separated m) V.cover f g hf hg V.base x
  have hab : instant m n ≤ instant m (n+1) := by
    rw [instant_succ]
    exact le_add_of_nonneg_right (angle_pos m).le
  have E : F (instant m (n+1)) = r.f ⟨w.val,g.height⟩ := e.trans hr'
  have he := along_interval V.cover hab (phase_continuous.mul continuous_const) r
    (travels h q.positive q.large n) hc hp
    (E.trans (congrArg r.f (Subtype.ext (vertex_value s h q (n+1)))))
  exact he.trans ((congrArg r.f (Subtype.ext (vertex_value s h q n).symm)).trans hr.symm)
end Integral

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

variable {b : AlgebraicClosure K →+* ℂ} {B : CoverOn (chosen K m)}
    (P : PointedLine K m) (s : AnalyticAt b m) (h : 2 < m)

open Matrix
namespace Integral
variable {W : Type u} [Fintype W] [DecidableEq W] (V : Integral m W)

variable {q : Position b m}

open BUFM.PositiveBG.CharacterPair.Operators
variable {V} {D C : GL W ℤ}

theorem Rotates.reverse (hd : V.Rotates D.val) (hc : ∀ v, V.turn 0 v = C.val *ᵥ v)
    (n : ℕ) (x : W → ℤ) :
    V.turn n ((D ^ n * C⁻¹ * (D ^ n)⁻¹).val *ᵥ x) = x := by
  let v := (C⁻¹ * (D ^ n)⁻¹).val *ᵥ x
  have e := hd.iterate n v
  rw [hc,show D.val ^ n = (D ^ n).val from (Units.val_pow_eq_pow_val _ _).symm] at e
  simp only [v,mulVec_mulVec,← Units.val_mul,← mul_assoc,mul_inv_cancel_right,
    mul_inv_cancel,mul_one,Units.val_one,one_mulVec] at e
  exact e

theorem backwards (s : AnalyticAt b m) (h : 2 < m) (q : Position b m)
    (hd : V.Rotates D.val) (hc : ∀ v, V.turn 0 v = C.val *ᵥ v)
    {F : ℝ → V.Y} (ht : Continuous F) (hp : ∀ t, (V.p (F t)).val = phase t * (q.T • axis m))
    (n : ℕ) (x : W → ℤ) (e : F (instant m n) = V.readAt (vertex s h q n) x) :
    F 0 = V.readAt (vertex s h q 0) ((punctureProduct D C n).val *ᵥ x) := by
  induction n generalizing x with
  | zero =>
    rw [punctureProduct,Units.val_one,one_mulVec]
    simpa only [instant,Nat.cast_zero,zero_mul] using e
  | succ n ih =>
    rw [punctureProduct,Units.val_mul,← mulVec_mulVec]
    apply ih
    apply previous s h V q n ht hp
    rw [hd.reverse hc,e]

theorem clockwise (s : AnalyticAt b m) (h : 2 < m)
    (hd : V.Rotates D.val) (hc : ∀ v, V.turn 0 v = C.val *ᵥ v) :
    V.Clockwise (punctureProduct D C m).val := by
  obtain ⟨q⟩ := exists_position b h
  let z := vertex s h q 0
  have hz : z.val = q.T • axis m := by
    rw [show z.val = _ from vertex_value s h q 0,instant,Nat.cast_zero,zero_mul,phase_zero,one_mul]
  have hn : 1 < ‖z.val‖ :=
    ((q.ordered s h).polygon.before ((0:ℕ) : ZMod m)).exterior (q.view s h).separated
  have he : vertex s h q m = z := Subtype.ext (by
    rw [vertex_value,instant_end,phase_end,one_mul,hz])
  refine ⟨z,hn,fun x ↦ ?_⟩
  obtain ⟨F,ht,hf,he'⟩ := V.extend_circle z hn x
  refine ⟨F,ht,hf,he',?_⟩
  rw [hz] at hf
  apply backwards s h q hd hc ht hf
  rw [instant_end,he,he']
end Integral

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

variable {b : AlgebraicClosure K →+* ℂ} {B : CoverOn (chosen K m)}
    (P : PointedLine K m) (s : AnalyticAt b m) (h : 2 < m)

open Matrix
namespace Integral
variable {W : Type u} [Fintype W] [DecidableEq W] (V : Integral m W)

variable {q : Position b m}

def CircleAt (z : ↥(slit (ray.{u} m))) (M : Matrix W W ℤ) : Prop :=
  ∀ x, ∃ F : ℝ → V.Y, Continuous F ∧ (∀ t, (V.p (F t)).val = phase t * z.val) ∧
      F (2*π) = V.readAt z x ∧ F 0 = V.readAt z (M *ᵥ x)

omit [Fintype W] [DecidableEq W] in
theorem read_injective (z : ↥(slit (ray.{u} m))) : Function.Injective (V.readAt z) := by
  intro x y e
  apply ((separated m).cuts.mark V.cover V.base).injective
  exact Sheet.unique V.cover (separated m).cuts.main _ _ (a:=z) (b:=z) e

variable {V}
theorem CircleAt.unique {z : ↥(slit (ray.{u} m))} {A B : Matrix W W ℤ}
    (hA : V.CircleAt z A) (hB : V.CircleAt z B) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨f,hf,ef,h,h₀⟩ := hA (Pi.single i 1)
  obtain ⟨g,hg,eg,k,k₀⟩ := hB (Pi.single i 1)
  have e : V.p ∘ f = V.p ∘ g :=
    funext fun t ↦ Subtype.ext ((ef t).trans (eg t).symm)
  have eq := V.cover.eq_of_comp_eq hf hg e (2*π) (h.trans k.symm)
  exact V.read_injective z (h₀.symm.trans ((congrFun eq 0).trans k₀))
end Integral

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

namespace Operators
open Meridians.Analytic.Radial

def multiple {I : Type u} {m : ℕ} (a : I → ZMod m) : Set (ZMod m) :=
  {x | ∃ i j, i ≠ j ∧ a i = x ∧ a j = x}

theorem at_most_one {I : Type u} {m : ℕ} (a : I → ZMod m) (h : oneRepeatedValue a)
    (j : ZMod m) : (multiple (fun i ↦ a i + j)).Subsingleton := by
  obtain ⟨b,hb⟩ := h j
  have e : ∀ x ∈ multiple (fun i ↦ a i + j), x = b := by
    rintro x ⟨i,k,hik,hi,hk⟩
    exact hi.symm.trans (hb i k hik (hi.trans hk.symm))
  exact fun x hx y hy ↦ (e x hx).trans (e y hy).symm

/-- Katz's single unipotent block criterion on the circle in the original
complex pencil. The cohomology matrix is specified by analytic continuation. -/
def AtInfinity (O : Operators e hz) (X : Compass.Integral D.m O.W) : Prop :=
  ∀ z : ↥(slit (Compass.ray.{u} D.m)), 1 < ‖z.val‖ →
    ∃ M : Matrix O.W O.W ℤ, X.CircleAt z M ∧
    ∀ a : Slots (labels D e) → ZMod D.m, (∑ i, a i) = 0 →
      (∀ j : ZMod D.m, (multiple (fun i ↦ a i + j)).Subsingleton) →
      Nontrivial (O.rawCharacter a) →
      ∃ T : Module.End Cplx.{u} (O.rawCharacter a),
        (∀ v : O.rawCharacter a, (T v).val =
          (Int.castRingHom Cplx.{u}).mapMatrix M *ᵥ v.val) ∧
        IsNilpotent (T - 1) ∧ finrank Cplx.{u} (LinearMap.ker (T - 1)) = 1

omit [NumberField N] in
theorem AtInfinity.boundary (h : O.AtInfinity X)
    (he : X.Clockwise (punctureProduct O.B O.C D.m).val) : O.boundaryInvariants := by
  obtain ⟨z,hz,hz'⟩ := he
  obtain ⟨M,hM,hm⟩ := h z hz
  have eq : M = (punctureProduct O.B O.C D.m).val := hM.unique hz'
  subst M
  intro a ha h₁ h₂ T hT
  obtain ⟨U,hU,hu,hk⟩ := hm a ha (at_most_one a h₁) h₂
  have e : T = U := LinearMap.ext fun x ↦ Subtype.ext ((hT x).trans (hU x).symm)
  rw [e]
  exact ⟨hu,hk.le⟩
end Operators

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

inductive OddCircular (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddIntegralFibre (s₀.line L D.m) (Y.ops hz) s X Q 2 Z ∧
        OddIntegralZero (s₀.line L D.m) (Y.ops hz) s X Q 2 Z ∧
        OddIntegralMoving (s₀.line L D.m) (Y.ops hz) s X Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddIntegralFibre (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z ∧
        OddIntegralZero (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z ∧
        OddIntegralMoving (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z hn d ∧
        OddIntegralPeriods (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddCircular.transport (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddCircular R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
    OddTransport R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,h₂,h⟩
  exact .sheaves s Y X hd hc
    (hb.boundary (ComplexPoints.Compass.Integral.clockwise s (Hypersurface.slot_dimension D)
      hd hc)) hp h₂ h

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromCircular (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddCircular F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromCircular.transport {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromCircular T H) : OddFromTransport T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddCircular.transport _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCircular (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromTransport.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_circle_at_infinity : Boston.Inertial.{u,u} :=
  torsion_from_integral_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCircular.transport g.2⟩ c' a₀ r e M

theorem away_from_circle_at_infinity : Boston.FiniteImage.{u,u} :=
  away_from_integral_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCircular.transport g.2⟩ c' a₀ r e M

theorem statements_from_circle_at_infinity : Boston.FullResults.{u} :=
  statements_from_integral_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCircular.transport g.2⟩ c' a₀ r e M

theorem witt_from_circle_at_infinity : Deformation.FullWittCorollary.{u} :=
  witt_from_integral_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCircular.transport g.2⟩ c' a₀ r e M
end BUFM.PositiveBG

end



end


-- SpecialStalks
section





/-! # The same finite covers over all smooth parameters -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

variable {E F : Type u} [Field E] [NumberField E] [Algebra L E] [Field F] [NumberField F]
    {u₀ : FieldView L E} {t : E} {ht : t^m ≠ 1}

/-- An étale path from zero to a smooth parameter with specified
transport of constants. -/
structure Between (u₀ : FieldView L E) (t : E) (ht : t^m ≠ 1) where
  send : ∀ B : CoverOn (chosen L m), B.atZero ≃ B.fibre ht
  natural : ∀ {B C : CoverOn (chosen L m)} (f : B ⟶ C) (x : B.atZero),
    send C (push (ht:=initial L m) f x) = push f (send B x)
  constants : ∀ (R : Type u) [Field R] [Algebra L R] [FiniteDimensional L R]
    (i : R →ₐ[L] AlgebraicClosure L)
    (x : (constant (chosen L m) R).atZero),
    (∀ r : R, x ((1:(chosen L m).R) ⊗ₜ[L] r) = i r) →
    ∀ r : R, send _ x ((1:(chosen L m).R) ⊗ₜ[L] r) = u₀.e (i r)

namespace Between

def ofLine (P : PointedLine L m) (u₀ : FieldView L E) (t : E) (ht : t^m ≠ 1) :
    Between u₀ t ht where
  send B := (P.paths.zero.atPoint B).symm.trans ((P.paths.along u₀ t ht).atPoint B)
  natural := by
    intro B C f x
    obtain ⟨y,rfl⟩ := (P.paths.zero.atPoint B).surjective x
    rw [Equiv.trans_apply,Equiv.trans_apply,← P.paths.zero.natural f,Equiv.symm_apply_apply,
      Equiv.symm_apply_apply,Path.natural]
  constants := by
    intro R _ _ _ i x hx r
    obtain ⟨y,rfl⟩ := (P.paths.zero.atPoint _).surjective x
    obtain ⟨j,rfl⟩ := (chart (chosen L m) R).surjective y
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    have e : j = i := by
      ext z
      exact (P.paths.compatible (selfView L) 0 (initial L m) R j z).symm.trans (hx z)
    rw [← e]
    exact P.paths.compatible u₀ t ht R j r

end Between

/-- A finite level of cohomology with its Betti reduction at zero. -/
structure Level (β : AlgebraicClosure L →+* ℂ)
    (X : Compass.Integral m W) (p : ℕ) [Fact p.Prime] (a : ℕ) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  zero : (W → ZMod (p^a)) ≃ (GroundLine.changeBase p (chosen L m) V).atZero
  reduction :
    ∃ f : X.Y → Point (Compass.baseMap β) (GroundLine.changeBase p (chosen L m) V),
      Continuous f ∧ (∀ y, (f y).coord = (X.p y).val) ∧
      ∀ (v : W → ℤ) b, (f (X.base v).val).value b =
        β (zero (Compass.Integral.red (p^a) v) b)

attribute [instance] Level.ring Level.alg Level.finite Level.flat Level.etale

namespace Level
variable (T : Level β V p a)

def label (η : Between u₀ t ht) :=
  T.zero.trans (η.send (GroundLine.changeBase p (chosen L m) T.V))

def action (η : Between u₀ t ht) (g : GK E) :=
  (T.label η).symm.permCongr
    (permutation (GroundLine.changeBase p (chosen L m) T.V) ht g)

def origin (g : GK L) :=
  T.zero.symm.permCongr
    (permutation (GroundLine.changeBase p (chosen L m) T.V) (initial L m) g)

def over (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m) :
    ReductionMap P g₀ h V p a where
  V := T.V
  zero := T.zero
  reduction := by
    unfold Compass.Integral.Compares
    have e : (Compass.standard P g₀ h).b = Compass.baseMap β :=
      (Compass.position P g₀ h).ground_eq
    rw [e]
    exact T.reduction

def columns (g : GK L) := Recovered.columns (T.origin g)
def linear (g : GK L) : Prop := ∀ v, T.origin g v = T.columns g *ᵥ v

def tested
    (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ) : Prop :=
  (∀ g, FrobTest D g → T.linear g) ∧
    T.columns D.τ = (Int.castRingHom (ZMod (p^a))).mapMatrix D.betti ∧
    ∀ z : Frobenius L, z.v ∉ D.exceptional → z.φ⁻¹ ∈ D.U → ∀ t,
      let A := (Int.castRingHom (ZMod (p^a))).mapMatrix (r t)
      Commute (T.columns z.φ⁻¹) A ∧ (T.columns z.φ⁻¹ * A).trace = (D.values z t : ZMod (p^a))

end Level

namespace Level
variable (T : Level β V p a) (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m)

omit [Fintype W] [DecidableEq W] in
theorem at_zero (g : GK L) :
    (T.over P g₀ h).perm g = T.origin g := by
  let B := GroundLine.changeBase p (chosen L m) T.V
  let Y := T.over P g₀ h
  apply Equiv.ext
  intro v
  apply Y.generic.injective
  rw [show Y.generic (Y.perm g v) = P.identify (P.sections.zero g) • Y.generic v from
    permutations_apply Y.generic _ _]
  change P.identify (Paths.via P.identify P.paths.zero g) • Y.generic v =
    Y.generic (T.origin g v)
  rw [Paths.along_path]
  apply (P.paths.zero.atPoint B).injective
  refine (P.paths.zero.acting g (Y.generic v)).trans ?_
  change move g (P.paths.zero.atPoint B ((P.paths.zero.atPoint B).symm (T.zero v))) =
    P.paths.zero.atPoint B ((P.paths.zero.atPoint B).symm
      (T.zero (T.zero.symm (move g (T.zero v)))))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

omit [Fintype W] [DecidableEq W] in
theorem along (u₀ : FieldView L E) (t : E) (ht : t^m ≠ 1) (g : GK E)
    (v w : W → ZMod (p^a))
    (e : T.action (Between.ofLine P u₀ t ht) g v = w) :
    P.identify (P.sections.path u₀ t ht g) • (T.over P g₀ h).generic v =
      (T.over P g₀ h).generic w := by
  let B := GroundLine.changeBase p (chosen L m) T.V
  let Y := T.over P g₀ h
  let η := Between.ofLine P u₀ t ht
  change P.identify (Paths.via P.identify (P.paths.along u₀ t ht) g) • Y.generic v = Y.generic w
  rw [Paths.along_path]
  apply ((P.paths.along u₀ t ht).atPoint B).injective
  refine ((P.paths.along u₀ t ht).acting g (Y.generic v)).trans ?_
  change move g (T.label η v) = T.label η w
  rw [← e]
  exact ((T.label η).apply_symm_apply _).symm

end Level

namespace Level
variable (T : Level β V p a) (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m)

omit [Fintype W] in
theorem columns_eq (g : GK L) :
    (T.over P g₀ h).columns g = T.columns g := by
  unfold ReductionMap.columns columns
  rw [T.at_zero]

omit [Fintype α] [NeZero n] in
theorem transfer (e : T.tested D r) : (T.over P g₀ h).tested D r := by
  unfold ReductionMap.tested ReductionMap.linear
  simp only [T.at_zero,T.columns_eq]
  exact e

omit [Fintype W] [DecidableEq W] in
theorem initial_action (g : GK L) (v w : W → ZMod (p^a))
    (e : T.origin g v = w) :
    P.identify (P.sections.zero g) • (T.over P g₀ h).generic v =
      (T.over P g₀ h).generic w := by
  have he : (T.over P g₀ h).perm g v = w := by rw [T.at_zero,e]
  exact (permutations_apply (C:=P) (T.over P g₀ h).generic _ _).symm.trans
    (congrArg (T.over P g₀ h).generic he)

end Level

/-- The same finite covers are used for every test, point and path. -/
def Levels (β : AlgebraicClosure L →+* ℂ) (V : Compass.Integral m W)
    (p : ℕ) [Fact p.Prime] := ∀ a : ℕ, 0 < a → Level β V p a

namespace Levels
variable (T : Levels β V p)

def fits (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ) : Prop :=
  ∀ a ha, (T a ha).tested D r

def initialTests (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop)
    (J : Matrix W W ℤ) (q : GK L → ℤ_[p]) : Prop :=
  T.fits D r ∧ ∀ a ha g, FrobTest D g → atElement s J q g ((T a ha).columns g)

def atOrigin (g : GK L) (A : Matrix W W ℤ_[p]) : Prop :=
  ∀ a ha v, (T a ha).origin g v = truncation p a A *ᵥ v

def inFibre (η : Between u₀ t ht) (g : GK E) (A : Matrix W W ℤ_[p]) : Prop :=
  ∀ a ha v, (T a ha).action η g v = truncation p a A *ᵥ v

def atPoint (η : Between u₀ t ht) (y : GK F →* GK E)
    (f : (GK F →* Matrix W W ℤ_[p]) → Prop) : Prop :=
  ∃ ρ : GK F →* Matrix W W ℤ_[p], (∀ i j, Continuous fun g ↦ ρ g i j) ∧
    (∀ g, T.inFibre η (y g) (ρ g)) ∧ f ρ

end Levels

namespace Levels
variable {T : Levels β V p}
variable (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m)
omit [Fintype α] [NeZero n] in
theorem initialTests.complex {s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop}
    {J : Matrix W W ℤ} {q : GK L → ℤ_[p]} (e : T.initialTests D r s J q) :
    ComplexFibre D r P g₀ h V s J q := by
  intro a ha
  refine ⟨(T a ha).over P g₀ h, (T a ha).transfer P g₀ h (e.1 a ha),?_⟩
  intro g hg
  rw [Level.columns_eq]
  exact e.2 a ha g hg

omit [Fintype α] [NeZero n] in
theorem atOrigin.complex (s : T.fits D r) {g : GK L} {A : Matrix W W ℤ_[p]}
    (e : T.atOrigin g A) :
    ComplexRead D r P g₀ h V (P.sections.zero g) A := by
  intro a ha
  exact ⟨(T a ha).over P g₀ h, (T a ha).transfer P g₀ h (s a ha),
    fun v ↦ (T a ha).initial_action P g₀ h g _ _ (e a ha v)⟩

omit [Fintype α] [NeZero n] in
theorem inFibre.complex (s : T.fits D r) {g : GK E} {A : Matrix W W ℤ_[p]}
    (e : T.inFibre (Between.ofLine P u₀ t ht) g A) :
    ComplexRead D r P g₀ h V (P.sections.path u₀ t ht g) A := by
  intro a ha
  exact ⟨(T a ha).over P g₀ h, (T a ha).transfer P g₀ h (s a ha),
    fun v ↦ (T a ha).along P g₀ h u₀ t ht g _ _ (e a ha v)⟩

omit [Fintype α] [NeZero n] in
theorem atPoint.complex (s : T.fits D r) {y : GK F →* GK E}
    {f : (GK F →* Matrix W W ℤ_[p]) → Prop}
    (e : T.atPoint (Between.ofLine P u₀ t ht) y f) :
    ComplexTest D r P g₀ h V ((P.sections.path u₀ t ht).comp y) f := by
  obtain ⟨ρ,c,u,g⟩ := e
  exact ⟨ρ,c,⟨∅,Set.finite_empty,fun z _ ↦ (u z.φ⁻¹).complex P g₀ h s⟩,g⟩

end Levels

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

def OddStalkFibre (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (V : OddValues L O) : Prop :=
  T.initialTests V O.a
    (fun g A B ↦ ∃ z b : Slots (labels D e) → rootsOfUnity D.m N,
      (∀ i, actOn g (Q.subfield (z i).val.val) = Q.subfield (b i).val.val) ∧
        O.a z = A ∧ O.a b = B) O.J.val (fun g ↦ ((epsilon L p g) ^ ((2:ℤ)-D.m)).val)

def OddStalkZero (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m, ∃ A,
    T.atOrigin (Q.emb z.φ⁻¹) A ∧
    O.zeroAt (p:=p) A hv

def OddStalkMoving (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1) (η : Between w t ht),
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∃ A : Matrix O.W O.W ℤ_[p], T.inFibre η (Q'.emb z.φ⁻¹) A ∧
            O.movingAt ht' r A

def OddStalkPeriods (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1) (η : Between w t ht),
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        T.atPoint η Q'.emb fun ρ ↦
          IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      (T.atPoint η Q'.emb fun ρ ↦
          IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t)) ∧
        ∀ {V₁ : Curves.Valuation.{u} p} [CharZero V₁.D] (κ : ℤ_[p] ≃+* V₁.D)
          {ξ : V₁.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.atPoint η Q'.emb fun ρ ↦
          IntegralStalk.pointLabel O ρ R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'

variable {T : Levels β X p} (C : PointedLine L D.m) (s₁ : Compass.AnalyticAt β D.m)

omit [NumberField N] [DecidableEq ι] in
theorem OddStalkFibre.integral (h : OddStalkFibre O Q T V) :
    OddIntegralFibre C O s₁ X Q p V :=
  Levels.initialTests.complex C s₁ (slot_dimension D) h

theorem OddStalkZero.integral (s : OddStalkFibre O Q T V) (h : OddStalkZero O Q T) :
    OddIntegralZero C O s₁ X Q p V := by
  intro z hz a
  obtain ⟨A,hA,t⟩ := h z hz a
  exact ⟨A,hA.complex C s₁ (slot_dimension D) s.1,t⟩

omit [NumberField N] in
theorem OddStalkMoving.integral (s : OddStalkFibre O Q T V)
    (hn : Nonreal N) (d : finrank L N = 2) (h : OddStalkMoving O Q T) :
    OddIntegralMoving C O s₁ X Q p V hn d := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro φ hp r
  obtain ⟨A,hd,hf⟩ := h w Q' hH hK hs z hx (Between.ofLine C w z hx) φ hp r
  exact ⟨A,hd.complex C s₁ (slot_dimension D) s.1,hf⟩

variable {R₀ H₀ h₀ P₀}

omit [NumberField N] in
theorem OddStalkPeriods.integral (s : OddStalkFibre O Q T V)
    (hn : Nonreal N) (d : finrank L N = 2) {Y : Ground.Projective.Relative (labels D e) N}
    (b : OddStalkPeriods O Q T R₀ H₀ h₀ P₀ Y) :
    OddIntegralPeriods C O s₁ X Q p V R₀ H₀ h₀ P₀ hn d Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr' hdeg hs t ht
  obtain ⟨hY,hF,hG⟩ := b w Q' hr' hdeg hs t ht (Between.ofLine C w t ht)
  exact ⟨fun u ↦ (hY u).complex C s₁ (slot_dimension D) s.1,
    hF.complex C s₁ (slot_dimension D) s.1,
    fun κ _ hx ↦ (hG κ hx).complex C s₁ (slot_dimension D) s.1⟩
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} {s₁ : Compass.AnalyticAt β m}
    {X : Compass.Integral m C.W} {ht : 2 < m} {b₀ : ZMod m → GL C.W ℤ}

def EvenStalkFibre {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (B : AllCoordinates C) (Z₀ : EvenValues C) : Prop :=
  T.initialTests Z₀ B.a
    (fun g A H ↦ (A = C.J ∧ H = C.J) ∨ ∃ d b : diagonals m (AlgebraicClosure K),
      Coordinates g d b ∧ C.a d = A ∧ C.a b = H) C.Q.val (fun g ↦ ((epsilon K p g) ^ ((2:ℤ)-m)).val)

def EvenStalkMoving {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1) (η : Between Y x hx),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∃ D : Matrix C.W C.W ℤ_[p], T.inFibre η z.φ⁻¹ D ∧
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

def EvenStalkPeriods {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
    Prop :=
  m ∣ p-1 →
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A := (C.stalk (world V)).projector hω (Betti.chosenAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1) (η : Between Y x hx),
    (T.atPoint η (MonoidHom.id (GK L))
        fun ρ ↦ pointPole ρ m x κ.toRingHom A n) ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      T.atPoint η (MonoidHom.id (GK L))
        fun ρ ↦ pointCompletion ρ M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      T.atPoint η (MonoidHom.id (GK L))
        fun ρ ↦ pointFlag ρ m D κ.toRingHom A n v)

variable {T : Levels β X p} (P : PointedLine K m) (s₁ : Compass.AnalyticAt β m) (ht : 2 < m)

theorem EvenStalkFibre.integral (h : EvenStalkFibre T B₀ Z₀) :
    EvenIntegralFibre P s₁ ht X p B₀ Z₀ :=
  Levels.initialTests.complex P s₁ ht h

theorem EvenStalkMoving.integral (s : EvenStalkFibre T B₀ Z₀) {hω : IsPrimitiveRoot ω m}
    (h : EvenStalkMoving (C:=C) T hω) :
    EvenIntegralMoving P s₁ ht X p B₀ Z₀ hω := by
  intro L _ _ _ Y hr x hx z hx' a
  obtain ⟨D,hd,hf⟩ := h Y hr x hx (Between.ofLine P Y x hx) z hx' a
  exact ⟨D,hd.complex P s₁ ht s.1,hf⟩

theorem EvenStalkPeriods.integral (s : EvenStalkFibre T B₀ Z₀)
    {D : ReciprocitySystem.{u}} {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (b : EvenStalkPeriods (C:=C) T D M hω n) :
    EvenIntegralPeriods P s₁ ht X p B₀ Z₀ D M hω n := by
  haveI := (fixedLattice.{u} p).char
  intro he
  dsimp only
  intro L _ _ _ Y hr x hx
  obtain ⟨hu,hs,hg⟩ := b he Y hr x hx (Between.ofLine P Y x hx)
  exact ⟨hu.complex P s₁ ht s.1,fun v ha x₀ ha₀ hm ↦ (hs v ha x₀ ha₀ hm).complex P s₁ ht s.1,
    fun v ha x₀ ha₀ hm ↦ (hg v ha x₀ ha₀ hm).complex P s₁ ht s.1⟩
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

inductive OddStalks (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (Z : OddValues L (Y.ops hz)) (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        OddStalkFibre (Y.ops hz) Q T Z ∧
        OddStalkZero (Y.ops hz) Q T ∧
        OddStalkMoving (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (Z : OddValues L (Y.ops hz)) (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        OddStalkFibre (Y.ops hz) Q T Z ∧
        OddStalkZero (Y.ops hz) Q T ∧
        OddStalkMoving (Y.ops hz) Q T ∧
        OddStalkPeriods (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddStalks.circular (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddStalks R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddCircular R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,⟨Z,T,a,b,c⟩,⟨G,hG,f,k⟩⟩
  refine .sheaves s Y X hd hc hb hp
    ⟨Z,a.integral _ _,b.integral _ _ a,c.integral _ _ a hn d⟩ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨Z',T',a',b',c',d'⟩ := k ℓ g i j
  exact ⟨Z',a'.integral _ _,b'.integral _ _ a',c'.integral _ _ a' hn d,d'.integral _ _ a' hn d⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromStalks (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddStalks F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromStalks.circular {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromStalks T H) : OddFromCircular T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddStalks.circular _ _ _ _ s₀ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

inductive EvenStalks (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.NodalAtOne (Y.ranked hω) (b 0))
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) (Circles.onBetti Y.betti b))
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (Z : EvenValues Y.betti) (T : Levels Y.L.j X p),
        EvenStalkFibre (C:=Y.betti) T (Y.entire hω) Z ∧
        EvenStalkMoving (C:=Y.betti) T hω ∧
        EvenStalkPeriods (C:=Y.betti) T P M hω (Fintype.card ι))

theorem EvenStalks.transport (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenStalks P M m K ι ht dim ho he → EvenTransport P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,X,s₁,b,hω,hv,hr,hn,s,t⟩
  refine .sheaves Y X s₁ b hω hv hr hn s ?_
  intro p hp hl hd
  obtain ⟨Z,T,hZ,hM,hP⟩ := t p hl hd
  exact ⟨Z,hZ.integral _ _ _,hM.integral _ _ _ hZ,hP.integral _ _ _ hZ⟩

def EvenFromStalks (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenStalks Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromStalks.transport (s₀ : AllPoints.{u}) {M : Rational.Models}
    (e : EvenFromStalks.{u} M) : EvenFromTransport s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenStalks.transport _ s₀ _ _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromStalks (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromStalks.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_special_stalks : Boston.Inertial.{u,u} :=
  torsion_from_circle_at_infinity d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromStalks.circular g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromStalks.transport _ e) M

theorem away_from_special_stalks : Boston.FiniteImage.{u,u} :=
  away_from_circle_at_infinity d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromStalks.circular g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromStalks.transport _ e) M

theorem statements_from_special_stalks : Boston.FullResults.{u} :=
  statements_from_circle_at_infinity d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromStalks.circular g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromStalks.transport _ e) M

theorem witt_from_special_stalks : Deformation.FullWittCorollary.{u} :=
  witt_from_circle_at_infinity d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromStalks.circular g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromStalks.transport _ e) M
end BUFM.PositiveBG

end



end
