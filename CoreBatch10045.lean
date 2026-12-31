import CoreBatch10040
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Analysis.Complex.Basic


-- RedIODEScalar
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


variable {s : Scale P} {f g : P → ℝ → Y} {r b : ℝ} {c : ℂ}

theorem twist_deriv
    (h : ∀ p t, HasDerivAt (f p) (c • f p t + g p t) t) :
    ∀ p t, HasDerivAt (twist c f p) (twist c g p t) t := by
  intro p t
  have hd : HasDerivAt (fun x : ℝ => Complex.exp (-c * x)) (Complex.exp (-c * t) * (-c)) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul (-c)).cexp
  convert hd.smul (h p t) using 1
  simp [twist,smul_add,← smul_smul]

theorem mix {s : Scale P} {C D a b : ℝ} {j k : ℕ} {p : P}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : a ≤ C * s.size j p) (hb : b ≤ D * s.size k p) :
    a + b ≤ (C+D) * s.size (max j k) p := by
  rw [add_mul]
  exact add_le_add
    (ha.trans (mul_le_mul_of_nonneg_left (s.mono (le_max_left _ _) p) hC))
    (hb.trans (mul_le_mul_of_nonneg_left (s.mono (le_max_right _ _) p) hD))

theorem rate_pos (h0 : FiniteOrder s (fun p => f p 0))
    (h : ∀ p t, HasDerivAt (f p) (g p t) t)
    (hg : Rate s g b) (hb : 0 < b) : Rate s f b := by
  obtain ⟨j,C,hC,hf⟩ := h0
  obtain ⟨k,D,hD,hg⟩ := hg
  refine ⟨max j k,C+D/b,add_nonneg hC (div_nonneg hD hb.le),fun p t ht => ?_⟩
  have h1 := compare hb.ne' (h p) (hg p) le_rfl ht
  have h2 := Real.one_le_exp (mul_nonneg hb.le ht)
  have h3 : ‖f p 0‖ ≤ C * s.size j p * Real.exp (b*t) :=
    (hf p).trans (le_mul_of_one_le_right (mul_nonneg hC (s.nonneg _ _)) h2)
  have h4 : ‖f p t - f p 0‖ ≤ D/b * s.size k p * Real.exp (b*t) := by
    refine h1.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
      (mul_nonneg (div_nonneg hD hb.le) (s.nonneg _ _))
  have h5 : ‖f p t‖ ≤ ‖f p 0‖ + ‖f p t - f p 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (f p 0) (f p t - f p 0)
  refine (h5.trans (add_le_add h3 h4)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (mix hC (div_nonneg hD hb.le) le_rfl le_rfl) (Real.exp_pos _).le

theorem rate_neg [CompleteSpace Y] (h0 : FiniteOrder s (fun p => f p 0))
    (h : ∀ p t, HasDerivAt (f p) (g p t) t)
    (hg : Rate s g b) (hb : b < 0) :
    Rate s f b ∨ ∃ L, L ≠ 0 ∧ FiniteOrder s L ∧ ∀ p, Tendsto (f p) atTop (𝓝 (L p)) := by
  obtain ⟨j,C,hC,hf⟩ := h0
  obtain ⟨k,D,hD,hg⟩ := hg
  have hE := div_nonneg hD (neg_nonneg.mpr hb.le)
  choose L hL hbound using fun p => compare_lim (mul_nonneg hD (s.nonneg k p)) hb (h p) (hg p)
  by_cases hZ : L = 0
  · left
    refine ⟨k,D/(-b),hE,fun p t ht => ?_⟩
    simpa only [hZ,Pi.zero_apply,zero_sub,norm_neg,mul_div_right_comm] using hbound p t ht
  right
  refine ⟨L,hZ,⟨max k j,D/(-b)+C,add_nonneg hE hC,fun p => ?_⟩,hL⟩
  have h1 : ‖L p - f p 0‖ ≤ D/(-b) * s.size k p := by
    simpa only [mul_zero,Real.exp_zero,mul_one,mul_div_right_comm] using hbound p 0 le_rfl
  exact (show ‖L p‖ ≤ ‖L p - f p 0‖ + ‖f p 0‖ by
    simpa using norm_add_le (L p - f p 0) (f p 0)).trans (mix hE hC h1 (hf p))

theorem untwist_rate (h : Rate s (twist c f) (b-c.re)) : Rate s f b := by
  obtain ⟨k,C,hC,h⟩ := h
  refine ⟨k,C,hC,fun p t ht => ?_⟩
  rw [norm_untwist c]
  refine (mul_le_mul_of_nonneg_left (h p t ht) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, sub_mul, add_sub_cancel]

theorem scalar_step [CompleteSpace Y] (hf : Rate s f r) (hg : Below s g b)
    (h : ∀ p t, HasDerivAt (f p) (c • f p t + g p t) t) :
    Below s f b ∨ b ≤ c.re ∧ ∃ L, L ≠ 0 ∧ Mode s f c L := by
  obtain ⟨b',hb',hg⟩ := hg
  have h0 := (hf.twist_bound c).atZero
  have h' := twist_deriv h
  rcases lt_or_ge c.re b with hc|hc
  · obtain ⟨d,h₁,h₂⟩ := exists_between (max_lt hc hb')
    exact .inl ⟨d,h₂,untwist_rate (rate_pos h0 h'
      ((hg.mono (max_lt_iff.mp h₁).2.le).twist_bound c)
      (sub_pos.mpr (max_lt_iff.mp h₁).1))⟩
  rcases rate_neg h0 h' (hg.twist_bound c) (sub_neg.mpr (hb'.trans_le hc)) with h1|h1
  · exact .inl ⟨_,hb',untwist_rate h1⟩
  exact .inr ⟨hc,h1⟩


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedIODESystem
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


structure System (s : Scale P) (u : X →ₗ[ℂ] (P → ℝ → Y))
    (A : End ℂ X) (e : X → P → ℝ → Y) : Prop where
  start : ∀ x, Rate s (u x) 0
  diff : ∀ x p t, HasDerivAt (u x p) (u (A x) p t + e x p t) t
  improve : ∀ R, (∀ x, Rate s (u x) R) → ∀ x, Rate s (e x) (R-1)

def Super (s : Scale P) (u : X →ₗ[ℂ] (P → ℝ → Y)) : Prop := ∀ R, ∀ x, Rate s (u x) R

def Leading (s : Scale P) (u : X →ₗ[ℂ] (P → ℝ → Y)) (R : ℝ) (c : ℂ) : Prop :=
  (∀ x, Rate s (u x) R) ∧ R-1 < c.re ∧ ∃ x L, L ≠ 0 ∧ Mode s (u x) c L

variable {s : Scale P} {u : X →ₗ[ℂ] (P → ℝ → Y)} {A : End ℂ X} {e : X → P → ℝ → Y}

def belowSpace (s : Scale P) (u : X →ₗ[ℂ] (P → ℝ → Y)) (b : ℝ) : Submodule ℂ X where
  carrier := { x | Below s (u x) b }
  add_mem' := by
    intro x y hx hy
    change Below s (u (x+y)) b
    rw [map_add]
    exact Below.add hx hy
  zero_mem' := by simpa using Below.zero (Y:=Y) s b
  smul_mem' := by
    intro a x hx
    change Below s (u (a • x)) b
    rw [map_smul]
    exact Below.smul hx a

theorem System.step [CompleteSpace Y] [FiniteDimensional ℂ X] (H : System s u A e)
    {R b : ℝ} (hR : ∀ x, Rate s (u x) R) (hb : R-1 < b) :
    (∀ x, Below s (u x) b) ∨ ∃ c, Leading s u R c := by
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have hm : ⊤ ≤ belowSpace s u b := by
    rw [← A.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun c x hx => ?_
    obtain ⟨k,hk⟩ := Module.End.mem_genEigenspace_top.mp hx
    change Below s (u x) b
    clear hx
    induction k generalizing x with
    | zero =>
        rw [pow_zero, LinearMap.mem_ker,Module.End.one_apply] at hk
        rw [hk,map_zero]
        exact Below.zero _ _
    | succ k ih =>
        let y := (A - c • 1) x
        have hy : y ∈ LinearMap.ker ((A - c • 1) ^ k) := by
          rw [pow_succ,LinearMap.mem_ker,Module.End.mul_apply] at hk
          exact hk
        have hg := (ih y hy).add ((H.improve R hR x).below hb)
        have hd : ∀ p t, HasDerivAt (u x p) (c • u x p t + (u y + e x) p t) t := by
          intro p t
          convert H.diff x p t using 1
          simp [y,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul]
          abel
        rcases scalar_step (hR x) hg hd with h|⟨hc,L,hL,h⟩
        · exact h
        exact False.elim (hn ⟨c,hR,hb.trans_le hc,x,L,hL,h⟩)
  exact fun x => hm (show x ∈ (⊤ : Submodule ℂ X) from Submodule.mem_top)

theorem System.leading [CompleteSpace Y] [FiniteDimensional ℂ X] (H : System s u A e)
    (hn : ¬Super s u) : ∃ R c, Leading s u R c := by
  by_contra h
  have hR : ∀ k : ℕ, ∀ x, Rate s (u x) (-(k:ℝ)/2) := by
    intro k
    induction k with
    | zero => simpa using H.start
    | succ k ih =>
      have hstep := H.step (b:=-((k+1:ℕ):ℝ)/2) ih (by push_cast; linarith)
      exact fun x => (hstep.resolve_right (fun hx => h ⟨_,hx⟩) x).rate
  apply hn
  intro R x
  obtain ⟨k,hk⟩ := exists_nat_gt (-2*R)
  exact (hR k x).mono (by linarith)


end BUFM.Jacquet.Whittaker.Asymptotic
end
#print axioms BUFM.Jacquet.Whittaker.Asymptotic.System.leading

end


-- RedIODEMode
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


variable {s : Scale P} {u : X →ₗ[ℂ] (P → ℝ → Y)} {f g : P → ℝ → Y}
    {c : ℂ} {L M : P → Y}

theorem FiniteOrder.add (hL : FiniteOrder s L) (hM : FiniteOrder s M) : FiniteOrder s (L+M) := by
  obtain ⟨j,C,hC,hL⟩ := hL
  obtain ⟨k,D,hD,hM⟩ := hM
  exact ⟨max j k,C+D,add_nonneg hC hD,fun p =>
    (norm_add_le _ _).trans (mix hC hD (hL p) (hM p))⟩

theorem FiniteOrder.smul (hL : FiniteOrder s L) (a : ℂ) : FiniteOrder s (a • L) := by
  obtain ⟨j,C,hC,hL⟩ := hL
  refine ⟨j, ‖a‖ * C,mul_nonneg (norm_nonneg _) hC,fun p => ?_⟩
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL p) (norm_nonneg _)

theorem Mode.add (hL : Mode s f c L) (hM : Mode s g c M) : Mode s (f+g) c (L+M) := by
  refine ⟨hL.1.add hM.1, fun p => ?_⟩
  unfold twist
  simpa [twist,smul_add] using (hL.2 p).add (hM.2 p)

theorem Mode.smul (hL : Mode s f c L) (a : ℂ) : Mode s (a • f) c (a • L) := by
  refine ⟨hL.1.smul a, fun p => ?_⟩
  unfold twist
  simpa [twist,smul_comm a] using (hL.2 p).const_smul a

theorem Mode.zero (s : Scale P) (c : ℂ) : Mode s (0 : P → ℝ → Y) c 0 :=
  ⟨⟨0,0,le_rfl,fun _ => by simp⟩, fun _ => by unfold twist; simp [tendsto_const_nhds]⟩

theorem Mode.unique (hL : Mode s f c L) (hM : Mode s f c M) : L = M :=
  funext fun p => tendsto_nhds_unique (hL.2 p) (hM.2 p)

theorem Below.mode_zero (hf : Below s f c.re) : Mode s f c 0 := by
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨k,C,hC,h⟩ := h.twist_bound c
  refine ⟨(Mode.zero s c).1,fun p => ?_⟩
  have ht : Tendsto (fun x => C * s.size k p * Real.exp ((r-c.re)*x)) atTop (𝓝 0) := by
    simpa using (exp_vanish (sub_neg.mpr hr)).const_mul (C * s.size k p)
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨0,h p⟩) ht

def graph (s : Scale P) (u : X →ₗ[ℂ] (P → ℝ → Y)) (c : ℂ) : Submodule ℂ (X × (P → Y)) where
  carrier := { z | Mode s (u z.1) c z.2 }
  zero_mem' := by
    change Mode s (u 0) c 0
    rw [map_zero]
    exact Mode.zero _ _
  add_mem' := by
    intro a b ha hb
    change Mode s (u (a.1+b.1)) c (a.2+b.2)
    rw [map_add]
    exact Mode.add ha hb
  smul_mem' := by
    intro a b hb
    change Mode s (u (a • b.1)) c (a • b.2)
    rw [map_smul]
    exact Mode.smul hb a

def modes (s : Scale P) (u : X →ₗ[ℂ] (P → ℝ → Y)) (c : ℂ) : Submodule ℂ (P → Y) :=
  (graph s u c).map (LinearMap.snd _ _ _)

theorem mem_modes : L ∈ modes s u c ↔ ∃ x, Mode s (u x) c L := by
  constructor
  · rintro ⟨⟨x,M⟩,hx,rfl⟩
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact ⟨(x,L),hx,rfl⟩

instance modes.finite [FiniteDimensional ℂ X] : FiniteDimensional ℂ (modes s u c) := by
  let F : graph s u c →ₗ[ℂ] X := (LinearMap.fst _ _ _).comp (graph s u c).subtype
  have hF : Function.Injective F := by
    intro a b he
    change a.val.1 = b.val.1 at he
    have ha : Mode s (u a.val.1) c a.val.2 := a.property
    have hb : Mode s (u b.val.1) c b.val.2 := b.property
    rw [he] at ha
    exact Subtype.ext (Prod.ext he (ha.unique hb))
  letI := FiniteDimensional.of_injective F hF
  unfold modes
  infer_instance


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedIODEEigen
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


theorem simultaneous {I : Type z} [FiniteDimensional ℂ X] [Nontrivial X]
    (T : I → End ℂ X) (comm : ∀ i j x, T i (T j x) = T j (T i x)) :
    ∃ x : X, x ≠ 0 ∧ ∀ i, ∃ a : ℂ, T i x = a • x := by
  let stable := fun E : Submodule ℂ X => E ≠ ⊥ ∧ ∀ i x, x ∈ E → T i x ∈ E
  have hs : ∃ d : ℕ, ∃ E : Submodule ℂ X, stable E ∧ finrank ℂ E = d :=
    ⟨_,⊤,⟨top_ne_bot,fun _ _ _ => Submodule.mem_top⟩,rfl⟩
  obtain ⟨E,hE,hD⟩ := Nat.find_spec hs
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE.1
  letI : Nontrivial E := ⟨⟨⟨x,hx⟩,0,fun h => hx' (congrArg Subtype.val h)⟩⟩
  refine ⟨x,hx', fun i => ?_⟩
  let A : End ℂ E := (T i).restrict (hE.2 i)
  obtain ⟨a,ha⟩ := A.exists_eigenvalue
  obtain ⟨y,hy⟩ := ha.exists_hasEigenvector
  let F := E ⊓ (T i).eigenspace a
  have hF : stable F := by
    constructor
    · intro he
      have hyF : y.val ∈ F :=
        ⟨y.property,Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hy.apply_eq_smul)⟩
      exact hy.2 (Subtype.ext ((Submodule.mem_bot _).mp (he.le hyF)))
    intro j z hz
    refine ⟨hE.2 _ _ hz.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [comm,Module.End.mem_eigenspace_iff.mp hz.2,map_smul]
  have hFE : F = E :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (hD.trans_le (Nat.find_min' hs ⟨F,hF,rfl⟩))
  exact ⟨a,Module.End.mem_eigenspace_iff.mp ((show x ∈ F from hFE.ge hx).2)⟩

variable {s : Scale P} {u : X →ₗ[ℂ] (P → ℝ → Y)} {f : P → ℝ → Y} {c : ℂ}
    {L : P → Y} {R : ℝ}

def Controlled (s : Scale P) (T : P → P) : Prop :=
  ∀ k, ∃ j C, 0 ≤ C ∧ ∀ p, s.size k (T p) ≤ C * s.size j p

def Stable (s : Scale P) (u : X →ₗ[ℂ] (P → ℝ → Y)) (R : ℝ) (T : P → P) : Prop :=
  ∀ x, ∃ y, Rate s ((u x) ∘ T - u y) (R-1)

theorem FiniteOrder.comp (h : FiniteOrder s L) {T : P → P} (hT : Controlled s T) :
    FiniteOrder s (L ∘ T) := by
  obtain ⟨k,C,hC,h⟩ := h
  obtain ⟨j,D,hD,h'⟩ := hT k
  exact ⟨j,C*D,mul_nonneg hC hD,fun p =>
    (h (T p)).trans ((mul_le_mul_of_nonneg_left (h' p) hC).trans_eq (mul_assoc _ _ _).symm)⟩

theorem Rate.comp (h : Rate s f R) {T : P → P} (hT : Controlled s T) :
    Rate s (f ∘ T) R := by
  obtain ⟨k,C,hC,h⟩ := h
  obtain ⟨j,D,hD,h'⟩ := hT k
  exact ⟨j,C*D,mul_nonneg hC hD,fun p t ht =>
    (h (T p) t ht).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (h' p) hC).trans_eq (mul_assoc _ _ _).symm)
      (Real.exp_pos _).le)⟩

theorem Mode.comp (h : Mode s f c L) {T : P → P} (hT : Controlled s T) :
    Mode s (f ∘ T) c (L ∘ T) := ⟨h.1.comp hT,fun p => h.2 _⟩

theorem modes.stable (hc : R-1 < c.re) {T : P → P} (hT : Controlled s T)
    (hs : Stable s u R T) (hL : L ∈ modes s u c) : L ∘ T ∈ modes s u c := by
  obtain ⟨x,hx⟩ := mem_modes.mp hL
  obtain ⟨y,hy⟩ := hs x
  have hh := (hx.comp hT).add (((hy.below hc).mode_zero).smul (-1))
  refine mem_modes.mpr ⟨y,?_⟩
  simpa using hh

theorem Leading.eigen [FiniteDimensional ℂ X] (h : Leading s u R c)
    {I : Type z} (T : I → P → P) (comm : ∀ i j p, T i (T j p) = T j (T i p))
    (hT : ∀ i, Controlled s (T i)) (hs : ∀ i, Stable s u R (T i)) :
    ∃ L ∈ modes s u c, L ≠ 0 ∧ ∀ i, ∃ a : ℂ, ∀ p, L (T i p) = a • L p := by
  obtain ⟨_,hc,x,M,hM,hm⟩ := h
  let D := modes s u c
  have hM' : M ∈ D := mem_modes.mpr ⟨x,hm⟩
  letI : Nontrivial D := ⟨⟨⟨M,hM'⟩,0,fun he => hM (congrArg Subtype.val he)⟩⟩
  let F : I → End ℂ D := fun i =>
    { toFun := fun L => ⟨L.val ∘ T i,modes.stable hc (hT i) (hs i) L.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : ∀ i j x, F i (F j x) = F j (F i x) :=
    fun i j x => Subtype.ext (funext fun p => congrArg x.val (comm j i p))
  obtain ⟨L,hL,h'⟩ := simultaneous F hF
  refine ⟨L.val,L.property,fun he => hL (Subtype.ext he),fun i => ?_⟩
  obtain ⟨a,ha⟩ := h' i
  exact ⟨a,fun p => congrArg (fun z : D => z.val p) ha⟩


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedIODEReverse
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


theorem reverse {f f' : ℝ → Y} {a t K : ℝ} (ht : a ≤ t)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, a ≤ s → ‖f' s‖ ≤ K * ‖f s‖) :
    ‖f a‖ ≤ ‖f t‖ * Real.exp (K * (t-a)) := by
  let u := fun s => f (t-s)
  have hu : ∀ s, HasDerivAt u (-(f' (t-s))) s := by
    intro s
    simpa [u,Function.comp_def] using
      (hd (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  have h1 : ContinuousOn u (Icc 0 (t-a)) :=
    (continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt).continuousOn
  have h2 : ‖u 0‖ ≤ ‖f t‖ := by simp [u]
  have h3 : ∀ s ∈ Ico 0 (t-a), ‖-f' (t-s)‖ ≤ K * ‖u s‖ + 0 := by
    intro s hs
    rw [norm_neg,add_zero]
    exact hb _ (by linarith [hs.2])
  have h4 := norm_le_gronwallBound_of_norm_deriv_right_le h1
    (fun s _ => (hu s).hasDerivWithinAt) h2 h3 (t-a) ⟨sub_nonneg.mpr ht, le_rfl⟩
  simpa only [u,sub_sub_cancel,sub_zero,gronwallBound_ε0] using h4

def Flat (f : ℝ → Y) : Prop := ∀ r : ℝ, ∃ C, 0 ≤ C ∧
    ∀ t, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (r * t)

theorem Flat.vanish {f f' : ℝ → Y} {a K : ℝ} (h : Flat f)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, a ≤ s → ‖f' s‖ ≤ K * ‖f s‖) :
    f a = 0 := by
  obtain ⟨C,_,hC⟩ := h (-K-1)
  have hE : Tendsto (fun t => C * Real.exp (-(K*a)) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * Real.exp (-(K*a)))
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hE
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (0:ℝ)] with t ht ht'
  refine (reverse ht hd hb).trans
    ((mul_le_mul_of_nonneg_right (hC t ht') (Real.exp_pos _).le).trans_eq ?_)
  simp only [mul_assoc, ← Real.exp_add]
  ring_nf

theorem Flat.pi {I : Type*} [Fintype I] {F : ℝ → I → Y}
    (h : ∀ i, Flat fun t => F t i) : Flat F := by
  intro r
  choose C hC h using fun i => h i r
  obtain ⟨D,hD⟩ := Finite.exists_le C
  refine ⟨max D 0,le_max_right _ _,fun t ht =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right D 0) (Real.exp_pos _).le)).mpr ?_⟩
  exact fun i => (h i t ht).trans (mul_le_mul_of_nonneg_right
    ((hD i).trans (le_max_left _ _)) (Real.exp_pos _).le)

theorem Super.flat {s : Scale P} {u : X →ₗ[ℂ] (P → ℝ → Y)} (h : Super s u)
    (x : X) (p : P) : Flat (u x p) := by
  intro r
  obtain ⟨k,C,hC,hx⟩ := h r x
  exact ⟨C * s.size k p,mul_nonneg hC (s.nonneg _ _),hx p⟩


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedIODEMajorant
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


variable {Z : Type z} [NormedAddCommGroup Z] {F : ℝ → Z} {f g : ℝ → Y} {a : ℝ}

def Maj (a : ℝ) (F : ℝ → Z) (f : ℝ → Y) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ t, a ≤ t → ‖f t‖ ≤ K * ‖F t‖

theorem Maj.zero (a : ℝ) (F : ℝ → Z) : Maj a F (0 : ℝ → Y) :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

theorem Maj.add (hf : Maj a F f) (hg : Maj a F g) : Maj a F (f+g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun t ht => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf t ht) (hg t ht))

theorem Maj.smul (hf : Maj a F f) (c : ℂ) : Maj a F (c • f) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨‖c‖ * C,mul_nonneg (norm_nonneg _) hC,fun t ht => ?_⟩
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)

theorem Maj.sum {I : Type*} (S : Finset I) (G : I → ℝ → Y)
    (h : ∀ i ∈ S, Maj a F (G i)) : Maj a F (∑ i ∈ S, G i) := by
  induction S using Finset.induction with
  | empty => simp [Maj.zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Maj.basis {I : Type*} [Fintype I] (b : Basis I ℂ X) (T : X →ₗ[ℂ] (ℝ → Y))
    (h : ∀ i, Maj a F (T (b i))) (x : X) : Maj a F (T x) := by
  conv_rhs => rw [← b.sum_repr x,map_sum]
  exact Maj.sum _ _ (fun i _ => by rw [map_smul];exact (h i).smul _)

theorem Maj.coord {I : Type*} [Fintype I] (G : ℝ → I → Y) (i : I) :
    Maj a G (fun t => G t i) := ⟨1,zero_le_one,fun t _ => by simpa using norm_le_pi_norm (G t) i⟩

theorem Maj.pi {I : Type*} [Fintype I] {G : ℝ → I → Y}
    (h : ∀ i, Maj a F (fun t => G t i)) : Maj a F G := by
  choose C hC h using h
  obtain ⟨D,hD⟩ := Finite.exists_le C
  refine ⟨max D 0,le_max_right _ _,fun t ht =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right D 0) (norm_nonneg _))).mpr ?_⟩
  exact fun i => (h i t ht).trans (mul_le_mul_of_nonneg_right
    ((hD i).trans (le_max_left _ _)) (norm_nonneg _))

theorem Maj.vanish {f : ℝ → Y} (hf : Flat f)
    (hd : ∀ t, HasDerivAt f (g t) t) (hm : Maj a f g) : f a = 0 := by
  obtain ⟨_,_,h⟩ := hm
  exact hf.vanish hd h

theorem Maj.root {v : ℝ → Y} (hf : Maj a F f) (hg : Maj a F g)
    {m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (he : ∀ t, (1-Real.exp (-2*m*t)) • v t =
      -(Real.exp (-m*t) • f t) - Real.exp (-2*m*t) • g t) : Maj a F v := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  let ε := 1-Real.exp (-2*m*a)
  have hε : 0 < ε := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    have h := mul_pos hm ha; linarith))
  refine ⟨(C+D)/ε,div_nonneg (add_nonneg hC hD) hε.le,fun t ht => ?_⟩
  have h1 : ε ≤ 1-Real.exp (-2*m*t) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith))) _
  have h2 : Real.exp (-m*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ha.le.trans ht))
  have h3 : Real.exp (-2*m*t) ≤ 1 := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm,add_mul]
  refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
  rw [← Real.norm_of_nonneg (hε.le.trans h1),← norm_smul,he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) h2).trans (hf _ ht))
    ((mul_le_of_le_one_left (norm_nonneg _) h3).trans (hg _ ht))


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedIODENonflat
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


variable [AddCommGroup P] [Module ℂ P] {s : Scale P} {u : X →ₗ[ℂ] (P → ℝ → Y)}
    {A : End ℂ X} {e : X → P → ℝ → Y}

def Bilinear (u : X →ₗ[ℂ] (P → ℝ → Y)) : Prop :=
  ∀ x, ∃ l : P →ₗ[ℂ] (ℝ → Y), ∀ p, l p = u x p

def Radial (a : ℝ) (u : X →ₗ[ℂ] (P → ℝ → Y)) (e : X → P → ℝ → Y)
    (Q : Submodule ℂ P) : Prop :=
  ∀ {J : Type (max u w)} [Fintype J] {F : ℝ → J → Y},
    (∀ x p, p ∈ Q → Maj a F (u x p)) → ∀ x p, p ∈ Q → Maj a F (e x p)

theorem System.nonflat [FiniteDimensional ℂ X] (H : System s u A e) (hb : Bilinear u)
    {a : ℝ} (Q : Submodule ℂ P) [FiniteDimensional ℂ Q] (hR : Radial a u e Q)
    {x : X} {p : P} (hp : p ∈ Q) (hne : u x p a ≠ 0) : ¬Super s u := by
  intro hs
  let b := Module.finBasis ℂ X
  let d := Module.finBasis ℂ Q
  let J := ULift.{max u w} (Fin (finrank ℂ X) × Fin (finrank ℂ Q))
  let F : ℝ → J → Y := fun t l => u (b l.down.1) (d l.down.2).val t
  let G : ℝ → J → Y :=
    fun t l => (u (A (b l.down.1)) + e (b l.down.1)) (d l.down.2).val t
  have hM : ∀ y p, p ∈ Q → Maj a F (u y p) := by
    intro y q hq
    let T : X →ₗ[ℂ] (ℝ → Y) := (LinearMap.proj q).comp u
    apply Maj.basis (F:=F) (a:=a) b T _ y
    intro i
    obtain ⟨L,hL⟩ := hb (b i)
    change Maj a F (u (b i) q)
    rw [← hL]
    apply Maj.basis (F:=F) (a:=a) d (L.comp Q.subtype) _ ⟨q,hq⟩
    intro j
    rw [LinearMap.comp_apply,hL]
    exact Maj.coord F ⟨(i,j)⟩
  have hd : ∀ t, HasDerivAt F (G t) t :=
    fun t => hasDerivAt_pi.mpr fun l => H.diff _ _ _
  have hG : Maj a F G := Maj.pi fun l =>
    (hM _ _ (d l.down.2).property).add (hR hM _ _ (d l.down.2).property)
  have hF : Flat F := Flat.pi fun l => hs.flat _ _
  have hZ := Maj.vanish hF hd hG
  obtain ⟨C,_,hm⟩ := hM x p hp
  have hz := hm a le_rfl
  rw [hZ,norm_zero,mul_zero] at hz
  exact hne (norm_le_zero_iff.mp hz)


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedIODEDecay
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


variable {s : Scale P} {u : X →ₗ[ℂ] (P → ℝ → Y)} {f g : P → ℝ → Y}
    {c : ℂ} {L : P → Y} {R : ℝ}

theorem Rate.shrink (hf : Rate s f R) {m : ℝ} (hm : 1 ≤ m) :
    Rate s (fun p t => Real.exp (-m*t) • f p t) (R-1) := by
  obtain ⟨k,C,hC,hf⟩ := hf
  refine ⟨k,C,hC,fun p t ht => ?_⟩
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hf p t ht) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (s.nonneg _ _))
  rw [Real.exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) ht

theorem Rate.root (hf : Rate s f R) {m : ℝ} (hm : 1 ≤ m)
    {D : P → P} (hD : Controlled s D)
    (he : ∀ p t, g p t = -(Real.exp (-m*t) • f (D p) t)) : Rate s g (R-1) := by
  have h : g = -(fun p t => Real.exp (-m*t) • (f ∘ D) p t) := funext fun p => funext (he p)
  rw [h]
  exact ((hf.comp hD).shrink hm).neg

theorem Mode.killed (h : Mode s f c L) (hc : R-1 < c.re)
    {D : P → P} (hD : Rate s (f ∘ D) (R-1)) : ∀ p, L (D p) = 0 :=
  fun p => tendsto_nhds_unique (h.2 (D p)) ((hD.below hc).mode_zero.2 p)

theorem Mode.map_add [AddCommGroup P] [Module ℂ P]
    {x : X} (h : Mode s (u x) c L) (hb : Bilinear u) (p q : P) :
    L (p+q) = L p + L q := by
  obtain ⟨l,hl⟩ := hb x
  refine tendsto_nhds_unique (h.2 _) ?_
  convert (h.2 p).add (h.2 q) using 1
  funext t
  rw [twist,←hl,l.map_add,Pi.add_apply,smul_add,hl,hl]
  rfl

theorem Mode.map_smul [AddCommGroup P] [Module ℂ P]
    {x : X} (h : Mode s (u x) c L) (hb : Bilinear u) (a : ℂ) (p : P) :
    L (a • p) = a • L p := by
  obtain ⟨l,hl⟩ := hb x
  refine tendsto_nhds_unique (h.2 _) ?_
  convert (h.2 p).const_smul a using 1
  funext t
  rw [twist,←hl,l.map_smul,Pi.smul_apply,smul_comm,hl]
  rfl

def Mode.linear [AddCommGroup P] [Module ℂ P]
    {x : X} (h : Mode s (u x) c L) (hb : Bilinear u) : P →ₗ[ℂ] Y where
  toFun := L
  map_add' := h.map_add hb
  map_smul' := h.map_smul hb

theorem Mode.intertwine {D : P → P} {U : Y →L[ℂ] Y} (h : Mode s f c L)
    (he : ∀ p t, f (D p) t = U (f p t)) (p : P) : L (D p) = U (L p) := by
  refine tendsto_nhds_unique (h.2 _) ?_
  convert U.continuous.continuousAt.tendsto.comp (h.2 p) using 1
  funext t
  rw [Function.comp_apply,twist,twist,he,U.map_smul]


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedITModulus
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory MeasureTheory.Measure
open scoped NNReal
variable [LocallyCompactSpace G] [SigmaCompactSpace G]

lemma modular_equiv (e : G ≃ₜ* G) (g : G) :
    modularCharacterFun (e g) = modularCharacterFun g := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ := (Measure.haar : Measure G)
  have hm : Measurable e := e.continuous.measurable
  have he : (μ.map e).map (· * e g) = (μ.map (· * g)).map e := by
    rw [Measure.map_map (measurable_id'.mul_const _) hm,
      Measure.map_map hm (measurable_id'.mul_const _)]
    congr 1
    exact funext fun x => (map_mul e x g).symm
  rw [map_right_mul_eq_modularCharacterFun_smul μ g,Measure.map_smul] at he
  rw [modularCharacterFun_eq_haarScalarFactor (μ.map e)]
  simp only [he,haarScalarFactor_smul,haarScalarFactor_self,smul_eq_mul,mul_one]

lemma modular_one_of_inverse {g : G} (he : modularCharacterFun g⁻¹ = modularCharacterFun g) :
    modularCharacterFun g = 1 := by
  have h : modularCharacterFun g * modularCharacterFun g = 1 := by
    have h := modularCharacterFun_map_mul g⁻¹ g
    rwa [inv_mul_cancel,modularCharacterFun_map_one,he,eq_comm] at h
  rcases lt_trichotomy (modularCharacterFun g) 1 with h₁|h₁|h₁
  · exact False.elim ((mul_lt_one_of_nonneg_of_lt_one_left (zero_le _) h₁ h₁.le).ne h)
  · exact h₁
  exact False.elim ((one_lt_mul_of_lt_of_le h₁ h₁.le).ne' h)

lemma modular_reciprocal (e : G ≃ₜ* G) {g : G} (he : e g = g⁻¹) :
    modularCharacterFun g = 1 := modular_one_of_inverse (he ▸ modular_equiv e g)

lemma modular_reversed {g b : G} (hb : b*g = g⁻¹*b) : modularCharacterFun g = 1 := by
  apply modular_one_of_inverse
  apply mul_left_cancel₀ (modularCharacterFun_pos b).ne'
  rw [mul_comm,← modularCharacterFun_map_mul,← modularCharacterFun_map_mul,hb]

lemma right_haar [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegular] (h : ∀ g : G, modularCharacterFun g = 1) :
    μ.IsMulRightInvariant :=
  ⟨fun g => by rw [map_right_mul_eq_modularCharacterFun_smul,h,one_smul]⟩


end BUFM.Jacquet.Whittaker.Tests
end

end
