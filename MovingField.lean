import MovingSheets
import Mathlib.Algebra.CharP.Lemmas

/-! # Change of universe and nontriviality at all depths of the cyclotomic action -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Raise
open BUFM.Sen BUFM.Sen.Rational
open scoped Classical
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {K : Type} [NormedField K] {S : Type v} [Group S] [TopologicalSpace S] {p : ℕ} [Fact p.Prime]

def FieldCopy (K : Type) : Type u := ULift.{u} K
instance instF : NormedField (FieldCopy.{u} K) :=
  NormedField.induced (ULift.{u} K) K ULift.ringEquiv ULift.ringEquiv.injective

def up : K ≃+* FieldCopy.{u} K := ULift.ringEquiv.symm

theorem norm_up (x : K) : ‖up.{u} x‖ = ‖x‖ := rfl

def equivalence : K ≃ᵢ FieldCopy.{u} K :=
  ⟨up.toEquiv,isometry_iff_dist_eq.mpr (fun _ _ ↦ rfl)⟩

instance cp [CompleteSpace K] : CompleteSpace (FieldCopy.{u} K) :=
  equivalence.completeSpace_iff.mp inferInstance
instance ultra [IsUltrametricDist K] : IsUltrametricDist (FieldCopy.{u} K) :=
  ⟨fun x y z ↦ IsUltrametricDist.dist_triangle_max ((up.{u} (K:=K)).symm x)
    (up.symm y) (up.symm z)⟩
instance char [CharZero K] : CharZero (FieldCopy.{u} K) :=
  up.symm.toRingHom.charZero

instance algClosed [IsAlgClosed K] : IsAlgClosed (FieldCopy.{u} K) := by
  apply IsAlgClosed.of_exists_root
  intro P _ hi
  let e : FieldCopy.{u} K ≃+* K := up.symm
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P.map e.toRingHom)
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hi).ne')
  refine ⟨e.symm x,e.injective ?_⟩
  rw [map_zero]
  change e.toRingHom (P.eval (e.symm x)) = _
  rw [← Polynomial.eval₂_at_apply,← Polynomial.eval_map]
  change (P.map e.toRingHom).eval (e (e.symm x)) = _
  rwa [e.apply_symm_apply]

end BUFM.Motion.Raise
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Raise
open BUFM.Sen BUFM.Sen.Rational
open scoped Classical
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {K : Type} [NormedField K] {S : Type v} [Group S] [TopologicalSpace S] {p : ℕ} [Fact p.Prime]

variable (L : BUFM.Sen.Action S K)

def action : BUFM.Sen.Action S (FieldCopy.{u} K) where
  act s := (up.symm.trans (L.act s)).trans up
  unit x := congrArg up (L.unit (up.symm x))
  comp g h x := congrArg up (L.comp g h (up.symm x))
  norm g x := L.norm g (up.symm x)
  detect U g h := L.detect U g (fun x hx ↦ up.injective
    (h (up x) (fun r hr ↦ congrArg up (hx r hr))))
  lift x hx := by
    obtain ⟨y,hy,he⟩ := L.lift (up.symm x) hx
    exact ⟨up y,fun g ↦ congrArg up (hy g),he⟩
  small := by
    obtain ⟨x,hx,hn,hp⟩ := L.small
    exact ⟨up x,fun g ↦ congrArg up (hx g),(map_ne_zero _).mpr hn,hp⟩
  gap U := by
    obtain ⟨d,hd,h⟩ := L.gap U
    exact ⟨d,hd,fun x hx hn hp ↦ h (up.symm x)
      (fun g hg ↦ congrArg up.symm (hx g hg)) ((map_ne_zero _).mpr hn) hp⟩

theorem accuracy {d : ℝ} (h : L.Approx d) : (action.{u} L).Approx d := by
  intro U x r hr
  obtain ⟨y,hy,he⟩ := h U (up.symm x) r hr
  exact ⟨up y,(fun g hg ↦ congrArg up (hy g hg)),he⟩

def scalar (j : Scalars L p) : Scalars (action.{u} L) p where
  val := (up.{u} (K:=K)).toRingHom.comp j.val
  norm := j.norm
  fixed g y := congrArg up (j.fixed g y)

def roots (R : Roots K p) : Roots (FieldCopy.{u} K) p where
  prime := R.prime
  z := up R.z
  pos := by rw [← map_natCast (up.{u} (K:=K))];exact R.pos
  pow := by rw [← map_pow,R.pow,map_one]
  lower := by rw [← map_pow];exact fun h ↦ R.lower (up.injective (h.trans (map_one _).symm))

theorem cyclo {ε : S → ℤ_[p]} (h : Local.Cyclo L ε) :
    Local.Cyclo (action.{u} L) ε := by
  intro d
  obtain ⟨ζ,hζ,hs⟩ := h d
  exact ⟨up ζ,hζ.map_of_injective up.injective,fun g ↦
    (congrArg up (hs g)).trans (map_pow _ _ _)⟩

end BUFM.Motion.Raise
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Raise
open BUFM.Sen BUFM.Sen.Rational
open scoped Classical
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] {S : Type v} [Group S] [TopologicalSpace S] {p : ℕ} [hp : Fact p.Prime]
    [IsUltrametricDist K] [CharZero K]
open IsUltrametricDist

def integers (K : Type u) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := norm_one.le
  zero_mem' := by simp
  mul_mem' := fun {a b} h k ↦ by
    change ‖a*b‖ ≤ 1; rw [norm_mul];exact mul_le_one₀ h (norm_nonneg _) k
  add_mem' := fun {a b} h k ↦ (norm_add_le_max _ _).trans (max_le h k)
  neg_mem' := fun {a} h ↦ by change ‖-a‖ ≤ 1;rwa [norm_neg]

theorem near_one (R : Roots K p) {z : K} {d : ℕ} (hz : z^(p^d) = 1) :
    ‖z-1‖ < 1 := by
  have hn : ‖z‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg z) zero_le_one (pow_ne_zero d hp.out.ne_zero)).mp
      (by rw [← norm_pow,hz,one_pow,norm_one])
  let u : integers K := ⟨z,hn.le⟩
  obtain ⟨r,hr⟩ := exists_add_pow_prime_pow_eq hp.out (u-1) 1 d
  have e := congrArg (integers K).subtype hr
  simp only [map_pow,map_one,map_add,map_mul,map_natCast,map_sub,sub_add_cancel,one_pow] at e
  change z^(p^d) = (z-1)^(p^d) + 1 + (p:K)*r.val at e
  rw [hz,add_right_comm] at e
  have he : (z-1)^(p^d) = -(p:K)*r.val := by
    rw [neg_mul,eq_neg_iff_add_eq_zero]
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  have lt : ‖z-1‖^(p^d) < 1 := by
    rw [← norm_pow,he,norm_mul,norm_neg]
    have hp' : (p:K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact (mul_le_of_le_one_right (norm_nonneg _) r.property).trans_lt ((depth_gt hp').mp R.pos)
  exact lt_of_not_ge (fun h ↦ (not_lt_of_ge (one_le_pow₀ h)) lt)

end BUFM.Motion.Raise
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Raise
open BUFM.Sen BUFM.Sen.Rational
open scoped Classical
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] {S : Type v} [Group S] [TopologicalSpace S] {p : ℕ} [hp : Fact p.Prime]
    [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
open IsUltrametricDist

theorem depth_ceiling {z : K} (hz : IsPrimitiveRoot z p) (R : Roots K p) :
    Sen.depth (z-1) ≤ Sen.depth (p:K) := by
  have he := hz.pow_eq_one
  have ne : z-1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one hp.out.one_lt)
  have pe : (p:K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_contra! h
  have e := two_terms (Deep.self (z-1)) (R.pos.trans h).le p
  rw [sub_add_cancel,he,sub_self,zero_sub] at e
  have u := e.neg
  rw [neg_neg] at u
  have g := u.le (mul_ne_zero pe ne)
  rw [depth_mul pe ne] at g
  exact not_le_of_gt h (le_of_add_le_add_right g)

theorem power_growth {z : K} {d : ℝ} (hd : 0 ≤ d) (h : d ≤ Sen.depth (p:K))
    (hz : Deep d (z-1)) (n : ℕ) :
    Deep ((n+1:ℕ)*d) (z^(p^n)-1) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
      have h₁ : d ≤ ((n+1:ℕ):ℝ)*d := le_mul_of_one_le_left hd (by norm_cast;omega)
      have e := BUFM.Sen.Action.near_power (hd.trans h₁) h₁ h (by exact one_ne_zero)
        depth_one ih
      rw [one_pow] at e
      rw [pow_succ,pow_mul,Nat.cast_succ,add_mul,one_mul]
      exact e

end BUFM.Motion.Raise
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Raise
open BUFM.Sen BUFM.Sen.Rational
open scoped Classical
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] {S : Type v} [Group S] [TopologicalSpace S] {p : ℕ} [hp : Fact p.Prime]
    [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
open IsUltrametricDist

theorem infinite_character {L : BUFM.Sen.Action S K} (R : Roots K p)
    {ε : S → ℤ_[p]} {χ : S →* ℚ_[p]} (hc : Local.Cyclo L ε)
    (ht : Continuous χ) (he : ∀ s, χ s = ↑(ε s)) :
    (Set.range χ).Infinite := by
  intro h
  have ho : IsOpen (χ.ker : Set S) := by
    have cl := (h.diff (t:={1})).isClosed.preimage ht
    have eq : (χ.ker : Set S) = (χ ⁻¹' (Set.range χ \ {1}))ᶜ := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [eq]
    exact cl.isOpen_compl
  let U : OpenSubgroup S := ⟨χ.ker,ho⟩
  obtain ⟨d,hd,hgap⟩ := L.gap U
  let c := min d (Sen.depth (p:K))
  have hpos : 0 < c := lt_min hd R.pos
  obtain ⟨n,hn⟩ := exists_nat_gt (Sen.depth (p:K)/c)
  obtain ⟨z,hz,hz'⟩ := hc (n+1)
  have hy : 1 < p^(n+1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n)
  haveI : Fact (1 < p^(n+1)) := ⟨hy⟩
  have hfix : z ∈ L.K U := by
    intro g hg
    have e : χ g = 1 := hg
    rw [he] at e
    have eq : ε g = 1 := Subtype.ext e
    rw [hz',eq,Kummer.exponent,map_one,ZMod.val_one,pow_one]
  have hne := sub_ne_zero.mpr (hz.ne_one hy)
  have hg := hgap (z-1) (sub_mem hfix (one_mem _)) hne
    ((depth_gt hne).mpr (near_one R hz.pow_eq_one))
  have hs := power_growth (p:=p) hpos.le (min_le_right _ _)
    ((Deep.self (z-1)).mono ((min_le_left _ _).trans hg)) n
  have hi : IsPrimitiveRoot (z^(p^n)) p := hz.pow (by omega) (pow_succ _ _)
  have htop := (hs.le (sub_ne_zero.mpr (hi.ne_one hp.out.one_lt))).trans (depth_ceiling hi R)
  have hl : Sen.depth (p:K) < ((n+1:ℕ):ℝ)*c :=
    (div_lt_iff₀ hpos).mp (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
  exact (not_le_of_gt hl) htop

end BUFM.Motion.Raise
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Raise
open BUFM.Sen BUFM.Sen.Rational
open scoped Classical
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] {S : Type v} [Group S] [TopologicalSpace S] {p : ℕ} [hp : Fact p.Prime]
    [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
open IsUltrametricDist

open Filter Topology PadicInt
variable [ContinuousMul S]
def rationalCharacter (χ : S →* ℤ_[p]) : S →* ℚ_[p] :=
  PadicInt.Coe.ringHom.toMonoidHom.comp χ

theorem rational_cont {χ : S →* ℤ_[p]} (hχ : Continuous χ) :
    Continuous (rationalCharacter χ) := continuous_subtype_val.comp hχ

theorem neighbourhood {χ : S →* ℤ_[p]} (hχ : Continuous χ) (k : ℕ) :
    ∃ V : OpenSubgroup S, ∀ g ∈ V, toZModPow k (χ g) = 1 := by
  let h := (toZModPow (p:=p) k).toMonoidHom.comp χ
  have ho : IsOpen (h.ker : Set S) := by
    apply h.ker.isOpen_of_mem_nhds (g:=1)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
    have he := isOpen_lt (hχ.sub (continuous_const (y:=1))).norm
      (continuous_const (y:=(p:ℝ)^(-(k:ℤ))))
    have he' : 1 ∈ {g | ‖χ g - 1‖ < (p:ℝ)^(-(k:ℤ))} := by
      simpa using zpow_pos hp' (-(k:ℤ))
    filter_upwards [he.mem_nhds he'] with g hg
    have hh := (norm_le_pow_iff_mem_span_pow (χ g - 1) k).mp (le_of_lt hg)
    rw [← ker_toZModPow,RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hh
    exact hh
  exact ⟨⟨h.ker,ho⟩,fun _ hx ↦ hx⟩

theorem choose_roots {L : BUFM.Sen.Action S K} (j : Scalars L p)
    {χ : S →* ℤ_[p]} (hχ : Continuous χ) (hc : Local.Cyclo L χ) :
    ∃ (R : Roots K p) (V : OpenSubgroup S), R.z ∈ L.K V := by
  obtain ⟨z,hz,hs⟩ := hc 2
  obtain ⟨V,hV⟩ := neighbourhood hχ 2
  have hp₁ : ‖(p:K)‖ < 1 := by
    rw [← map_natCast j.val,j.norm,padicNormE.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hne : z^p ≠ 1 := hz.pow_ne_one_of_pos_of_lt hp.out.pos (by
    rw [pow_two]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.out.one_lt hp.out.pos)
  refine ⟨⟨hp.out,(depth_gt (by exact_mod_cast hp.out.ne_zero)).mpr hp₁,z,
    by rw [← pow_two];exact hz.pow_eq_one,hne⟩,V,?_⟩
  intro g hg
  change L.act g z = z
  haveI : Fact (1 < p^2) := ⟨one_lt_pow₀ hp.out.one_lt (by decide)⟩
  rw [hs,Kummer.exponent,hV _ hg,ZMod.val_one,pow_one]

end BUFM.Motion.Raise
end



#print axioms BUFM.Motion.Raise.infinite_character
#print axioms BUFM.Motion.Raise.choose_roots

