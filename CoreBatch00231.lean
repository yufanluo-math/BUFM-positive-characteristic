import CoreBatch00228
import CoreBatch00110
import BUFM.MatrixDensity
import BUFM.KummerDigits
import BUFM.FiniteAvoidance
import BUFM.QuadraticSign
import BUFM.ViewCyclotomy
import BUFM.BaseRoot
import BUFM.AbsoluteCyclotomy
import BUFM.IntegralCyclotomy
import BUFM.RootPlace
import BUFM.RationalStart
import CoreBatch00201
import BUFM.FiniteInertiaSupport
import BUFM.FlagAction


-- Positive.SimilitudeTwist
section



/-! # Inverse transpose and the symmetric matrix at complex conjugation -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem twist_eq {a : kˣ} {D J : (EndRow n k)ˣ}
    (e : D.val * J.val * D.valᵀ = a.val • J.val) :
    J * Polar.twist a D = D * J := by
  apply Units.ext
  change J.val * (a.val • D.invᵀ) = D.val * J.val
  rw [Matrix.mul_smul,← Matrix.smul_mul,← e,mul_assoc _ D.valᵀ,
    ← transpose_mul,D.inv_val,transpose_one,mul_one]

theorem twist_symm {J : (EndRow n k)ˣ} (e : J.valᵀ = J.val) :
    Polar.twist 1 J = J⁻¹ := by
  apply Units.ext
  change (1:k) • (J⁻¹).valᵀ = (J⁻¹).val
  rw [one_smul,Matrix.coe_units_inv,transpose_nonsing_inv,e]

theorem real_symm {D J : (EndRow n k)ˣ}
    (e : D.val * J.val * D.valᵀ = J.val) (hJ : J.valᵀ = J.val)
    (hD : D*D = 1) : (D * J).valᵀ = (D * J).val := by
  have h : D.val * D.val = 1 := by rw [← Units.val_mul,hD]; rfl
  rw [Units.val_mul,transpose_mul,hJ]
  calc
    _ = D.val * (D.val * J.val * D.valᵀ) := by
      rw [← mul_assoc,← mul_assoc,h,one_mul]
    _ = _ := by rw [e]

end BUFM.Dwork.Binary

end
end


-- Positive.PolarSystem
section


/-! # Polarized extension of an orthogonal similitude representation -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {G : Type w} [Group G]
open Matching CompactSupport

def orthogonal (δ : G →* ℤ) (ν : G →* kˣ) (D : G →* (EndRow n k)ˣ)
    (J : (EndRow n k)ˣ) (hs : J.valᵀ = J.val)
    (hd : ∀ g, (D g).val * J.val * (D g).valᵀ = (ν g).val • J.val) :
    System δ (Fin (n+1)) k where
  ν := ν
  mat g := if δ g = 1 then D g else D g * J
  one := by simp
  mul g h := by
    have hj := twist_eq (hd h)
    have hx : Polar.twist (ν h) (D h * J) = Polar.twist (ν h) (D h) * J⁻¹ := by
      simpa only [mul_one,twist_symm hs] using Polar.twist_mul (ν h) 1 (D h) J
    rcases sign_cases δ g with hg|hg <;> rcases sign_cases δ h with hh|hh <;>
      simp [Polar.act,map_mul,hg,hh,hx,mul_assoc,hj]
    rw [← mul_assoc J,hj,mul_inv_cancel_right]

end BUFM.Dwork.Binary

end
end


-- Positive.ShearPowers
section


/-! # The two one-parameter groups have exponent dividing the characteristic -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem up_add (s t : k) : up (s+t) = up s * up t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,up,add_comm]

theorem up_zero : up (0:k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,Matrix.one_apply]

theorem low_eq (t : k) : low t = (up t)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem up_pow (a : ℕ) (t : k) : up t ^ a = up ((a:k)*t) := by
  induction a with
  | zero => simp [up_zero]
  | succ a ih => rw [pow_succ,ih,← up_add,Nat.cast_succ,add_mul,one_mul]

theorem shear_power [CharP k p] (t : k) (A : Two k) (e : A = up t ∨ A = low t) :
    A.det = 1 ∧ A ^ p = 1 := by
  have he : up t ^ p = 1 := by rw [up_pow,CharP.cast_eq_zero k p,zero_mul,up_zero]
  have hd : (up t).det = 1 := by simp [up,det_fin_two]
  rcases e with rfl|rfl
  · exact ⟨hd,he⟩
  · rw [low_eq,det_transpose,← transpose_pow,he,transpose_one]
    exact ⟨hd,rfl⟩

end BUFM.Dwork.Binary

end
end


-- Positive.ShearRestriction
section


/-! # Restriction of a surjective residual elliptic representation -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

variable {G : Type w} [Group G] [Finite k] [CharP k p]

theorem survive (hp : p.Prime)
    (H : Subgroup G) [H.FiniteIndex] (h : H.index < p)
    (U : G →* (Two k)ˣ) (hU : Function.Surjective U)
    (t : k) (A : Two k) (e : A = up t ∨ A = low t) :
    ∃ g ∈ H, (U g).val.det = 1 ∧ (U g).val = A := by
  obtain ⟨hd,he⟩ := shear_power (p := p) t A e
  have hu := (isUnit_iff_isUnit_det A).mpr (hd.symm ▸ isUnit_one)
  have hs : hu.unit ^ p = 1 := by
    apply Units.ext
    rw [Units.val_one,Units.val_pow_eq_pow_val]
    exact he
  have hi : (H.map U).index < p :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (H.index_map_dvd hU)) h
  obtain ⟨g,hg,hg'⟩ := small_index hp (H.map U) hi hs
  exact ⟨g,hg,by rw [hg']; exact hd,by rw [hg']; rfl⟩

end BUFM.Dwork.Binary

end
end


-- Positive.ProjectiveSimple
section



/-! # Absolute irreducibility survives a projective twist -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Reduction

variable {G : Type w} [Group G] {r : G →* GLn (n+1) k}

def Meets (r : G →* GLn (n+1) k) (A : Two k) : Prop :=
  ∃ g : G, ∃ c : kˣ, (r g).val = (c.val : k) • sym n A

theorem Meets.stable {A : Two k} (h : Meets r A) (f : k →+* L)
    {W : Submodule L (Row n L)}
    (hs : ∀ g : G, ∀ x ∈ W, (Reduction.change f r g).val *ᵥ x ∈ W) :
    ∀ x ∈ W, (sym n A).map f *ᵥ x ∈ W := by
  obtain ⟨g,c,e⟩ := h
  intro x hx
  have hw := hs g x hx
  change (r g).val.map f *ᵥ x ∈ W at hw
  rw [e,map_smul' f _ _ (map_mul f),smul_mulVec_assoc] at hw
  exact (W.smul_mem_iff ((map_ne_zero f).mpr c.ne_zero)).mp hw

theorem projective_simple [Finite k] [CharP L p] [Fact p.Prime]
    (hp : n < p) (f : k →+* L) (hn : n < Nat.card k)
    (h : ∀ t : k, Meets r (up t) ∧ Meets r (low t)) :
    SimpleOver (Reduction.change f r) := by
  intro W hs
  exact simple hp f hn (fun t ↦
    ⟨((sym n (up t)).map f).mulVecLin,(h t).1.stable f hs,shear_up f n t⟩)
    (fun t ↦ ⟨((sym n (low t)).map f).mulVecLin,(h t).2.stable f hs,shear_low f n t⟩)

end BUFM.Dwork.Binary

end
end


-- Positive.BinaryRestriction
section



/-! # Absolute irreducibility on the cyclotomic restriction -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

variable {G G' : Type w} [Group G] [Group G'] [Finite k] [CharP k p]

def Shears (U : G →* (Two k)ˣ) : Prop :=
  ∀ t : k, ∀ A : Two k, A = up t ∨ A = low t → ∃ g : G, (U g).val = A

theorem restrict (hp : p.Prime)
    (H : Subgroup G) [H.FiniteIndex] (h : H.index < p)
    (U : G →* (Two k)ˣ) (hU : Function.Surjective U)
    (j : G' →* G)
    (hj : ∀ g ∈ H, (U g).val.det = 1 → ∃ g', U (j g') = U g) :
    Shears (U.comp j) := by
  intro t A e
  obtain ⟨g,hg,hd,ha⟩ := survive hp H h U hU t A e
  obtain ⟨g',hg'⟩ := hj g hg hd
  exact ⟨g',by rw [MonoidHom.comp_apply,hg',ha]⟩

omit [CharP k p] in
theorem Shears.irreducible [CharP L p] [Fact p.Prime] (hp : n < p) (f : k →+* L)
    (hn : n < Nat.card k) {U : G →* (Two k)ˣ} (hs : Shears U)
    (r : G →* GLn (n+1) k)
    (h : ∀ g, ∃ c : kˣ, (r g).val = c.val • (representation n hn (U g)).val) :
    Reduction.SimpleOver (Reduction.change f r) := by
  apply projective_simple hp f hn
  intro t
  have m (A : Two k) (e : A = up t ∨ A = low t) : Meets r A := by
    obtain ⟨g,hg⟩ := hs t A e
    obtain ⟨c,hc⟩ := h g
    exact ⟨g,c,by rw [hc,rep_val,hg]⟩
  exact ⟨m _ (Or.inl rfl),m _ (Or.inr rfl)⟩

end BUFM.Dwork.Binary

end
end


-- Positive.DeterminantIndex
section


/-! # A degree bound ensuring nontriviality of the residual cyclotomic character -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

variable {G : Type w} [Group G]

theorem det_onto : Function.Surjective
    (GeneralLinearGroup.det : (Two k)ˣ → kˣ) := by
  intro a
  let A : Two k := !![a.val,0;0,1]
  have h : A.det = a.val := by simp [A,Matrix.det_fin_two]
  have u : IsUnit A := (isUnit_iff_isUnit_det A).mpr (h.symm ▸ a.isUnit)
  exact ⟨u.unit,Units.ext h⟩

theorem det_nontrivial (H : Subgroup G) [H.FiniteIndex]
    (h : H.index < Nat.card k - 1) (U : G →* (Two k)ˣ) (hU : Function.Surjective U) :
    ∃ g ∈ H, (U g).val.det ≠ 1 := by
  by_contra! ht
  let δ := GeneralLinearGroup.det.comp U
  have hs : Function.Surjective δ := det_onto.comp hU
  have hk : H ≤ δ.ker := fun g hg ↦ MonoidHom.mem_ker.mpr (Units.ext (ht g hg))
  have he := Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le hk)
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hs,Subgroup.card_top,Nat.card_units] at he
  exact (not_le_of_gt h) he


end BUFM.Dwork.Binary

end
end


-- Positive.CyclotomicShears
section





/-! # The mod ell cyclotomic kernel and exclusion of primitive roots -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Reduction Primes PadicInt
variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N] [Algebra N K]
    [Fact p.Prime]

def epsBar (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] :
    GK K →* (ZMod (p^1))ˣ :=
  (Units.map (toZModPow 1).toMonoidHom).comp (epsilon K p)

theorem excludes_root {g : GK K} (h : epsBar K p g ≠ 1) (ζ : K) :
    ¬ IsPrimitiveRoot ζ p := by
  intro hz
  have hz' : IsPrimitiveRoot (algebraMap K (AlgebraicClosure K) ζ) (p^1) := by
    rw [pow_one]
    exact hz.map_of_injective (algebraMap K (AlgebraicClosure K)).injective
  have ha := action_root g hz'.pow_eq_one
  rw [(actOn g).commutes] at ha
  have hi : 1 < p^1 := by rw [pow_one]; exact (Fact.out : p.Prime).one_lt
  have he := hz'.pow_inj (ZMod.val_lt _) hi (ha.symm.trans (pow_one _).symm)
  apply h
  apply Units.ext
  change toZModPow 1 (Primes.cyclotomic K p g) = 1
  simpa only [ZMod.natCast_zmod_val,Nat.cast_one] using
    congrArg (fun t : ℕ ↦ (t : ZMod (p^1))) he

theorem epsBar_view (V : FieldView N K) (g : GK K) :
    epsBar N p (V.emb g) = epsBar K p g :=
  congrArg (Units.map (toZModPow 1).toMonoidHom) (V.cyclotomic p g)


end BUFM.Dwork.Binary

end
end


-- Positive.PreservedShears
section



/-! # One avoidance field for the two residual hypotheses at the auxiliary prime -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Reduction Primes PadicInt IntermediateField InfiniteGalois
variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N] [Algebra N K]
    [Fact p.Prime]

structure CyclotomicConditions (p : ℕ) [Fact p.Prime] (U : GK K →* (Two k)ˣ) : Prop where
  excludes : ∀ ζ : K, ¬ IsPrimitiveRoot ζ p
  shears : Shears (U.comp (epsBar K p).ker.subtype)

variable [Finite k] [CharP k p]
theorem preserve_shears (V : FieldView M N)
    (hcard : Nat.card k = p) (hd : Module.finrank M N + 1 < p)
    (U : GK M →* (Two k)ˣ) (hU : Function.Surjective U) (hc : IsLocallyConstant U)
    (hdet : ∀ g, (U g).val.det = 1 ↔ epsBar M p g = 1) :
    ∃ A : IntermediateField N (AlgebraicClosure N), FiniteDimensional N A ∧ IsGalois N A ∧
      ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ A = ⊥ → CyclotomicConditions p ((U.comp V.emb).comp Z.emb) := by
  obtain ⟨A,ha,hg,hs⟩ := Avoidance.finite_avoidance p (f := U.comp V.emb)
    (hc.comp_continuous V.continuous)
  refine ⟨A,ha,hg,?_⟩
  intro K _ _ _ Z hv
  have hr := hs K Z hv
  haveI : V.emb.range.FiniteIndex :=
    ⟨by rw [V.index]; exact (Module.finrank_pos (R := M) (M := N)).ne'⟩
  have hd' : V.emb.range.index < Nat.card k - 1 := by rw [V.index,hcard]; omega
  constructor
  · obtain ⟨_,⟨g,rfl⟩,he⟩ := det_nontrivial V.emb.range hd' U hU
    obtain ⟨x,hx,_⟩ := hr g
    apply excludes_root (g := x)
    intro h
    apply he
    change U (V.emb (Z.emb x)) = U (V.emb g) at hx
    rw [← hx,hdet,epsBar_view,epsBar_view,h]
  · let j := (V.emb.comp Z.emb).comp (epsBar K p).ker.subtype
    apply restrict (Fact.out : p.Prime) V.emb.range (by rw [V.index]; omega) U hU j
    rintro _ ⟨g,rfl⟩ he
    obtain ⟨x,hx,_⟩ := hr g
    have hm : x ∈ (epsBar K p).ker := by
      rw [MonoidHom.mem_ker,← epsBar_view Z,← epsBar_view V,← hdet]
      change U (V.emb (Z.emb x)) = U (V.emb g) at hx
      rw [hx,he]
    exact ⟨⟨x,hm⟩,hx⟩


end BUFM.Dwork.Binary

end
end


-- Positive.TwoPrimeField
section




/-! # The cyclotomic field cut out by two distinct residual characters -/
noncomputable section
namespace BUFM.Reduction.FieldView
open BUFM.Primes Module
universe u v w
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (W : FieldView F K) {c : GK F} {φ : F →+* ℂ}

open Dwork.Binary InductionDomain
variable {p q t : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact t.Prime]

abbrev pairedKernel (F : Type u) [Field F] (q t : ℕ) [Fact q.Prime] [Fact t.Prime] :=
  (epsBar F q).ker ⊓ (epsBar F t).ker

omit [NumberField F] in
theorem open_residual (F : Type u) [Field F] (q : ℕ) [Fact q.Prime] :
    IsOpen ((epsBar F q).ker : Set (GK F)) := by
  have hl : IsLocallyConstant (Induction.red (Primes.cyclotomic F q) 1).toHomUnits :=
    Polar.units_constant _ (BUFM.Primes.finite_levels (show Continuous (Primes.cyclotomic F q) from
      Units.continuous_val.comp (epsilon_continuous F)) 1)
  exact hl.isOpen_fiber 1

theorem prime_root (h : W.emb.range ≤ (epsBar F q).ker) :
    ∃ ζ : K, IsPrimitiveRoot ζ q := by
  rw [← pow_one q]
  apply descend_root K q 1 (by decide)
  intro g
  have he := MonoidHom.mem_ker.mp (h (show W.emb g ∈ W.emb.range from ⟨g,rfl⟩))
  rw [epsBar_view] at he
  exact congrArg Units.val he

theorem product_root (h : W.emb.range ≤ pairedKernel F q t) (hne : q ≠ t) :
    ∃ ζ : K, IsPrimitiveRoot ζ (q*t) := by
  obtain ⟨x,hx⟩ := W.prime_root (h.trans inf_le_left)
  obtain ⟨y,hy⟩ := W.prime_root (h.trans inf_le_right)
  have hq : q.Prime := Fact.out
  have ht : t.Prime := Fact.out
  rw [← ((Nat.coprime_primes hq ht).mpr hne).lcm_eq_mul]
  exact ⟨_,hx.pow_mul_pow_lcm hy hq.ne_zero ht.ne_zero⟩

end BUFM.Reduction.FieldView

end
end


-- Positive.InertiaOverPrime
section






/-! # A rational prime and an inertia element acting on just its own cyclotomic tower -/
noncomputable section
namespace BUFM.Reduction.FieldView
open BUFM.Primes Module
universe u v w
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (W : FieldView F K) {c : GK F} {φ : F →+* ℂ}

open Dwork.Binary InductionDomain
variable {p q t : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact t.Prime]

theorem place_over (F : Type u) [Field F] [NumberField F] (q : ℕ) [Fact q.Prime] :
    ∃ v : Place F, (q : OK F) ∈ v.val ∧ Primes.below v = q := by
  have hq : q.Prime := Fact.out
  let P : Ideal ℤ := Ideal.span {(q:ℤ)}
  haveI : P.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hq.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hq)
  have hh : Ideal.comap (algebraMap ℤ (OK F)) ⊥ ≤ P := by
    rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (OK F))]
    exact bot_le
  obtain ⟨Q,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hh
  have hu : (q : OK F) ∈ Q := by
    rw [← map_natCast (algebraMap ℤ (OK F)),← Ideal.mem_comap,he]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hn : Q ≠ ⊥ := by
    rintro rfl
    exact Nat.cast_ne_zero.mpr hq.ne_zero (Ideal.mem_bot.mp hu)
  exact ⟨⟨Q,hp,hn⟩,hu,Classical.byContradiction fun h ↦ below_ne.mp h hu⟩

variable {C : Avoidance.AlgebraicField K}

theorem away_inertia (hF : finrank ℚ F = 1) (a : RationalInertia.{u})
    (h : ∀ v : Place F, Primes.below v = q → ∀ w, Above w v → ∀ g, InertiaAt w g →
      g ∈ C.fixingSubgroup.map W.emb) (hne : q ≠ t) (x : GK K) :
    ∃ y ∈ C.fixingSubgroup, epsBar K q y = epsBar K q x ∧ epsBar K t y = 1 := by
  obtain ⟨v,hv,he⟩ := place_over F q
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg,hq⟩ := a F hF q v hv w hw (epsilon K q x)
  have ht := inertia_law hw (below_ne.mp (he ▸ hne : Primes.below v ≠ t)) hg
  obtain ⟨y,hy,rfl⟩ := h v he w hw g hg
  rw [W.cyclotomic] at hq ht
  refine ⟨y,hy,congrArg (Units.map (PadicInt.toZModPow 1).toMonoidHom) hq,?_⟩
  rw [epsBar,MonoidHom.comp_apply,ht,map_one]

end BUFM.Reduction.FieldView

end
end


-- Positive.InertiaAvoidanceBound
section



/-! # Avoidance at all sufficiently large pairs of distinct primes -/
noncomputable section
namespace BUFM.Reduction.FieldView
open BUFM.Primes Module
universe u v w
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (W : FieldView F K) {c : GK F} {φ : F →+* ℂ}

open Dwork.Binary InductionDomain
variable {p q t : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact t.Prime]

open Avoidance
variable {C : AlgebraicField K} {B : ℕ}

def Quiet (W : FieldView F K) (C : AlgebraicField K) (B : ℕ) : Prop :=
  ∀ v : Place F, B < Primes.below v → ∀ w, Above w v → ∀ g, InertiaAt w g →
    g ∈ C.fixingSubgroup.map W.emb

theorem quiet_bound (hf : FiniteDimensional K C) : ∃ B, Quiet W C B := by
  obtain ⟨S,hS,ho,hs⟩ := W.normal_control hf
  let U : OpenNormalSubgroup (GK F) := ⟨⟨S,ho⟩,hS⟩
  obtain ⟨T,hT,ht⟩ := InertialSupport.support U
  obtain ⟨B,hB⟩ := (hT.image Primes.below).bddAbove
  exact ⟨B,fun v hv w hw g hg ↦ hs (ht v
    (fun h ↦ (not_lt.mpr (hB (Set.mem_image_of_mem _ h))) hv) w hw g hg)⟩

theorem quiet_pair (hF : finrank ℚ F = 1) (a : RationalInertia.{u})
    (h : Quiet W C B) (hq : B < q) (ht : B < t) (hne : q ≠ t) (x : GK K) :
    ∃ y : GK K, y ∈ C.fixingSubgroup ∧ x * y⁻¹ ∈ pairedKernel K q t := by
  obtain ⟨y,hy,hyq,hyt⟩ := W.away_inertia hF a (fun v hv ↦ h v (hv.symm ▸ hq)) hne x
  obtain ⟨z,hz,hzt,hzq⟩ := W.away_inertia hF a (fun v hv ↦ h v (hv.symm ▸ ht)) hne.symm x
  refine ⟨(show GK K from y)*(show GK K from z),C.fixingSubgroup.mul_mem hy hz,
    MonoidHom.mem_ker.mpr ?_,MonoidHom.mem_ker.mpr ?_⟩
  · rw [map_mul,map_inv,map_mul,hzq,hyq,mul_one,mul_inv_cancel]
  rw [map_mul,map_inv,map_mul,hyt,hzt,one_mul,mul_inv_cancel]

end BUFM.Reduction.FieldView

end
end


-- Positive.OppositeShears
section


/-! # Elementary generation in determinant one -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace Elliptic
variable {k G F : Type u} [Field k] [Group G] [Field F] {p : ℕ} [Fact p.Prime]
    {ρ : G →* (Two k)ˣ} {M : Two k}

def HasMatrix (ρ : G →* (Two k)ˣ) (M : Two k) := ∃ g, (ρ g).val = M

theorem mul {N : Two k} (h : HasMatrix ρ M) (a : HasMatrix ρ N) : HasMatrix ρ (M*N) := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨g',rfl⟩ := a
  exact ⟨g*g',by rw [map_mul]; rfl⟩

theorem three_shears (hd : M.det = 1) (hc : M 1 0 ≠ 0) :
    M = up ((M 0 0 - 1) / M 1 0) * low (M 1 0) * up ((M 1 1 - 1) / M 1 0) := by
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,low,mul_fin_two] <;> field_simp
  all_goals first | ring1 | linear_combination -hd

theorem determinant_one (h : Shears ρ) (hd : M.det = 1) : HasMatrix ρ M := by
  have h₁ (x : k) : HasMatrix ρ (up x) := h x _ (Or.inl rfl)
  have h₂ (x : k) : HasMatrix ρ (low x) := h x _ (Or.inr rfl)
  have he (A : Two k) (ha : A.det = 1) (hc : A 1 0 ≠ 0) : HasMatrix ρ A := by
    rw [three_shears ha hc]
    exact mul (mul (h₁ _) (h₂ _)) (h₁ _)
  by_cases hc : M 1 0 = 0
  · have ha : M 0 0 ≠ 0 := by
      intro ha
      simp [det_fin_two,ha,hc] at hd
    have hu : HasMatrix ρ (low 1 * M) := he _ (by rw [det_mul,hd]; simp [low,det_fin_two])
      (by simp [low,mul_apply,Fin.sum_univ_two,hc,ha])
    have hl : low (-1:k) * low 1 = 1 := by
      rw [low_eq,low_eq,← transpose_mul,← up_add,add_neg_cancel,up_zero,transpose_one]
    simpa only [← mul_assoc,hl,one_mul] using mul (h₂ (-1)) hu
  exact he _ hd hc

end Elliptic
end BUFM.Dwork.Binary

end
end


-- Positive.EllipticSystem
section



/-! # The auxiliary target with its prescribed real symmetry and multiplier -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {G : Type w} [Group G]
open Matching CompactSupport

theorem elliptic [Finite k] [CharP k p] [Fact p.Prime]
    (hp : n < p) (hn : n < Nat.card k) (he : Even n)
    (δ : G →* ℤ) (U : G →* (Two k)ˣ) :
    ∃ (S : System δ (Fin (n+1)) k) (J : (EndRow n k)ˣ), J.valᵀ = J.val ∧
      (∀ g, (S.ν g).val = (U g).val.det ^ n) ∧
      (∀ g, δ g = 1 → S.mat g = representation n hn (U g)) ∧
      (∀ c, δ c = -1 → S.mat c = representation n hn (U c) * J) ∧
      (∀ c, δ c = -1 → c*c = 1 → (S.mat c).valᵀ = (S.mat c).val) := by
  obtain ⟨J,hJ,hD⟩ := inverse_form hp hn he
  let D := (representation n hn).comp U
  let ν : G →* kˣ := (GeneralLinearGroup.det.comp U) ^ n
  have hν (g : G) : (ν g).val = (U g).val.det ^ n := by
    unfold ν
    rw [MonoidHom.pow_apply,Units.val_pow_eq_pow_val]
    rfl
  have hd (g : G) : (D g).val * J.val * (D g).valᵀ = (ν g).val • J.val := by
    rw [hν]; exact hD (U g)
  let S := orthogonal δ ν D J hJ hd
  have ha (c : G) (hc : δ c = -1) : S.mat c = D c * J := by
    simp [S,orthogonal,hc]
  refine ⟨S,J,hJ,hν,fun g hg ↦ ?_,ha,fun c hc hcc ↦ ?_⟩
  · simp [S,orthogonal,hg,D]
  rw [ha c hc]
  have hx : ((U c).val.det)^2 = 1 := by
    rw [sq,← det_mul,← Units.val_mul,← map_mul,hcc,map_one,Units.val_one,det_one]
  have h1 : ((U c).val.det)^n = 1 := by
    obtain ⟨a,ea⟩ := he
    rw [ea,← two_mul,pow_mul,hx,one_pow]
  exact real_symm (by rw [hd,hν,h1,one_smul]) hJ (by rw [← map_mul,hcc,map_one])

end BUFM.Dwork.Binary

end
end


-- Positive.AuxiliarySimple
section



/-! # The auxiliary residual irreducibility needed for potential automorphy -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type} {L : Type} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {G : Type w} [Group G]
open Matching CompactSupport

open Correction

variable [TopologicalSpace G] {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}
    {D S : System δ (Fin (n+1)) k} {j : G →* Γ} {c : Γ}

theorem auxiliary [Finite k] [CharP L p] [Fact p.Prime]
    (hp : n < p) (f : k →+* L) (hn : n < Nat.card k) (d : Lift D S j c)
    {U : G →* (Two k)ˣ} (hs : Shears U)
    (t : ∀ g, S.mat (j g) = representation n hn (U g))
    (r : G →* GLn (n+1) k) (hr : ∀ g, r g = D.mat (j g)) :
    Reduction.SimpleOver (Reduction.change f r) := by
  apply simple_rebasis (GeneralLinearGroup.map f d.P)
  rw [← change_rebasis]
  apply hs.irreducible hp f hn
  intro g
  refine ⟨d.τ g,?_⟩
  change (d.P⁻¹ * r g * d.P).val = _
  rw [hr,d.matchG,dilate_val,t]

end BUFM.Dwork.Binary

end
end


-- Positive.FlagSteps
section


/-! # The successive differences of a complete flag -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000

variable {ι K V : Type u} [LinearOrder ι] [Field K] [AddCommGroup V] [Module K V]
    {a b : Basis ι K V} {x y : V} {i j l : ι}

def flag (b : Basis ι K V) (i : ι) := span K (b '' Set.Iic i)

def earlier (f : ι → Submodule K V) (i : ι) := ⨆ t, ⨆ _ : t < i, f t

def step (f : ι → Submodule K V) (i : ι) (x : V) := x ∈ f i ∧ x ∉ earlier f i

theorem below (b : Basis ι K V) (i : ι) :
    earlier (flag b) i = span K (b '' Set.Iio i) := by
  apply le_antisymm
  · apply iSup₂_le
    intro j hj
    exact span_mono (Set.image_mono fun _ h ↦ lt_of_le_of_lt h hj)
  apply span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  exact (show flag b t ≤ earlier (flag b) i from
    le_iSup₂ (f:=fun j (_ : j < i) ↦ flag b j) t ht)
    (subset_span ⟨t,le_rfl,rfl⟩)

theorem flag_le (b : Basis ι K V) (h : i ≤ j) : flag b i ≤ flag b j :=
  span_mono (Set.image_mono fun _ t ↦ le_trans t h)

theorem early_le (b : Basis ι K V) (i : ι) : earlier (flag b) i ≤ flag b i :=
  iSup₂_le fun _ h ↦ flag_le b (le_of_lt h)

theorem at_most : x ∈ flag b i ↔ ∀ k, b.repr x k ≠ 0 → k ≤ i := by
  rw [flag,b.mem_span_image]
  simp only [Set.subset_def,Finset.mem_coe,Finsupp.mem_support_iff,Set.mem_Iic]

theorem before : x ∈ earlier (flag b) i ↔ ∀ k, b.repr x k ≠ 0 → k < i := by
  rw [below,b.mem_span_image]
  simp only [Set.subset_def,Finset.mem_coe,Finsupp.mem_support_iff,Set.mem_Iio]

theorem on_step : step (flag b) i x ↔ x ∈ flag b i ∧ b.repr x i ≠ 0 := by
  rw [step,before]
  refine ⟨fun ⟨h,t⟩ ↦ ⟨h,fun e ↦ t fun k hk ↦ ?_⟩,fun ⟨h,t⟩ ↦
    ⟨h,fun e ↦ lt_irrefl i (e i t)⟩⟩
  exact lt_of_le_of_ne (at_most.mp h k hk) (fun u ↦ hk (u.symm ▸ e))

theorem self_step (b : Basis ι K V) (i : ι) : step (flag b) i (b i) :=
  on_step.mpr ⟨subset_span ⟨i,le_rfl,rfl⟩,by simp⟩

theorem subtract_column (hx : x ∈ flag b i) (hy : step (flag b) i y) :
    ∃ c : K, x - c • y ∈ earlier (flag b) i := by
  let c := b.repr x i / b.repr y i
  refine ⟨c,before.mpr fun k h ↦ lt_of_le_of_ne (at_most.mp
    ((flag b i).sub_mem hx ((flag b i).smul_mem c hy.1)) k h) ?_⟩
  intro e
  subst k
  apply h
  simp [c,div_mul_cancel₀ _ (on_step.mp hy).2]

end BUFM.Control.Positions

end
end
