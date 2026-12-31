import CoreBatch10289
import CoreBatch00231
import CoreBatch00202
import BUFM.RealOrigin
import BUFM.QuadraticSign
import CoreBatch00252
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing


-- Positive.CyclicPowerImage
section


/-! # The image of a power map on a cyclic group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

variable {A : Type v} [CommGroup A] [IsCyclic A] [Finite A] {n b : ℕ}

omit [Finite A] in
theorem cyclic_range {V : Type w} [Group V] (f : A →* V) :
    IsCyclic f.range :=
  isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective

theorem card_power (h : Nat.card A = n*b) :
    Nat.card (powMonoidHom b : A →* A).range = n := by
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h₀ ↦ by
    rw [h₀,mul_zero] at h
    exact Nat.card_pos.ne' h)
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := A)
  have ha : (powMonoidHom b : A →* A).range = Subgroup.zpowers (x^b) := by
    ext y
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hx z)
      exact ⟨k,(map_zpow (powMonoidHom b) x k).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨x^k,map_zpow (powMonoidHom b) x k⟩
  rw [ha,Nat.card_zpowers,orderOf_pow,orderOf_eq_card_of_forall_mem_zpowers hx,h,
    Nat.gcd_eq_right (dvd_mul_left b n),Nat.mul_div_cancel _ hb]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RegularOrbit
section


/-! # A regular cyclic action on prescribed matrix indices -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

variable {A : Type v} [CommGroup A] (e : ι ≃ A) {f : G →* A}

omit [Fintype ι] [LinearOrder ι]

def translate : A →* Equiv.Perm ι where
  toFun a := e.trans ((Equiv.mulLeft a).trans e.symm)
  map_one' := by ext i; simp
  map_mul' a b := by ext i; simp [mul_assoc]

theorem at_one (a : A) : e (translate e a (e.symm 1)) = a := by
  change e (e.symm (a * e (e.symm 1))) = a
  rw [e.apply_symm_apply,e.apply_symm_apply,mul_one]

theorem regular (hf : Function.Surjective f) (hc : c*c = 1) (hne : f c ≠ 1) :
    Orbit ((translate e).comp f) c (e.symm 1) := by
  refine ⟨?_,?_,?_,hc,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := hf (e i)
    exact ⟨x,e.injective ((at_one e _).trans hx)⟩
  · intro x hx
    have hh : f x = 1 := (at_one e (f x)).symm.trans
      ((congrArg e hx).trans (e.apply_symm_apply 1))
    rw [MonoidHom.comp_apply,hh,map_one]
  · intro g h
    simp only [MonoidHom.comp_apply,← map_mul (translate e),mul_comm (f g)]
  intro he
  exact hne ((at_one e (f c)).symm.trans ((congrArg e he).trans (e.apply_symm_apply 1)))

theorem target_cyclic [IsCyclic A] (hf : Function.Surjective f) :
    IsCyclic ((translate e).comp f).range := by
  have h : ((translate e).comp f).range = (translate e).range := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨f x,rfl⟩
    rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨y,rfl⟩
  rw [h]
  exact cyclic_range _

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.FullAtLargePrimes
section



/-! # Cyclotomic surjectivity over a fixed field at every sufficiently large prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

variable {q n b : ℕ} [Fact q.Prime]

theorem onto (a : RationalInertia.{u}) (K : Type u) [Field K] [NumberField K] :
    ∃ B : ℕ, ∀ q : ℕ, ∀ [Fact q.Prime], B < q → Function.Surjective (epsilon K q) := by
  let F : IntermediateField ℚ K := ⊥
  haveI := NumberField.of_module_finite ℚ F
  have hF : finrank ℚ F = 1 := IntermediateField.finrank_bot
  let W := FieldView.choose F K
  obtain ⟨B,hB⟩ := W.quiet_bound (C := ⊥) (by infer_instance)
  refine ⟨B,?_⟩
  intro q _ hq x
  obtain ⟨v,hv,he⟩ := FieldView.place_over F q
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg,hu⟩ := a F hF q v hv w hw x
  obtain ⟨z,_,rfl⟩ := hB _ (he.symm ▸ hq) _ hw _ hg
  exact ⟨z,(W.cyclotomic q z).symm.trans hu⟩

omit [NumberField K] in
theorem onto_bar (h : Function.Surjective (epsilon K q)) : Function.Surjective (epsBar K q) := by
  intro a
  haveI : Fact (q^1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  let f := (toZModPow 1 : ℤ_[q] →+* ZMod (q^1))
  haveI := IsLocalHom.of_surjective f (ZMod.ringHom_surjective f)
  obtain ⟨b,hb⟩ := ZMod.ringHom_surjective f a.val
  have hu : IsUnit b := isUnit_of_map_unit f b (hb.symm ▸ a.isUnit)
  obtain ⟨x,hx⟩ := h hu.unit
  refine ⟨x,?_⟩
  rw [epsBar,MonoidHom.comp_apply,hx]
  exact Units.ext hb

theorem over_kernel (a : RationalInertia.{u}) (H : Subgroup (GK K)) (h : IsOpen (H : Set (GK K))) :
    ∃ B : ℕ, ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], B < ℓ →
      ∀ g : GK K, ∃ x : H, epsBar K ℓ x.val = epsBar K ℓ g := by
  obtain ⟨Y⟩ := realization h
  obtain ⟨B,hB⟩ := onto a Y.E
  refine ⟨B,?_⟩
  intro ℓ _ hℓ g
  obtain ⟨x,hx⟩ := onto_bar (hB ℓ hℓ) (epsBar K ℓ g)
  exact ⟨⟨Y.view.emb x,Y.image.le ⟨x,rfl⟩⟩,(epsBar_view _ _).trans hx⟩

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMIndices
section



/-! # Cyclic CM extensions described by their regular orbit -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

variable {q n b : ℕ} [Fact q.Prime]

structure CMIndices (K ι : Type u) [Field K] where
  σ : GK K →* Equiv.Perm ι
  c : GK K
  o : ι
  orbit : Orbit σ c o
  cyc : IsCyclic σ.range
  openKer : IsLocallyConstant σ
  infinity : ∃ φ, RealLift φ c
  cm : ∀ (φ : K →+* ℂ) (x : GK K), RealLift φ x → σ x = σ c

omit [NumberField K] in
theorem local_bar : IsLocallyConstant (epsBar K q) :=
  Polar.units_constant (BUFM.Induction.red (Primes.cyclotomic K q) 1)
    (Primes.finite_levels (show Continuous (Primes.cyclotomic K q) from
      Units.continuous_val.comp (epsilon_continuous K)) 1)

theorem sign_bar (q : ℕ) [Fact q.Prime] {φ : K →+* ℂ} (hc : RealLift φ c) :
    epsBar K q c = -1 := by
  apply Units.ext
  change toZModPow 1 (epsilon K q c).val = -1
  rw [hc.cyclo,map_neg,map_one]

abbrev factors (q b : ℕ) := (powMonoidHom b : (ZMod (q^1))ˣ →* _)

omit [Fact q.Prime] in
theorem neg_moved (hq : 2 < q) (hb : Odd b) :
    (factors q b).rangeRestrict (-1) ≠ 1 := by
  intro h
  have he : (-1 : (ZMod (q^1))ˣ)^b = 1 := congrArg Subtype.val h
  rw [hb.neg_one_pow] at he
  have hi : (-1 : ZMod (q^1)) = 1 := congrArg Units.val he
  have hz : (2 : ZMod (q^1)) = 0 := by rw [← one_add_one_eq_two]; exact neg_eq_iff_add_eq_zero.mp hi
  have hd := (CharP.cast_eq_zero_iff (ZMod (q^1)) (q^1) 2).mp (by simpa using hz)
  exact (not_le.mpr hq) (by simpa using Nat.le_of_dvd (by decide : 0 < 2) hd)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.OrbitOnField
section



/-! # Restricting the regular permutation action to the cyclic field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke
variable {Y : CMIndices K ι} (hY : V.emb.range = Y.σ.ker)

omit [NumberField L] [LinearOrder ι] [Fintype ι]

omit [NumberField K] in
theorem same_action {g h : GK K} (he : Y.σ g = Y.σ h) (hY : V.emb.range = Y.σ.ker) :
    ∀ x, actOn g (V.subfield x) = actOn h (V.subfield x) := by
  have hm : h⁻¹*g ∈ V.emb.range := by
    rw [hY,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  intro x
  have ht : (actOn h).symm (actOn g (V.subfield x)) = V.subfield x :=
    (V.mem_range _).mp hm x
  exact (actOn h).symm_apply_eq.mp ht

include hY

theorem field_action (g : GK K) :
    ∃ e : L ≃ₐ[K] L, ∀ x, V.subfield (e x) = actOn g (V.subfield x) := by
  have hp (s : GK K) (x : L) : actOn s (V.subfield x) ∈ V.subfield.fieldRange := by
    rw [← fixedField_fixingSubgroup V.subfield.fieldRange,← V.range_eq,mem_fixedField_iff]
    intro t ht
    rw [hY,MonoidHom.mem_ker] at ht
    let z : GK K := t
    change Y.σ z = 1 at ht
    exact same_action (g := z*s) (h := s) (by rw [map_mul,ht,one_mul]) hY x
  choose f hf using (show ∀ (s : GK K) (x : L), ∃ y, V.subfield y = actOn s (V.subfield x)
    from hp)
  have inj : Function.Injective V.subfield := V.subfield.injective
  have hi (s t : GK K) (ht : s*t = 1) (x) : f s (f t x) = x := by
    apply inj
    rw [hf,hf]
    change actOn (s*t) _ = _
    rw [ht]
    rfl
  refine ⟨{ toFun := f g, invFun := f g⁻¹
            left_inv := hi _ _ (inv_mul_cancel g), right_inv := hi _ _ (mul_inv_cancel g)
            map_add' := ?_, map_mul' := ?_, commutes' := ?_ },hf g⟩
  · intro x y
    apply inj
    simp only [hf,map_add,map_mul]
  · intro x y
    apply inj
    simp only [hf,map_add,map_mul]
  intro r
  apply inj
  rw [hf,V.subfield.commutes,AlgEquiv.commutes]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.OrbitCM
section





/-! # The cyclic quotient yields a CM field and a single conjugation at all embeddings -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke
variable {Y : CMIndices K ι} (hY : V.emb.range = Y.σ.ker)

omit [LinearOrder ι] [Fintype ι]

omit [NumberField K] [NumberField L] in
theorem lift_embedding (V : FieldView K L) (φ : L →+* ℂ) :
    ∃ j : AlgebraicClosure K →+* ℂ, ∀ t, j (V.subfield t) = φ t := by
  let ψ := lift (AlgebraicClosure L) φ
  refine ⟨ψ.comp V.e.toRingEquiv.toRingHom,fun t ↦ ?_⟩
  change ψ (V.e (V.subfield t)) = φ t
  rw [V.over]
  exact lift_algebraMap_apply φ _

include hY

theorem orbit_conjugation (hK : RealBase K) :
    ∃ J : L ≃ₐ[ℚ] L, ActsAsConjugation J ∧
      ∀ t, V.subfield (J t) = actOn Y.c (V.subfield t) := by
  obtain ⟨e,he⟩ := field_action hY Y.c
  refine ⟨e.restrictScalars ℚ,?_,he⟩
  intro φ t
  obtain ⟨j,hj⟩ := lift_embedding V φ
  let ρ := j.comp (algebraMap K _)
  obtain ⟨g,hg⟩ := real_origin j ρ (hK ρ) rfl
  have hm := Y.cm ρ g ⟨j,fun _ ↦ rfl,hg⟩
  change φ (e t) = star (φ t)
  rw [← hj,← hj t,he,← same_action hm hY,hg]

theorem orbit_nonreal (hK : RealBase K) : Nonreal L := by
  obtain ⟨J,hJ,hj⟩ := orbit_conjugation hY hK
  intro φ
  by_contra! ht
  have hfix (t : L) : J t = t := φ.injective ((hJ φ t).trans (ht t))
  have hc : Y.c ∈ V.emb.range := (V.mem_range _).mpr fun t ↦
    (hj t).symm.trans (congrArg V.subfield (hfix t))
  rw [hY,MonoidHom.mem_ker] at hc
  exact Y.orbit.moved (DFunLike.congr_fun hc Y.o)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMEmbeddingOrbit
section


/-! # Parametrizing extensions of an archimedean embedding by the regular orbit -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke
variable {Y : CMIndices K ι} (hY : V.emb.range = Y.σ.ker)

omit [LinearOrder ι] [Fintype ι]

def above_embedding (V : FieldView K L) (j : AlgebraicClosure K →+* ℂ)
    (s : GK K) : L →ₐ[ℚ] ℂ :=
  (j.comp ((actOn s).toRingEquiv.toRingHom.comp V.subfield.toRingHom)).toRatAlgHom

variable {j : AlgebraicClosure K →+* ℂ}
    {s t : GK K} {τ : L →ₐ[ℚ] ℂ}

omit [NumberField K] in
theorem above_apply (x : L) : above_embedding V j s x = j (actOn s (V.subfield x)) := rfl

omit [NumberField K] in
theorem above_base :
    (above_embedding V j s).toRingHom.comp (algebraMap K L) = j.comp (algebraMap K _) := by
  ext1 x
  change j (actOn s (V.subfield (algebraMap K L x))) = _
  rw [V.subfield.commutes,AlgEquiv.commutes]
  rfl

omit [NumberField K] in
theorem above_unique (hY : V.emb.range = Y.σ.ker)
    (h : above_embedding V j s = above_embedding V j t) : Y.σ s = Y.σ t := by
  have hst : t⁻¹*s ∈ V.emb.range := by
    apply (V.mem_range _).mpr
    intro x
    have he : actOn s (V.subfield x) = actOn t (V.subfield x) :=
      j.injective (DFunLike.congr_fun h x)
    change (actOn t).symm (actOn s _) = _
    rw [he,AlgEquiv.symm_apply_apply]
  rw [hY,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hst
  exact hst.symm

def reference_embedding (K : Type u) [Field K] [NumberField K] [Algebra K L]
    (τ : L →ₐ[ℚ] ℂ) : AlgebraicClosure K →+* ℂ :=
  lift (AlgebraicClosure K) (τ.toRingHom.comp (algebraMap K L))

theorem above_surjective (V : FieldView K L) (τ : L →ₐ[ℚ] ℂ) :
    ∃ g, above_embedding V (reference_embedding K τ) g = τ := by
  obtain ⟨ρ,hρ⟩ := lift_embedding V τ.toRingHom
  have he : (reference_embedding K τ).comp (algebraMap K _) = ρ.comp (algebraMap K _) := by
    unfold reference_embedding
    rw [lift_comp_algebraMap]
    ext1 x
    exact (hρ (algebraMap K L x)).symm.trans (congrArg ρ (V.subfield.commutes x))
  obtain ⟨g,hg⟩ := exists_comp_symm_eq_of_comp_eq _ _ he
  refine ⟨g.symm,AlgHom.ext fun x ↦ ?_⟩
  exact (RingHom.congr_fun hg (V.subfield x)).trans (hρ x)

theorem above_reference (j : AlgebraicClosure K →+* ℂ) :
    ∃ g : GK K, ∀ s : GK K,
      above_embedding V (reference_embedding K (above_embedding V j s)) (g*s) =
        above_embedding V j s := by
  let φ := j.comp (algebraMap K _)
  obtain ⟨g,hg⟩ := exists_comp_symm_eq_of_comp_eq (lift (AlgebraicClosure K) φ) j
    (lift_comp_algebraMap φ)
  refine ⟨g.symm,fun s ↦ ?_⟩
  simp only [reference_embedding,above_base]
  exact AlgHom.ext fun x ↦ RingHom.congr_fun hg _

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RealPartCM
section


/-! # Extracting the maximal totally real field of the inducing character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

/-- A quadratic imaginary extension of a totally real field with
the specified complex conjugation on the upper field. -/
structure RealPart (F : Type u) [Field F] [NumberField F] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) : Prop where
  degree : finrank F L = 2
  real : RealBase F
  imaginary : Nonreal L
  conjugate : ActsAsConjugation J
  fixed : ∀ x, J (algebraMap F L x) = algebraMap F L x

theorem real_part (hn : Nonreal L) (hJ : ActsAsConjugation J) :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (_ : Algebra F L), RealPart F J := by
  let F := fixedField (Subgroup.zpowers J)
  haveI := NumberField.of_module_finite ℚ F
  have hf (x : F) : J (algebraMap F L x) = algebraMap F L x :=
    (mem_fixedField_iff _ x.val).mp x.prop _ (Subgroup.mem_zpowers J)
  refine ⟨F,inferInstance,inferInstance,inferInstance,?_,?_,hn,hJ,hf⟩
  · let j : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
    have hs : J^2 = 1 := by
      ext x
      apply j.injective
      rw [sq,AlgEquiv.mul_apply,hJ,hJ]
      exact star_star _
    have he : J ≠ 1 := by
      obtain ⟨x,hx⟩ := hn j
      intro he
      exact hx ((hJ j x).symm.trans (congrArg j (DFunLike.congr_fun he x)))
    unfold F
    rw [finrank_fixedField_eq_card,← Nat.card_eq_fintype_card,Nat.card_zpowers]
    exact orderOf_eq_prime hs he
  intro φ x
  have h := hJ (lift L φ) (algebraMap F L x)
  rw [hf,lift_algebraMap_apply] at h
  exact h.symm

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.EmbeddingPairs
section



/-! # Pairing the two extensions of each embedding of the real subfield -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

theorem RealPart.extensions (h : RealPart F J) :
    ∃ e : ((F →ₐ[ℚ] ℂ) ⊕ (F →ₐ[ℚ] ℂ)) ≃ (L →ₐ[ℚ] ℂ),
    ∀ τ, e (.inr τ) = conjugates J ℂ (e (.inl τ)) ∧
       ∀ x, e (.inl τ) (algebraMap F L x) = τ x ∧ e (.inr τ) (algebraMap F L x) = τ x := by
  let f := fun φ : F →ₐ[ℚ] ℂ ↦ (lift L φ.toRingHom).toRatAlgHom
  let j := conjugates J ℂ
  let g := Sum.elim f (fun τ ↦ j (f τ))
  have hl (τ : F →ₐ[ℚ] ℂ) (x : F) : f τ (algebraMap F L x) = τ x :=
    lift_algebraMap_apply τ.toRingHom x
  have hr (τ : F →ₐ[ℚ] ℂ) (x : F) : j (f τ) (algebraMap F L x) = τ x := by
    change f τ (J (algebraMap F L x)) = _
    rw [h.fixed,hl]
  have hs : Function.Injective f := by
    intro a b hab
    exact AlgHom.ext fun x ↦ (hl a x).symm.trans
      ((DFunLike.congr_fun hab (algebraMap F L x)).trans (hl b x))
  have hn (a b : F →ₐ[ℚ] ℂ) : f a ≠ j (f b) := by
    intro hab
    have he : a = b := AlgHom.ext fun x ↦ (hl a x).symm.trans
      ((DFunLike.congr_fun hab (algebraMap F L x)).trans (hr b x))
    subst b
    obtain ⟨x,hx⟩ := h.imaginary (f a).toRingHom
    exact hx ((h.conjugate _ x).symm.trans (DFunLike.congr_fun hab.symm x))
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (hs he)
      · exact False.elim (hn _ _ he)
      · exact False.elim (hn _ _ he.symm)
      exact congrArg Sum.inr (hs (j.injective he))
    rw [Fintype.card_sum,AlgHom.card,AlgHom.card,← mul_two,← finrank_mul_finrank ℚ F L,h.degree]
  exact ⟨Equiv.ofBijective g hg,fun τ ↦ ⟨rfl,fun x ↦ ⟨hl τ x,hr τ x⟩⟩⟩

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RealMonomial
section


/-! # The signed norm on principal ideles of the maximal real subfield -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

abbrev realIn (F L : Type u) [Field F] [Field L] [Algebra F L] : Fˣ →* Lˣ :=
  Units.map (algebraMap F L).toMonoidHom

abbrev signedNorm (F : Type u) [Field F] [NumberField F] : Fˣ →* ℚˣ :=
  Units.map (Algebra.norm ℚ)

abbrev rationalUnits (E : Type v) [Field E] [CharZero E] : ℚˣ →* Eˣ :=
  Units.map (algebraMap ℚ E).toMonoidHom

abbrev infinityValue (a : (L →ₐ[ℚ] ℂ) → ℕ) :=
  monomial (fun τ ↦ (a τ : ℤ))

theorem RealPart.real_value (h : RealPart F J)
    (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n) (x : Fˣ) :
    infinityValue a (realIn F L x) = rationalUnits ℂ (signedNorm F x) ^ n := by
  obtain ⟨e,he⟩ := h.extensions
  apply Units.ext
  rw [infinityValue,monomial_eval,Units.val_pow_eq_pow_val]
  change (∏ φ, φ (algebraMap F L x.val) ^ (a φ : ℤ)) =
    (algebraMap ℚ ℂ (Algebra.norm ℚ x.val)) ^ n
  rw [Algebra.norm_eq_prod_embeddings,← Finset.prod_pow,
    ← Equiv.prod_comp e (fun φ ↦ φ (algebraMap F L x.val) ^ (a φ : ℤ)),
    Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun τ _ ↦ ?_)
  have ht : a (e (.inl τ)) + a (e (.inr τ)) = n := by rw [(he τ).1,ha]
  rw [((he τ).2 x.val).1,((he τ).2 x.val).2,zpow_natCast,zpow_natCast,← pow_add,ht]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.FixedRealUnit
section



/-! # Descent of a fixed principal idele to the maximal real subfield -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

theorem RealPart.descent (h : RealPart F J) {x : Lˣ} (hx : x = Dwork.Hecke.conjugate J x) :
    ∃ y : Fˣ, realIn F L y = x := by
  let A : Submodule F L :=
    { carrier := {t | J t = t}
      zero_mem' := map_zero _
      add_mem' := fun {a b} ha hb ↦ (map_add J a b).trans (congrArg₂ (·+·) ha hb)
      smul_mem' := fun z {v} hv ↦ by
        change J (z • v) = z • v
        change J v = v at hv
        rw [Algebra.smul_def,map_mul,h.fixed,hv] }
  have hn : A ≠ ⊤ := by
    intro he
    let φ : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨t,ht⟩ := h.imaginary φ
    have hf : J t = t := show t ∈ A by rw [he]; exact Submodule.mem_top
    exact ht ((h.conjugate φ t).symm.trans (congrArg φ hf))
  have hs : Submodule.span F ({1} : Set L) ≤ A :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (map_one J)
  have he := Submodule.eq_of_le_of_finrank_le hs (by
    have hm := Submodule.finrank_lt hn
    rw [h.degree] at hm
    rw [finrank_span_singleton (one_ne_zero : (1:L) ≠ 0)]
    exact Nat.le_of_lt_succ hm)
  have hm : x.val ∈ Submodule.span F ({1} : Set L) := by
    rw [he]
    exact congrArg Units.val hx.symm
  obtain ⟨y,hy⟩ := Submodule.mem_span_singleton.mp hm
  rw [Algebra.smul_def,mul_one] at hy
  have hn : y ≠ 0 := fun he ↦ x.ne_zero (hy.symm.trans ((congrArg _ he).trans (map_zero _)))
  exact ⟨Units.mk0 y hn,Units.ext hy⟩

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.SignedFinitePart
section


/-! # Keeping the sign of a real principal idele in odd weight -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

def normSign (x : ℚˣ) : ℚˣ := if x.val < 0 then -1 else 1

def normAbs (x : ℚˣ) : ℚˣ := if x.val < 0 then -x else x

theorem sign_formula (hn : Odd n) (x : ℚˣ) :
    normSign x * ((normAbs x)⁻¹ ^ n)⁻¹ = x^n := by
  rw [inv_pow, inv_inv]
  unfold normSign normAbs
  split
  · rw [hn.neg_pow,neg_mul,one_mul,neg_neg]
  rw [one_mul]

variable {I : Type u} [CommGroup I]

def prescribe (δ m : I →* ℚˣ) (n : ℕ) : I →* ℂˣ :=
  (rationalUnits ℂ).comp (δ * (m^n)⁻¹)

theorem RealPart.principal_agreement (h : RealPart F J)
    (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n) (hn : Odd n)
    {p : Fˣ →* I} {δ m : I →* ℚˣ}
    (hd : ∀ x, δ (p x) = normSign (signedNorm F x))
    (hm : ∀ x, m (p x) = (normAbs (signedNorm F x))⁻¹) (x : Fˣ) :
    prescribe δ m n (p x) = infinityValue a (realIn F L x) := by
  rw [h.real_value ha]
  change rationalUnits ℂ (δ (p x)*(m (p x)^n)⁻¹) = _
  rw [hd,hm,sign_formula hn,map_pow]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMFiniteIdeles
section




/-! # Finite ideles of a CM field with the quadratic and modulus characters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

abbrev Ideles (K : Type u) [Field K] [NumberField K] :=
  (FiniteAdeleRing (𝓞 K) K)ˣ

abbrev diagonal (K : Type u) [Field K] [NumberField K] :
    Kˣ →* Ideles K :=
  Units.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)).toMonoidHom

theorem top_units (R : Type v) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalGroup Rˣ := by infer_instance

theorem top_ideles (K : Type u) [Field K] [NumberField K] :
    IsTopologicalGroup (Ideles K) :=
  top_units (FiniteAdeleRing (𝓞 K) K)

/-- Finite idele data for a quadratic CM extension. The congruence
subgroups may include the conductor of the quadratic character. -/
structure QuadraticData (F : Type u) [Field F] [NumberField F] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) where
  base : Ideles F →* Ideles L
  action : Ideles L →* Ideles L
  delta : Ideles F →* ℚˣ
  modulus : Ideles F →* ℚˣ
  upstairs : Ideles L →* ℚˣ
  embedded : ∀ x, base (diagonal F x) = diagonal L (realIn F L x)
  equiv : ∀ x, action (diagonal L x) = diagonal L (Dwork.Hecke.conjugate J x)
  fixed : ∀ y, action (base y) = base y
  quadratic : ∀ x, delta (diagonal F x) = normSign (signedNorm F x)
  absolute : ∀ x, modulus (diagonal F x) = (normAbs (signedNorm F x))⁻¹
  norms : ∀ t, ∃ y, base y = action t*t ∧ delta y = 1 ∧ modulus y = upstairs t
  ray : ℕ → Subgroup (Ideles L)
  opened : ∀ q, IsOpen (ray q : Set (Ideles L))
  stable : ∀ q u, u ∈ ray q → action u ∈ ray q
  integral : ∀ (q : ℕ), q.Prime → ∀ x, diagonal L x ∈ ray q →
    ∃ u : (𝓞 L)ˣ, asUnit L u = x ∧ (q : 𝓞 L) ∣ u.val - 1
  conductor : ∀ q y, base y ∈ ray q → delta y = 1 ∧ modulus y = 1
  rayClasses : ∀ q, ∃ R : Finset (Ideles L), ∀ t : Ideles L,
    ∃ r ∈ R, ∃ x : Lˣ, ∃ u ∈ ray q, t = r * diagonal L x * u

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMIdeleRelation
section


/-! # Compatibility of the principal and real prescriptions modulo an open subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

namespace QuadraticData
variable (D : QuadraticData F J) {q : ℕ} {φ : Ideles L →* ℂˣ}


def units_group (R : Type v) [CommRing R] : CommGroup Rˣ := inferInstance

scoped instance group_ideles (K : Type u) [Field K] [NumberField K] :
    CommGroup (Ideles K) :=
  units_group (FiniteAdeleRing (𝓞 K) K)

theorem kernel_relation (h : RealPart F J) (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n)
    (hn : Odd n) (hp : q.Prime) (hq : roots L < q) {x : Lˣ} {y : Ideles F}
    {t : Ideles L} (ht : t ∈ D.ray q) (hr : diagonal L x * D.base y * t = 1) :
    infinityValue a x * prescribe D.delta D.modulus n y = 1 := by
  have hc : diagonal L (x / Dwork.Hecke.conjugate J x) ∈ D.ray q := by
    have he : diagonal L (Dwork.Hecke.conjugate J x) * D.base y * D.action t = 1 := by
      simpa only [map_mul,map_one,D.equiv,D.fixed] using congrArg D.action hr
    rw [mul_assoc] at hr he
    rw [map_div,eq_inv_of_mul_eq_one_left hr,eq_inv_of_mul_eq_one_left he,
      inv_div_inv,mul_div_mul_left_eq_div]
    exact (D.ray q).div_mem (D.stable q _ ht) ht
  obtain ⟨u,hu,hu'⟩ := D.integral q hp _ hc
  obtain ⟨z,rfl⟩ := h.descent (relative_trivial h.conjugate hp hq hu hu')
  have hz : D.base (diagonal F z * y) ∈ D.ray q := by
    rw [map_mul,D.embedded,eq_inv_of_mul_eq_one_left hr]
    exact (D.ray q).inv_mem ht
  obtain ⟨hd,hm⟩ := D.conductor q _ hz
  rw [← h.principal_agreement ha hn D.quadratic D.absolute z,← map_mul]
  change rationalUnits ℂ (D.delta _ * (D.modulus _ ^ n)⁻¹) = 1
  rw [hd,hm,one_pow,inv_one,mul_one,map_one]

end QuadraticData

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RegularHeckeExtension
section


/-! # Constructing the regular algebraic character with prescribed restriction to the real subfield -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

namespace QuadraticData
variable (D : QuadraticData F J) {q : ℕ} {φ : Ideles L →* ℂˣ}

structure Agrees (a : (L →ₐ[ℚ] ℂ) → ℕ) (n q : ℕ) (φ : Ideles L →* ℂˣ) : Prop where
  principal : ∀ x, φ (diagonal L x) = infinityValue a x
  real : ∀ y, φ (D.base y) = prescribe D.delta D.modulus n y
  units : ∀ t ∈ D.ray q, φ t = 1

theorem extension (h : RealPart F J) (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n)
    (hn : Odd n) (hp : q.Prime) (hq : roots L < q) :
    ∃ φ, D.Agrees a n q φ := by
  let i := ((diagonal L).coprod D.base).coprod (D.ray q).subtype
  let b := ((infinityValue a).coprod (prescribe D.delta D.modulus n)).coprod
    (1 : D.ray q →* ℂˣ)
  have hc : i.ker ≤ b.ker := by
    rintro ⟨⟨x,y⟩,t⟩ e
    change infinityValue a x * prescribe D.delta D.modulus n y * 1 = 1
    rw [mul_one]
    exact D.kernel_relation h ha hn hp hq t.prop e
  obtain ⟨φ,hφ⟩ := principal_extension i b hc
  refine ⟨φ,?_,?_,?_⟩
  · intro x
    simpa [i,b] using hφ ((x,1),1)
  · intro y
    simpa [i,b] using hφ ((1,y),1)
  intro u hu
  simpa [i,b] using hφ ((1,1),⟨u,hu⟩)

variable {D}

theorem Agrees.norms (h : D.Agrees a n q φ) (x : Ideles L) :
    φ x * φ (D.action x) = rationalUnits ℂ (D.upstairs x)⁻¹ ^ n := by
  obtain ⟨y,hy,hd,hm⟩ := D.norms x
  rw [mul_comm,← map_mul,← hy,h.real]
  change rationalUnits ℂ (D.delta y * (D.modulus y ^ n)⁻¹) = _
  rw [hd,hm,one_mul,map_inv,map_pow,map_inv,inv_pow]

theorem Agrees.locally (h : D.Agrees a n q φ) : IsLocallyConstant φ := by
  letI := top_ideles L
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : ContinuousAt (fun y ↦ y / x) x := by
    simp only [div_eq_mul_inv]
    exact (continuous_id.mul continuous_const).continuousAt
  have ho := D.opened q
  filter_upwards [ht.preimage_mem_nhds (ho.mem_nhds (by simp; exact (D.ray q).one_mem))] with y hy
  exact div_eq_one.mp ((map_div φ y x).symm.trans (h.units _ hy))

end QuadraticData

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.IdelePowers
section


/-! # A power of each value belongs to the normal closure of the inducing field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

namespace QuadraticData
variable (D : QuadraticData F J) {q : ℕ} {φ : Ideles L →* ℂˣ}

variable {D}

theorem Agrees.representatives (h : D.Agrees a n q φ) :
    ∃ R : Finset (Ideles L), ∀ t : Ideles L, ∃ r : R, ∃ x : Lˣ,
      φ t = φ r.val * infinityValue a x := by
  obtain ⟨R,hR⟩ := D.rayClasses q
  refine ⟨R,fun t ↦ ?_⟩
  obtain ⟨r,hr,x,u,hu,rfl⟩ := hR t
  exact ⟨⟨r,hr⟩,x,by rw [map_mul,h.units _ hu,mul_one,map_mul,h.principal]⟩

theorem Agrees.ray_power (h : D.Agrees a n q φ) (t : Ideles L) :
    ∃ d : ℕ, 0 < d ∧ ∃ x : Lˣ, φ t ^ d = infinityValue a x := by
  obtain ⟨R,hR⟩ := h.representatives
  choose z x hz using fun i : ℕ ↦ hR (t^i)
  have he : ∃ i j, j < i ∧ z i = z j := by
    obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite z
    rcases lt_or_gt_of_ne hij with g|g
    · exact ⟨j,i,g,e.symm⟩
    exact ⟨i,j,g,e⟩
  obtain ⟨i,j,hij,e⟩ := he
  refine ⟨i-j,Nat.sub_pos_of_lt hij,x i / x j,?_⟩
  rw [pow_sub _ hij.le,← map_pow,← map_pow,hz,hz,e,← div_eq_mul_inv,
    mul_div_mul_left_eq_div,map_div]

omit [NumberField F] in
theorem value_normal (a : (L →ₐ[ℚ] ℂ) → ℕ) (x : Lˣ) :
    (infinityValue a x).val ∈ normalClosure ℚ L ℂ := by
  rw [infinityValue,monomial_eval]
  simp only [zpow_natCast]
  exact IntermediateField.prod_mem _ fun τ _ ↦
    pow_mem (τ.fieldRange_le_normalClosure ⟨x.val,rfl⟩) _

theorem Agrees.value_integral (h : D.Agrees a n q φ) (t : Ideles L) :
    IsIntegral ℚ (φ t).val := by
  obtain ⟨d,hd,x,hx⟩ := h.ray_power t
  apply IsIntegral.of_pow hd
  rw [← Units.val_pow_eq_pow_val,hx]
  let z : normalClosure ℚ L ℂ := ⟨_,value_normal a x⟩
  exact (Algebra.IsIntegral.isIntegral (R := ℚ) z).map (normalClosure ℚ L ℂ).val

end QuadraticData

end SinglePlace.Induction
end BUFM.PositiveBG

end
end
