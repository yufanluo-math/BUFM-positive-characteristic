import CoreBatch10512
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import KDVirtual
import CoreBatch10223
import CoreBatch10248
import KDValuation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Ultrafilter.Basic


-- RedUParam
section




/-! # Exact sections from scalar polynomials in the parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable (D : Series k A)

variable [IsDomain A] {a : A} {s n m : ℕ}

open Polynomial
open scoped Polynomial

abbrev atT : k[X] →ₐ[k] A := aeval D.t

theorem eval_mem (p : k[X]) : D.atT p ∈ D.V p.natDegree := by
  have h : D.atT p = ∑ i ∈ Finset.range (p.natDegree+1),
      p.coeff i • (D.t ^ i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp [atT,Algebra.smul_def]
  rw [h]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  exact (D.V _).smul_mem _ (D.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (D.power i))

theorem scalar {x : k} (hx : x ≠ 0) : D.Exact (algebraMap k A x) 0 := by
  have e : algebraMap k A x ≠ 0 := (map_ne_zero_iff _ (algebraMap k A).injective).mpr hx
  refine ⟨e,?_,?_⟩
  · simpa only [Algebra.smul_def,mul_one] using (D.V 0).smul_mem x D.one
  · intro b m h
    rw [zero_add,← Algebra.smul_def] at h
    simpa only [inv_smul_smul₀ hx] using (D.V m).smul_mem x⁻¹ h

theorem eval_exact {p : k[X]} (hp : p ≠ 0) : D.Exact (D.atT p) p.natDegree := by
  have hc := leadingCoeff_ne_zero.mpr hp
  change D.Exact (aeval D.t p) _
  cases e : p.natDegree with
  | zero =>
    have eq : p = C p.leadingCoeff := by
      rw [leadingCoeff,e]
      exact eq_C_of_natDegree_eq_zero e
    rw [eq,aeval_C]
    exact D.scalar hc
  | succ n =>
    let x := p.leadingCoeff
    let b := -(x⁻¹ • D.atT p.eraseLead)
    have h : b ∈ D.V n := by
      have lt := p.eraseLead_natDegree_le
      rw [e,Nat.succ_sub_one] at lt
      exact neg_mem ((D.V _).smul_mem _ (D.mono lt (D.eval_mem _)))
    have h' := (D.scalar hc).product (D.leading h)
    rw [zero_add] at h'
    have eq : aeval D.t p = algebraMap k A x * (D.t ^ (n+1) - b) := by
      conv_lhs => rw [← p.eraseLead_add_C_mul_X_pow,e,map_add,map_mul,aeval_C,aeval_X_pow]
      rw [show b = -(x⁻¹ • D.atT p.eraseLead) from rfl,sub_neg_eq_add,mul_add]
      rw [← Algebra.smul_def x (x⁻¹ • _),smul_inv_smul₀ hc,add_comm]
    rw [eq]
    exact h'

theorem eval_injective : Injective D.atT := by
  rw [injective_iff_map_eq_zero]
  exact fun p e ↦ Classical.byContradiction fun ne ↦ (D.eval_exact ne).ne e

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUPoly
section



/-! # A bounded scalar polynomial killing a specified finite quotient -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

open Polynomial
open scoped Polynomial

theorem small_relation {E : Type u} [AddCommGroup E] [Module k E] (f : k[X] →ₗ[k] E)
    {q : ℕ} (b : finrank k (Submodule.map f (degreeLT k (q+1))) ≤ q) :
    ∃ p : k[X], p ≠ 0 ∧ p.natDegree ≤ q ∧ f p = 0 := by
  have e : finrank k (degreeLT k (q+1)) = q+1 := by
    rw [(degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  haveI : FiniteDimensional k (degreeLT k (q+1)) :=
    FiniteDimensional.of_finrank_pos (by rw [e]; omega)
  have a := rank_null (degreeLT k (q+1)) f
  have ne : (degreeLT k (q+1)) ⊓ LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at a
    omega
  obtain ⟨p,hp,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have lt := mem_degreeLT.mp hp.1
  rw [degree_eq_natDegree n,Nat.cast_lt] at lt
  exact ⟨p,n,Nat.le_of_lt_succ lt,hp.2⟩

namespace Series
variable (D : Series k A) [IsDomain A]

theorem annihilator (ne : J ≠ ⊥) :
    ∃ p : k[X], p ≠ 0 ∧ p.natDegree = RR.degree k J ∧ D.atT p ∈ J := by
  haveI := D.quotient_finite ne
  let f := (reduce k J).comp D.atT.toLinearMap
  obtain ⟨p,hp,lt,e⟩ := small_relation f (q:=RR.degree k J) (Submodule.finrank_le _)
  let r := RR.degree k J - p.natDegree
  refine ⟨p * X^r,mul_ne_zero hp (pow_ne_zero _ X_ne_zero),?_,?_⟩
  · rw [natDegree_mul hp (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_X,mul_one]
    exact Nat.add_sub_of_le lt
  · have z : D.atT p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp e
    rw [map_mul]
    exact J.mul_mem_right _ z

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- KDPair
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
variable {p : ℕ} {X : Type u} [Fintype X]

def pair (A : Action G M) (B : Action G N) : Action G (M × N) where
  toFun g := (A g).prodMap (B g)
  map_one' := by rw [map_one,map_one];rfl
  map_mul' g h := by rw [map_mul,map_mul];rfl

lemma pair_spec (A : Action G M) (B : Action G N) :
    Exact A (pair A B) B (AddMonoidHom.inl _ _) (AddMonoidHom.snd _ _) := by
  refine ⟨fun g x => Prod.ext rfl (map_zero (B g)).symm,fun g x => rfl,?_,?_,?_⟩
  · exact fun x y h => congrArg Prod.fst h
  · exact fun y => ⟨(0,y),rfl⟩
  · rintro ⟨x,y⟩
    exact ⟨fun h => ⟨x,Prod.ext rfl h.symm⟩,fun ⟨m,h⟩ => (congrArg Prod.snd h).symm⟩

namespace Archimedean
variable [MulAction G X]
lemma average (A : Action G M) [Fintype G] (D : X → M →+ ℝ)
    (e : ∀ g x m, D (g • x) (A g m) = D x m)
    (h : ∀ x : X, ∃ m, ∀ y, y ≠ x → D y m < 0) :
    ∃ u : X → M, (∀ g x, A g (u x) = u (g • x)) ∧ ∀ x y, y ≠ x → D y (u x) < 0 := by
  choose f hf using h
  refine ⟨fun x => ∑ g : G, A g (f (g⁻¹ • x)),?_,?_⟩
  · intro g x
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun y => ?_)
    change A g (A y (f (y⁻¹ • x))) = A (g*y) (f ((g*y)⁻¹ • (g • x)))
    rw [mul_inv_rev,mul_smul,inv_smul_smul,act_mul]
  · intro x y hxy
    rw [map_sum]
    apply Finset.sum_neg _ Finset.univ_nonempty
    intro g _
    rw [show D y (A g (f (g⁻¹ • x))) = D (g⁻¹ • y) (f (g⁻¹ • x)) by
      rw [← e g (g⁻¹ • y),smul_inv_smul]]
    exact hf _ _ (fun h => hxy (MulAction.injective _ h))
end Archimedean
end BUFM.PositiveBG.Signed
end

end


-- KDSignAction
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Archimedean
open Orbit
variable {p : ℕ} [Fact p.Prime] {X : Type u} [Fintype X] [MulAction G X]
lemma weighted_eq (A : Action G M) (u : X → M) (e : ∀ g x, A g (u x) = u (g • x)) :
    LocalRank.Equivariant (plain G X) (pair A (LocalRank.trivial G axis.{u})) (weighted u) := by
  intro g f
  apply Prod.ext
  · change (∑ x, f (g⁻¹ • x) • u x) = A g (∑ x, f x • u x)
    rw [map_sum]
    symm
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun x => ?_)
    change A g (f x • u x) = f (g⁻¹ • (g • x)) • u (g • x)
    rw [map_zsmul,e,inv_smul_smul]
  · funext t
    change (∑ x, f (g⁻¹ • x)) = ∑ x, f x
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) f

lemma rate [Fintype G] [Module.Finite ℤ M] (A : Action G M) (D : X → M →+ ℝ)
    (e : ∀ g x m, D (g • x) (A g m) = D x m)
    (h : ∀ x : X, ∃ m, ∀ y, y ≠ x → D y m < 0) (ha : ∀ m, ∑ w, D w m = 0)
    (r : Module.finrank ℤ (M × axis.{u}) = Module.finrank ℤ (X → ℤ))
    (F : Mass G p) : Parts p M ∧ F.norm (plain G X) =
      F.norm A * F.norm (LocalRank.trivial G axis.{u}) := by
  obtain ⟨u,hu,hv⟩ := average A D e h
  have hi := sign_injective u D ha hv
  haveI := finite_coker (weighted u) hi r.symm
  have he := weighted_eq A u hu
  have S := pair_spec A (LocalRank.trivial G axis.{u})
  have hp := integer_parts PUnit.{u+1} p
  have hM := S.left_part ((exact_range he hi).middle (integer_parts X p) (finite_parts _ _)) hp
  exact ⟨hM,(F.norm_embed he hi (integer_parts X p)).trans (F.norm_exact S hM hp)⟩
end Archimedean
end BUFM.PositiveBG.Signed
end

end


-- KDDirichlet
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Archimedean
open NumberField NumberField.InfinitePlace Dvr Orbit
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] (σ : G →* RingAut K)

def arch : MulAction G (InfinitePlace K) where
  smul g w := w.comap (σ g⁻¹).toRingHom
  one_smul w := by
    change w.comap (σ 1⁻¹).toRingHom = w
    rw [inv_one,map_one]
    rfl
  mul_smul g h w := by
    change w.comap (σ (g*h)⁻¹).toRingHom = _
    rw [mul_inv_rev,map_mul]
    rfl

def int_aut : G →* RingAut (𝓞 K) where
  toFun g := RingOfIntegers.mapRingEquiv (σ g)
  map_one' := by rw [map_one];rfl
  map_mul' g h := by rw [map_mul];rfl

def ordinary := Dvr.unitAction (int_aut σ)

def logs (w : InfinitePlace K) : Dvr.units (𝓞 K) →+ ℝ where
  toFun x := w.mult * Real.log (w ↑x.toMul)
  map_zero' := by simp
  map_add' x y := by simp [Real.log_mul,mul_add]

lemma logs_equiv (g : G) (w : InfinitePlace K) (m : Dvr.units (𝓞 K)) :
    letI := arch σ
    logs (g • w) (ordinary σ g m) = logs w m := by
  letI := arch σ
  have hm : (g • w).mult = w.mult := by
    change (w.comap (σ g⁻¹).toRingHom).mult = _
    unfold InfinitePlace.mult
    rw [show (w.comap (σ g⁻¹).toRingHom).IsReal = w.IsReal from propext (InfinitePlace.isReal_comap_iff (σ g⁻¹))]
  change (g • w).mult * Real.log (w (σ g⁻¹ (σ g (m.toMul:K)))) =
    w.mult * Real.log (w (m.toMul:K))
  rw [hm,← show ∀ a, σ (g⁻¹*g) a = σ g⁻¹ (σ g a) from by intro a; rw [map_mul];rfl,
    inv_mul_cancel,map_one]
  rfl

lemma dirichlet [Finite G] {p : ℕ} [Fact p.Prime] (F : Mass G p) :
    letI := arch σ
    Parts p (Dvr.units (𝓞 K)) ∧ F.norm (plain G (InfinitePlace K)) =
      F.norm (ordinary σ) * F.norm (LocalRank.trivial G axis.{u}) := by
  letI := Fintype.ofFinite G
  letI := arch σ
  refine rate (ordinary σ) logs (logs_equiv σ) ?_ (fun x => Units.sum_mult_mul_log x.toMul)
    (unit_rank K) F
  intro w
  obtain ⟨u,h⟩ := Units.dirichletUnitTheorem.exists_unit K w
  refine ⟨Additive.ofMul u,fun v hv => ?_⟩
  exact mul_neg_of_pos_of_neg (by exact_mod_cast (mult_pos (w:=v))) (h v hv)
end Archimedean
end BUFM.PositiveBG.Signed
end

end


-- KDFour
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
variable {T : Type u} [AddCommGroup T] {D : Action G T}
variable {i : M →+ N} {q : N →+ L} {j : L →+ T}
variable {p : ℕ} (F : Mass G p)

lemma Mass.four [Finite M] [Finite L] [Finite T]
    (a : LocalRank.Equivariant A B i) (b : LocalRank.Equivariant B C q)
    (c : LocalRank.Equivariant C D j) (hi : Function.Injective i) (hj : Function.Surjective j)
    (k : ∀ y, q y = 0 ↔ ∃ x, i x = y) (l : ∀ z, j z = 0 ↔ ∃ y, q y = z)
    (hy : Killed p N) (hz : Killed p L) :
    Finite N ∧ F.value B * F.value D = F.value A * F.value C := by
  haveI := exact_finite i q (AddSubgroup.ext k)
  have e : Exact A B (image b) i q.rangeRestrict :=
    ⟨a,image_eq _,hi,q.rangeRestrict_surjective,fun y =>
      (Subtype.ext_iff).trans (k y)⟩
  have t : Exact (image b) C D q.range.subtype j :=
    ⟨fun _ _ => rfl,c,Subtype.val_injective,hj,fun z =>
      (l z).trans ⟨fun h => ⟨⟨z,h⟩,rfl⟩,by rintro ⟨r,rfl⟩; exact r.property⟩⟩
  refine ⟨this,?_⟩
  rw [F.add e hy,F.add t hz,mul_assoc]
end BUFM.PositiveBG.Signed
end

end


-- RedUAdd
section


/-! # Additivity of colength in a Dedekind algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

theorem rank_by_kernel {M : Type u} [AddCommGroup M] [Module k M] {f : A →ₗ[k] M}
    (e : LinearMap.ker f = I.restrictScalars k) : finrank k (LinearMap.range f) = degree k I := by
  have h := (LinearMap.quotKerEquivOfSurjective (reduce k I)
    (Ideal.Quotient.mkₐ_surjective k _)).finrank_eq
  rw [ker_reduce] at h
  rw [← f.quotKerEquivRange.finrank_eq,e]
  exact h

theorem add_prime [IsDedekindDomain A] {P : Ideal A} (hI : I ≠ ⊥) (hp : Prime P)
    [FiniteDimensional k (A ⧸ I*P)] :
    degree k (I*P) = degree k I + degree k P := by
  obtain ⟨x,hx,_,e⟩ := prime_choice hp hI
  let f := (reduce k (I*P)).comp (LinearMap.mulLeft k x)
  have hf : LinearMap.ker f = P.restrictScalars k := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem.trans (generator_kernel hI hx e a)
  let h : I*P ≤ I := Ideal.mul_le_right
  let g : A ⧸ I*P →ₐ[k] A ⧸ I :=
    { Ideal.Quotient.factor h with commutes' := fun _ ↦ rfl }
  have hg : LinearMap.range g.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h)
  have r : LinearMap.ker g.toLinearMap = LinearMap.range f := by
    ext a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    constructor
    · intro ha
      have z : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
      rw [← e,Submodule.mem_sup] at z
      obtain ⟨b,hb,c,hc,rfl⟩ := z
      obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hb
      exact ⟨d,show Ideal.Quotient.mk (I*P) (x*d) = _ from
        (map_add _ _ _ |>.trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hc,add_zero])).symm⟩
    · rintro ⟨b,hb⟩
      rw [← hb]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right b hx)
  have q := g.toLinearMap.finrank_range_add_finrank_ker
  rw [hg,r,finrank_top,rank_by_kernel hf] at q
  exact q.symm

namespace Series
variable [IsDedekindDomain A] (D : Series k A)
include D

theorem degree_mul (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    degree k (I*J) = degree k I + degree k J := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hJ rfl).elim
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.mp hx,Ideal.mul_top]
    have h : Subsingleton (A ⧸ (⊤ : Ideal A)) := by
      constructor
      intro x y
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr Submodule.mem_top
    simp [degree,Module.finrank_zero_of_subsingleton]
  | h₃ a p ha hp ih =>
    have ap : a*p ≠ ⊥ := mul_ne_zero ha hp.ne_zero
    have ia : I*a ≠ ⊥ := mul_ne_zero hI ha
    haveI := D.quotient_finite ap
    haveI := D.quotient_finite (mul_ne_zero ia hp.ne_zero)
    rw [mul_comm p a,← mul_assoc,add_prime ia hp,add_prime ha hp,ih ha,add_assoc]

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUResidual
section



/-! # Effective representatives with a fixed residual degree -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable (D : Series k A)

open Polynomial
open scoped Polynomial
variable [IsDedekindDomain A] {a : A} {s n m q b r : ℕ}

structure Mark (q : ℕ) where
  I : Ideal A
  p : k[X]
  ne : I ≠ ⊥
  card : RR.degree k I = q
  nz : p ≠ 0
  deg : p.natDegree = q
  inside : D.atT p ∈ I

namespace Mark
variable {D} (C : D.Mark q)

abbrev elem := D.atT C.p

theorem exact_elem : D.Exact C.elem q := by
  have e := D.eval_exact C.nz
  rw [C.deg] at e
  exact e

theorem exists_mark (ne : J ≠ ⊥) (e : RR.degree k J = q) :
    ∃ C : D.Mark q, C.I = J := by
  obtain ⟨p,nz,deg,inside⟩ := D.annihilator ne
  exact ⟨⟨J,p,ne,e,nz,deg.trans e,inside⟩,rfl⟩

def scale (c : k) (hc : c ≠ 0) : D.Mark q where
  I := C.I
  p := Polynomial.C c * C.p
  ne := C.ne
  card := C.card
  nz := mul_ne_zero (C_ne_zero.mpr hc) C.nz
  deg := by
    rw [natDegree_mul (C_ne_zero.mpr hc) C.nz,natDegree_C,zero_add,C.deg]
  inside := by rw [map_mul]; exact C.I.mul_mem_left _ C.inside

end Mark

structure Residual (J : Ideal A) (n r : ℕ) where
  f : A
  C : D.Mark (r*D.d)
  exact_f : D.Exact f (n+r)
  factor : principal f = J*C.I

variable {D}

theorem Regular.residual (h : D.Regular s) (ne : J ≠ ⊥) (card : RR.degree k J = n * D.d)
    (hr : 2*s < r) : Nonempty (D.Residual J n r) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have b : RR.degree k J + 2*s*D.d ≤ (n+v)*D.d := by
    rw [card,add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  obtain ⟨a,ha,he⟩ := h.lift ne b (D.t ^ ((n+v)+1))
  let f := D.t ^ ((n+v)+1) - a
  have ex : D.Exact f (n+v.succ) := D.leading ha
  obtain ⟨I,hi⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr he)
  change principal f = J*I at hi
  have nz : I ≠ ⊥ := by
    rintro rfl
    have z := ex.ne
    exact z (Ideal.span_singleton_eq_bot.mp (by simpa [principal] using hi))
  have eq := ex.index
  rw [hi,D.degree_mul ne nz,card,add_mul] at eq
  obtain ⟨C,rfl⟩ := Mark.exists_mark (D:=D) nz (Nat.add_left_cancel eq)
  exact ⟨⟨f,C,ex,hi⟩⟩

#print axioms Regular.residual

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUDual
section


/-! # The complementary ideal of a bounded equation -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

theorem principal_mul (a b : A) : principal (a*b) = principal a * principal b :=
  (Ideal.span_singleton_mul_span_singleton _ _).symm

theorem principal_ne {a : A} (h : a ≠ 0) : principal a ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr h

theorem pair_ne [IsDedekindDomain A] (i : I ≠ ⊥) (j : J ≠ ⊥) : I*J ≠ ⊥ :=
  mul_ne_zero i j

theorem divide_element [IsDedekindDomain A] {x y : A} (hx : x ≠ 0)
    (e : principal y = principal x * I) :
    ∃ a : A, x*a = y ∧ principal a = I := by
  have z : y ∈ principal x * I := e ▸ Ideal.mem_span_singleton.mpr dvd_rfl
  obtain ⟨a,_,rfl⟩ := Ideal.mem_span_singleton_mul.mp z
  rw [principal_mul] at e
  exact ⟨a,rfl,mul_left_cancel₀ (principal_ne hx) e⟩

namespace Series.Mark

variable [IsDedekindDomain A] {D : Series k A} {q : ℕ} (C : D.Mark q)

def dual : Ideal A := (Ideal.dvd_iff_le.mpr
  ((Ideal.span_singleton_le_iff_mem C.I).mpr C.inside)).choose

theorem pair : C.I * C.dual = principal C.elem :=
  (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem C.I).mpr C.inside)).choose_spec.symm

theorem dual_ne : C.dual ≠ ⊥ := by
  have n := principal_ne C.exact_elem.ne
  rw [← C.pair] at n
  exact right_ne_zero_of_mul n

theorem dual_deg : RR.degree k C.dual + q = q * D.d := by
  have h := C.exact_elem.index
  rw [← C.pair,D.degree_mul C.ne C.dual_ne,C.card,add_comm] at h
  exact h

theorem dual_elem : C.elem ∈ C.dual :=
  (Ideal.span_singleton_le_iff_mem _).mp (show principal C.elem ≤ C.dual by
    rw [← C.pair]
    exact Ideal.mul_le_left)

theorem mem_dual {a : A} : a ∈ C.dual ↔ ∀ x ∈ C.I, C.elem ∣ a*x := by
  rw [← Ideal.span_singleton_le_iff_mem,← cancel_le C.ne,C.pair,mul_comm,
    Ideal.span_singleton_mul_le_iff]
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ Ideal.mem_span_singleton

end Series.Mark
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUBridge
section


/-! # Linear constraints transporting two effective representatives -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable {D : Series k A}

open Polynomial
open scoped Polynomial
variable [IsDedekindDomain A] {a : A} {s n m q b r : ℕ}

namespace Mark
variable (C N : D.Mark q) (B : D.Mark b)

def relation : Ideal A := C.dual * B.dual * N.I

abbrev space := D.cut (C.relation N B) (q+b)

theorem ne_relation : C.relation N B ≠ ⊥ :=
  pair_ne (pair_ne C.dual_ne B.dual_ne) N.ne

theorem degree_relation : RR.degree k (C.relation N B) + b = (q+b) * D.d := by
  rw [relation,D.degree_mul (pair_ne C.dual_ne B.dual_ne) N.ne,D.degree_mul C.dual_ne B.dual_ne,
    N.card,add_mul]
  have := C.dual_deg
  have := B.dual_deg
  omega

theorem pair_relation :
    C.I * B.I * C.relation N B = principal (C.elem * B.elem) * N.I := by
  rw [relation,principal_mul,← C.pair,← B.pair]
  ac_rfl

theorem in_relation : C.elem * B.elem * N.elem ∈ C.relation N B :=
  Ideal.mul_mem_mul (Ideal.mul_mem_mul C.dual_elem B.dual_elem) N.inside

theorem single {g x : A} (hg : g ∈ C.relation N B) (hx : x ∈ C.I) :
    ∃ y ∈ N.I, C.elem * y = g*x := by
  have e : g*x ∈ principal C.elem * N.I := by
    rw [← C.pair,mul_assoc,mul_comm g x]
    refine Ideal.mul_mem_mul hx ?_
    rw [relation,mul_right_comm] at hg
    exact Ideal.mul_le_right hg
  exact Ideal.mem_span_singleton_mul.mp e

theorem both {g x u : A} (hg : g ∈ C.relation N B) (hx : x ∈ C.I) (hu : u ∈ B.I) :
    ∃ y ∈ N.I, (C.elem*B.elem)*y = g*u*x := by
  have e : g*u*x ∈ principal (C.elem*B.elem)*N.I := by
    rw [← C.pair_relation,show g*u*x = x*u*g by ac_rfl]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hu) hg
  exact Ideal.mem_span_singleton_mul.mp e

theorem single_degree {g : A} (hg : g ∈ C.space N B) {x : A} (hx : x ∈ D.cut C.I s) :
    g*x ∈ times C.elem (D.cut N.I (s+b)) := by
  obtain ⟨y,hy,e⟩ := C.single N B hg.2 hx.2
  refine mem_times.mpr ⟨y,⟨C.exact_elem.cancel ?_,hy⟩,e⟩
  rw [e,show q+(s+b) = q+b+s by omega]
  exact D.prod hg.1 hx.1

theorem both_degree {g : A} (hg : g ∈ C.space N B) {x u : A}
    (hx : x ∈ D.cut C.I s) (hu : u ∈ D.cut B.I m) :
    g*u*x ∈ times (C.elem*B.elem) (D.cut N.I (s+m)) := by
  obtain ⟨y,hy,e⟩ := C.both N B hg.2 hx.2 hu.2
  refine mem_times.mpr ⟨y,⟨(C.exact_elem.product B.exact_elem).cancel ?_,hy⟩,e⟩
  rw [e,show q+b+(s+m) = q+b+m+s by omega]
  exact D.prod (D.prod hg.1 hu.1) hx.1

end Mark
end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- PointGrowth
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

/-- The span of the first n+1 translates of E. -/
def hull (E : Submodule k A) : ℕ → Submodule k A
  | 0 => E
  | i+1 => hull E i ⊔ times D.t (hull E i)

@[simp] theorem hull_zero (E : Submodule k A) : D.hull E 0 = E := rfl

theorem hull_step (E : Submodule k A) (n : ℕ) :
    D.hull E (n+1) = D.hull E n ⊔ times D.t (D.hull E n) := rfl

theorem hull_mono (E : Submodule k A) : Monotone (D.hull E) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

theorem shift_hull {x : A} (h : x ∈ D.hull E n) :
    D.t*x ∈ D.hull E (n+1) :=
  Submodule.mem_sup_right (mem_times.mpr ⟨x,h,rfl⟩)

theorem hull_sub {s : ℕ} (h : E ≤ D.V s) (n : ℕ) : D.hull E n ≤ D.V (s+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [hull_step,← add_assoc]
    refine sup_le (ih.trans (D.mono (Nat.le_succ _))) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_times.mp hx
    rw [add_comm _ 1]
    exact D.prod D.param (ih hy)

instance hull_finite (E : Submodule k A) [FiniteDimensional k E] (n : ℕ) :
    FiniteDimensional k (D.hull E n) := by
  induction n with
  | zero => exact inferInstanceAs (FiniteDimensional k E)
  | succ n ih => rw [hull_step]; infer_instance

variable [IsDomain A] {D} {a : A}

theorem Regular.extend (r : D.Regular s) (ha : times a (D.V s) ≤ E) (n : ℕ) :
    times a (D.V (s+n)) ≤ D.hull E n := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    intro x H
    obtain ⟨x,hx,rfl⟩ := mem_times.mp H
    have hx' : reduce k (principal D.t) x ∈ D.residues (principal D.t) s := by
      rw [r s le_rfl]
      exact Submodule.mem_top
    obtain ⟨y,hy,he⟩ := hx'
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he.symm)
    have hz' : z ∈ D.V (s+n) := by
      apply D.sat
      rw [← hz,add_assoc]
      exact sub_mem hx (D.mono (Nat.le_add_right _ _) hy)
    have h₁ := D.hull_mono E (Nat.zero_le (n+1)) (ha (mem_times.mpr ⟨y,hy,rfl⟩))
    have h₂ := D.shift_hull (ih (mem_times.mpr ⟨z,hz',rfl⟩))
    rw [mul_left_comm,← hz, mul_sub] at h₂
    exact (sub_add_cancel (a*x) (a*y)) ▸ add_mem h₂ h₁

variable (D) [FiniteDimensional k E]

theorem hull_gap (n : ℕ) :
    finrank k (D.hull E (n+2)) + finrank k (D.hull E n) ≤
      finrank k (D.hull E (n+1)) + finrank k (D.hull E (n+1)) := by
  let U := D.hull E n
  let V := D.hull E (n+1)
  have h : times D.t U ≤ V ⊓ times D.t V :=
    le_inf le_sup_right (Submodule.map_mono (D.hull_mono E (Nat.le_succ _)))
  have a := Submodule.finrank_mono h
  have e := V.finrank_sup_add_finrank_inf_eq (times D.t V)
  rw [rank_times D.t_ne] at a e
  exact (Nat.add_le_add_left a _).trans e.le

theorem hull_upper (n c : ℕ)
    (hc : finrank k (D.hull E (n+1)) ≤ finrank k (D.hull E n) + c) (m : ℕ) :
    finrank k (D.hull E (n+m)) ≤ finrank k (D.hull E n) + m*c := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have h := D.hull_gap (E:=E) n
    have h' := ih (n+1) (by rw [show n+1+1 = n+2 by omega] ; omega)
    rw [show n+m.succ = n+1+m by omega, Nat.succ_mul]
    omega

theorem hull_lower (r : D.Regular s) (ne : a ≠ 0) (h : times a (D.V s) ≤ E) (n : ℕ) :
    finrank k E + n * D.d ≤ finrank k (D.hull E n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc]
    by_contra! bad
    let m := finrank k (D.hull E n) + 1
    have u := D.hull_upper (E:=E) n (D.d-1) (by omega) m
    have l := Submodule.finrank_mono (r.extend h (n+m))
    rw [rank_times ne] at l
    change D.size _ ≤ _ at l
    rw [r.growth le_rfl,add_mul] at l
    have pos := D.d_pos
    have e : m * D.d = m * (D.d-1) + m := by
      rw [← Nat.mul_succ, show (D.d-1).succ = D.d by omega]
    unfold m at *
    omega

#print axioms hull_lower

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointTend
section




noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
open Filter Topology
variable {k A B : Type u} [NontriviallyNormedField k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {ι : Type v} {l : Filter ι} {x y : ι → A} {a b : A}
    {V W : Submodule k A}

/-- Weak convergence suffices; multiplication below is used on bounded-degree slices. -/
def Arrives (k : Type u) [NontriviallyNormedField k] {A : Type u}
    [AddCommGroup A] [Module k A] (l : Filter ι) (x : ι → A) (a : A) : Prop :=
  ∀ f : A →ₗ[k] k, Tendsto (fun i ↦ f (x i)) l (𝓝 (f a))

theorem separating (k : Type u) [NontriviallyNormedField k] {B : Type u} [AddCommGroup B]
    [Module k B] {a : B} (ne : a ≠ 0) : ∃ f : B →ₗ[k] k, f a ≠ 0 := by
  let b := Basis.ofVectorSpace k B
  by_contra! h
  apply ne
  apply b.repr.injective
  ext i
  simpa using (h (b.coord i))

theorem arrives_const (a : A) : Arrives k l (fun _ ↦ a) a :=
  fun _ ↦ tendsto_const_nhds

namespace Arrives
theorem linear (h : Arrives k l x a) (f : A →ₗ[k] B) :
    Arrives k l (fun i ↦ f (x i)) (f a) := fun g ↦ h (g.comp f)

theorem comp {δ : Type w} {p : Filter δ} {f : δ → ι}
    (h : Arrives k l x a) (hf : Tendsto f p l) : Arrives k p (fun i ↦ x (f i)) a :=
  fun g ↦ (h g).comp hf

theorem congr (h : Arrives k l x a) (e : x =ᶠ[l] y) : Arrives k l y a :=
  fun g ↦ (h g).congr' (e.mono fun _ hi ↦ congrArg g hi)

theorem add (h : Arrives k l x a) (hy : Arrives k l y b) :
    Arrives k l (fun i ↦ x i + y i) (a+b) := by
  intro g
  simp only [map_add]
  exact (h g).add (hy g)

theorem sub (h : Arrives k l x a) (hy : Arrives k l y b) :
    Arrives k l (fun i ↦ x i - y i) (a-b) := by
  intro g
  simp only [map_sub]
  exact (h g).sub (hy g)

theorem scale {c : ι → k} {d : k} (h : Arrives k l x a) (hc : Tendsto c l (𝓝 d)) :
    Arrives k l (fun i ↦ c i • x i) (d • a) := by
  intro g
  simp only [map_smul]
  exact hc.smul (h g)

theorem sum {δ : Type w} {v : δ → ι → A} {p : δ → A} (s : Finset δ)
    (hv : ∀ j ∈ s, Arrives k l (v j) (p j)) :
    Arrives k l (fun i ↦ ∑ j ∈ s, v j i) (∑ j ∈ s, p j) := by
  intro g
  simp only [map_sum]
  exact tendsto_finset_sum s fun j hj ↦ hv j hj g

theorem mem [l.NeBot] (h : Arrives k l x a) (hv : ∀ᶠ i in l, x i ∈ V) : a ∈ V := by
  by_contra he
  obtain ⟨g,hg⟩ := separating k (mt (Submodule.Quotient.mk_eq_zero V).mp he)
  apply hg
  apply tendsto_nhds_unique (h (g.comp V.mkQ))
  exact tendsto_const_nhds.congr' (hv.mono fun i hi ↦ by
    simp [Submodule.Quotient.mk_eq_zero V |>.mpr hi])

theorem ev_ne [l.NeBot] (h : Arrives k l x a) (ha : a ≠ 0) : ∀ᶠ i in l, x i ≠ 0 := by
  obtain ⟨g,hg⟩ := separating k ha
  exact ((h g).eventually_ne hg).mono fun i hi he ↦ hi (by simp [he])

end Arrives

theorem coordinates (V : Submodule k A) [FiniteDimensional k V] :
    ∃ (b : Fin (finrank k V) → A) (f : Fin (finrank k V) → A →ₗ[k] k),
      (∀ i, b i ∈ V) ∧ ∀ x ∈ V, (∑ i, f i x • b i) = x := by
  let b := finBasis k V
  choose f hf using fun i ↦ (b.coord i).exists_extend
  refine ⟨fun i ↦ b i,f,fun i ↦ (b i).property,fun x hx ↦ ?_⟩
  let y : V := ⟨x,hx⟩
  have e (i) : f i x = (b.repr y) i := LinearMap.congr_fun (hf i) y
  simp_rw [e]
  exact_mod_cast congrArg V.subtype (b.sum_repr y)

theorem Arrives.bilinear [l.NeBot] (h : Arrives k l x a) (hy : Arrives k l y b)
    (f : A →ₗ[k] A →ₗ[k] B) [FiniteDimensional k V] (hv : ∀ᶠ i in l, x i ∈ V) :
    Arrives k l (fun i ↦ f (x i) (y i)) (f a b) := by
  obtain ⟨e,g,_,he⟩ := coordinates V
  have t := Arrives.sum (k:=k) (v:=fun j i ↦ g j (x i) • f (e j) (y i))
    (p:=fun j ↦ g j a • f (e j) b) univ fun j _ ↦ (hy.linear (f (e j))).scale (h (g j))
  have eq {z : A} (hz : z ∈ V) (w : A) :
      (∑ j, g j z • f (e j) w) = f z w := by
    simpa [LinearMap.sum_apply] using congrArg (fun t ↦ f t w) (he z hz)
  rw [eq (h.mem hv)] at t
  exact t.congr (hv.mono fun i hi ↦ eq hi (y i))

section Ring
variable {R : Type u} [CommRing R] [Algebra k R] {x y : ι → R} {a b : R} {U : Submodule k R}

theorem Arrives.mul [l.NeBot] (h : Arrives k l x a) (hy : Arrives k l y b)
    [FiniteDimensional k U] (hv : ∀ᶠ i in l, x i ∈ U) :
    Arrives k l (fun i ↦ x i * y i) (a*b) :=
  h.bilinear hy (LinearMap.mul k R) hv

end Ring

end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointOrbit
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

variable {D} {a x y z : A}

theorem hull_ideal (D : Series k A) (E : Submodule k A) (n : ℕ) :
    D.hull E n ≤ (Ideal.span (E : Set A)).restrictScalars k := by
  induction n with
  | zero => exact fun _ h ↦ Ideal.subset_span h
  | succ n ih =>
    rw [D.hull_step]
    refine sup_le ih ?_
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_times.mp hw
    exact Ideal.mul_mem_left _ _ (ih hu)

theorem orbit_dvd [IsDedekindDomain A] (hx : x ∈ E) (ne : x ≠ 0)
    (h : ∀ u ∈ E, y*u ∈ times a (D.hull E b)) : a ∣ y := by
  let I := Ideal.span (E : Set A)
  have hI : I ≠ ⊥ := by
    have e : x ∈ I := Ideal.subset_span hx
    intro f
    exact ne (Ideal.mem_bot.mp (f ▸ e))
  suffices g : I * principal y ≤ I * principal a by
    exact Ideal.mem_span_singleton.mp ((cancel_le hI).mp g (Ideal.mem_span_singleton.mpr dvd_rfl))
  rw [show I * principal y = _ from Ideal.span_mul_span' _ _,Ideal.span_le]
  intro w hw
  obtain ⟨u,hu,r,hr,rfl⟩ := Set.mem_mul.mp hw
  obtain rfl := Set.mem_singleton_iff.mp hr
  obtain ⟨v,hv,he⟩ := mem_times.mp (h u hu)
  exact Ideal.mem_mul_span_singleton.mpr
    ⟨v,D.hull_ideal E b hv,by rw [mul_comm,he,mul_comm]⟩

theorem hull_advance (h : ∀ u ∈ E, z*u ∈ D.hull E b) (m : ℕ) :
    ∀ u ∈ D.hull E m, z*u ∈ D.hull E (b+m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro u hu
    rw [D.hull_step] at hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨w',hw',rfl⟩ := mem_times.mp hw
    rw [mul_add,mul_left_comm z,← add_assoc]
    exact add_mem (D.hull_mono E (Nat.le_succ _) (ih v hv)) (D.shift_hull (ih _ hw'))

theorem orbit_pow (h : ∀ u ∈ E, z*u ∈ D.hull E b) (hx : x ∈ E) (n : ℕ) :
    z^n*x ∈ D.hull E (n*b) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_assoc,Nat.succ_mul,add_comm _ b]
    exact hull_advance h _ _ ih

/-- Saturation along the infinity chart. Below this will follow from a second Dedekind chart. -/
def PoleSaturated (D : Series k A) : Prop :=
  ∀ {a x : A} {s b : ℕ}, x ≠ 0 → (∀ n : ℕ, a^n*x ∈ D.V (s+n*b)) → a ∈ D.V b

theorem orbit_quotient [IsDedekindDomain A] (hD : D.PoleSaturated) (sub : E ≤ D.V s)
    (hx : x ∈ E) (ne : x ≠ 0) (ha : a ≠ 0)
    (h : ∀ u ∈ E, y*u ∈ times a (D.hull E b)) :
    ∃ z ∈ D.V b, y = a*z := by
  obtain ⟨z,rfl⟩ := orbit_dvd hx ne h
  have m (u) (hu : u ∈ E) : z*u ∈ D.hull E b := by
    obtain ⟨v,hv,e⟩ := mem_times.mp (h u hu)
    rw [mul_assoc] at e
    rwa [← mul_left_cancel₀ ha e]
  exact ⟨z,hD ne (fun n ↦ D.hull_sub sub _ (orbit_pow m hx n)), rfl⟩

#print axioms orbit_quotient

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointCompact
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
open Filter Topology
variable {k A B : Type u} [NontriviallyNormedField k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {ι : Type v} {l : Filter ι} {x y : ι → A} {a b : A}
    {V W : Submodule k A}

variable [CompleteSpace k] [LocallyCompactSpace k] {p : Ultrafilter ι}

/-- Compactness up to homothety, valid over every local field. -/
theorem scale_limit (V : Submodule k A) [FiniteDimensional k V]
    (hv : ∀ᶠ i in p, x i ∈ V) (ne : ∀ᶠ i in p, x i ≠ 0) :
    ∃ (c : ι → k) (a : A), (∀ i, c i ≠ 0) ∧ a ≠ 0 ∧
      Arrives k p (fun i ↦ c i • x i) a := by
  obtain ⟨b,g,_,hb⟩ := coordinates V
  have ex (i : ι) (h : x i ∈ V) (e : x i ≠ 0) :
      ∃ j, g j (x i) ≠ 0 ∧ ∀ s, ‖g s (x i)‖ ≤ ‖g j (x i)‖ := by
    have a : ∃ j, g j (x i) ≠ 0 := by
      by_contra! z
      exact e (by simpa [z] using (hb (x i) h).symm)
    obtain ⟨l,hl⟩ := a
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun t ↦ ‖g t (x i)‖) ⟨l,mem_univ l⟩
    exact ⟨j,norm_pos_iff.mp ((norm_pos_iff.mpr hl).trans_le (hj l (mem_univ _))),
      fun s ↦ hj s (mem_univ s)⟩
  have he : ∀ᶠ i in p, ∃ j, g j (x i) ≠ 0 ∧ ∀ s, ‖g s (x i)‖ ≤ ‖g j (x i)‖ :=
    (hv.and ne).mono fun i h ↦ ex i h.1 h.2
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  let c (i : ι) := if g j (x i) = 0 then 1 else (g j (x i))⁻¹
  have hc (i) : c i ≠ 0 := by unfold c; split <;> simp_all only [ne_eq, one_ne_zero,
    not_false_eq_true,inv_eq_zero]
  let a (l) (i) := c i * g l (x i)
  have bound (l) : ∀ᶠ i in p, a l i ∈ Metric.closedBall (0:k) 1 := by
    filter_upwards [hj] with i h
    simp only [a,c,if_neg h.1,Metric.mem_closedBall,dist_zero_right,norm_mul,norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr h.1)).mpr (by simpa using h.2 l)
  haveI : ProperSpace k := ProperSpace.of_locallyCompact_module k k
  have e (l) : ∃ d, Tendsto (a l) p (𝓝 d) := by
    obtain ⟨d,_,hd⟩ := (isCompact_closedBall (0:k) 1).ultrafilter_le_nhds'
      (p.map (a l)) (Ultrafilter.mem_map.mpr (bound l))
    exact ⟨d,hd⟩
  choose d hd using e
  let z := ∑ l, d l • b l
  have conv : Arrives k p (fun i ↦ c i • x i) z := by
    refine (Arrives.sum (k:=k) (v:=fun l i ↦ a l i • b l)
      (p:=fun l ↦ d l • b l) univ (fun l _ ↦ (arrives_const _).scale (hd l))).congr ?_
    filter_upwards [hv] with i hi
    simp only [a,mul_smul,← Finset.smul_sum,hb _ hi]
  refine ⟨c,z,hc,?_,conv⟩
  have t : Tendsto (fun i ↦ g j (c i • x i)) p (𝓝 1) :=
    tendsto_const_nhds.congr' (hj.mono fun i h ↦ by simp [c, h.1])
  have eq := tendsto_nhds_unique (conv (g j)) t
  intro hz
  simp [hz] at eq

end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointLimit
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
open Filter Topology
variable {k A B : Type u} [NontriviallyNormedField k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {ι : Type v} {l : Filter ι} {x y : ι → A} {a b : A}
    {V W : Submodule k A}

/-- Along a fixed filter, all weak limits of moving vectors. -/
def limits (l : Filter ι) (U : ι → Submodule k A) : Submodule k A where
  carrier := {a | ∃ x : ι → A, (∀ᶠ i in l, x i ∈ U i) ∧ Arrives k l x a}
  zero_mem' := ⟨fun _ ↦ 0, Eventually.of_forall fun _ ↦ zero_mem _, arrives_const 0⟩
  add_mem' := by
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,h'⟩
    exact ⟨_,(hx.and hy).mono fun _ e ↦ add_mem e.1 e.2,h.add h'⟩
  smul_mem' := by
    rintro c a ⟨x,hx,h⟩
    exact ⟨_,hx.mono fun i hi ↦ (U i).smul_mem c hi, h.scale tendsto_const_nhds⟩

variable {U Z : ι → Submodule k A}

theorem limits_le [l.NeBot] (h : ∀ᶠ i in l, U i ≤ V) : limits l U ≤ V := by
  rintro a ⟨x,hx,e⟩
  exact e.mem ((h.and hx).mono fun _ f ↦ f.1 f.2)

theorem limits_finite [l.NeBot] (V : Submodule k A) [FiniteDimensional k V]
    (h : ∀ᶠ i in l, U i ≤ V) : FiniteDimensional k (limits l U) :=
  Submodule.finiteDimensional_of_le (limits_le h)

theorem limits_mono (h : ∀ᶠ i in l, U i ≤ Z i) : limits l U ≤ limits l Z := by
  rintro a ⟨x,hx,e⟩
  exact ⟨x,(h.and hx).mono (fun _ f ↦ f.1 f.2),e⟩

theorem limits_reindex {δ : Type w} {q : Filter δ} {f : δ → ι} (hf : Tendsto f q l) :
    limits l U ≤ limits q (fun i ↦ U (f i)) := by
  rintro a ⟨x,hx,e⟩
  exact ⟨fun i ↦ x (f i),hf.eventually hx,e.comp hf⟩

/-- Cut the moving spaces by a fixed hyperplane transverse to the limit. -/
theorem limits_ker [l.NeBot] (ha : a ∈ limits l U) {f : A →ₗ[k] k} (ne : f a ≠ 0) :
    limits l (fun i ↦ U i ⊓ LinearMap.ker f) = limits l U ⊓ LinearMap.ker f := by
  refine le_antisymm (le_inf (limits_mono (Eventually.of_forall fun i ↦ inf_le_left))
    (limits_le (Eventually.of_forall fun _ ↦ inf_le_right))) ?_
  rintro b ⟨⟨y,hy,t⟩,hb⟩
  obtain ⟨x,hx,h⟩ := ha
  change f b = 0 at hb
  let z (i : ι) := f (x i) • y i - f (y i) • x i
  have hz : Arrives k l z (f a • b) := by
    simpa [hb] using (t.scale (h f)).sub (h.scale (t f))
  have hz' : f a • b ∈ limits l (fun i ↦ U i ⊓ LinearMap.ker f) := by
    refine ⟨z,?_,hz⟩
    filter_upwards [hx,hy] with i hi hj
    exact ⟨sub_mem ((U i).smul_mem _ hj) ((U i).smul_mem _ hi),
      LinearMap.mem_ker.mpr (by simp [z,mul_comm])⟩
  simpa [ne] using (limits l (fun i ↦ U i ⊓ LinearMap.ker f)).smul_mem (f a)⁻¹ hz'

theorem dim_ker [FiniteDimensional k V] (ha : a ∈ V) {f : A →ₗ[k] k} (ne : f a ≠ 0) :
    1 + finrank k (V ⊓ LinearMap.ker f : Submodule k A) = finrank k V := by
  have e : V.map f = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ ⟨(x / f a) • a, V.smul_mem _ ha,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne]
  have h := rank_null V f
  rwa [e,finrank_top,finrank_self] at h

variable [CompleteSpace k] [LocallyCompactSpace k] {p : Ultrafilter ι}

theorem limits_rank (V : Submodule k A) [FiniteDimensional k V] (h : ∀ᶠ i in p, U i ≤ V)
    {n : ℕ} (hn : ∀ᶠ i in p, finrank k (U i) = n) : finrank k (limits p U) = n := by
  haveI := limits_finite V h
  induction n generalizing U with
  | zero =>
    refine Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr (limits_le ?_))
    filter_upwards [h,hn] with i hi he
    haveI := Submodule.finiteDimensional_of_le hi
    exact (Submodule.finrank_eq_zero.mp he).le
  | succ n ih =>
    have ex (i : ι) : ∃ a : A, finrank k (U i) = n+1 → a ∈ U i ∧ a ≠ 0 := by
      by_cases e : finrank k (U i) = n+1
      · have nz : U i ≠ ⊥ := by intro z; rw [z,finrank_bot] at e; omega
        obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
        exact ⟨a,fun _ ↦ ⟨ha,ne⟩⟩
      · exact ⟨0,fun z ↦ False.elim (e z)⟩
    choose y hy using ex
    obtain ⟨c,a,_,ne,hc⟩ := scale_limit V ((h.and hn).mono
      fun i hi ↦ hi.1 (hy i hi.2).1) (hn.mono fun i hi ↦ (hy i hi).2)
    have ha : a ∈ limits p U :=
      ⟨_,hn.mono fun i hi ↦ (U i).smul_mem (c i) (hy i hi).1,hc⟩
    obtain ⟨f,hf⟩ := separating k ne
    let Z (i : ι) := U i ⊓ LinearMap.ker f
    have hz : ∀ᶠ i in p, Z i ≤ V := h.mono fun _ hi ↦ inf_le_left.trans hi
    haveI := limits_finite V hz
    have d : ∀ᶠ i in p, finrank k (Z i) = n := by
      filter_upwards [h,hn,(hc f).eventually_ne hf] with i hi he ef
      haveI := Submodule.finiteDimensional_of_le hi
      have z : 1 + finrank k (Z i) = n+1 :=
        (dim_ker ((U i).smul_mem (c i) (hy i he).1) ef).trans he
      omega
    have l := dim_ker ha hf
    rw [← limits_ker ha hf, ih hz d (limits_finite V hz)] at l
    omega

#print axioms limits_rank

end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointIdeal
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

open Polynomial
abbrev functional (P : A →ₐ[k] k) := RingHom.ker P
abbrev points (S : Finset (A →ₐ[k] k)) := ∏ P ∈ S, functional P

variable {S T : Finset (A →ₐ[k] k)} {P Q : A →ₐ[k] k}

theorem functional_deg (P : A →ₐ[k] k) : RR.degree k (functional P) = 1 := by
  have e : LinearMap.ker P.toLinearMap = (functional P).restrictScalars k := by ext; rfl
  rw [← rank_by_kernel e, LinearMap.range_eq_top.mpr
    (show Surjective P.toLinearMap from fun x ↦ ⟨algebraMap k A x,P.commutes x⟩),
    finrank_top,finrank_self]

theorem functional_le : functional P ≤ functional Q ↔ P = Q := by
  refine ⟨fun h ↦ ?_,fun e ↦ e ▸ le_rfl⟩
  ext x
  have u : x - algebraMap k A (P x) ∈ functional P := RingHom.mem_ker.mpr (by simp)
  have e := RingHom.mem_ker.mp (h u)
  symm
  simpa [sub_eq_zero] using e

theorem points_le : points S ≤ functional P ↔ P ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp [points,Ideal.one_eq_top,(RingHom.ker_isPrime P).ne_top]
  | @insert Q S h ih =>
    rw [points,prod_insert h,(RingHom.ker_isPrime P).mul_le,functional_le,
      mem_insert]
    exact or_congr eq_comm ih

variable [IsDedekindDomain A]

theorem le_points :
    I ≤ points S ↔ ∀ P ∈ S, I ≤ functional P := by
  refine ⟨fun h _ hp ↦ h.trans (points_le.mpr hp),?_⟩
  induction S using Finset.induction_on with
  | empty => simp [points,Ideal.one_eq_top]
  | @insert P S h ih =>
    intro hl
    obtain ⟨J,rfl⟩ := Ideal.dvd_iff_le.mpr
      (ih (fun Q hq ↦ hl Q (mem_insert_of_mem hq)))
    have e : J ≤ functional P := ((RingHom.ker_isPrime P).mul_le.mp
      (hl P (mem_insert_self _ _))).resolve_left (mt points_le.mp h)
    simp only [points,prod_insert h,mul_comm (functional P)]
    exact Ideal.mul_mono le_rfl e

theorem mem_points {x : A} : x ∈ points S ↔ ∀ P ∈ S, P x = 0 := by
  rw [← Ideal.span_singleton_le_iff_mem,le_points]
  exact forall_congr' fun P ↦ forall_congr' fun _ ↦
    (Ideal.span_singleton_le_iff_mem _).trans RingHom.mem_ker

include D
theorem functional_ne (P : A →ₐ[k] k) : functional P ≠ ⊥ := by
  intro he
  let x := D.t - algebraMap k A (P D.t)
  have hx : x ∈ functional P := RingHom.mem_ker.mpr (by simp [x])
  have z : D.atT (X-C (P D.t)) = 0 := by
    simpa [atT,x] using Ideal.mem_bot.mp (he ▸ hx)
  exact (monic_X_sub_C _).ne_zero (D.eval_injective (z.trans (map_zero _).symm))

theorem points_ne (S : Finset (A →ₐ[k] k)) : points S ≠ ⊥ :=
  prod_ne_zero_iff.mpr fun P _ ↦ D.functional_ne P

theorem points_degree (S : Finset (A →ₐ[k] k)) : RR.degree k (points S) = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have e := (D.scalar (show (1:k) ≠ 0 from one_ne_zero)).index
    simpa [points,principal] using e
  | @insert P S h ih =>
    rw [points,prod_insert h,D.degree_mul (D.functional_ne P) (D.points_ne S),
      functional_deg, ih,card_insert_of_not_mem h,add_comm]

theorem points_avoid {x : A} (hx : principal x = points S)
    (h : P ∈ S) : x ∉ functional P * functional P := by
  intro he
  have d : points S ≤ functional P * functional P := hx ▸
    (Ideal.span_singleton_le_iff_mem _).mpr he
  have e : points S = functional P * points (S.erase P) := by
    conv_lhs => rw [← insert_erase h,points,prod_insert (not_mem_erase _ _)]
  rw [e] at d
  exact not_mem_erase P S (points_le.mp ((cancel_le (D.functional_ne P)).mp d))

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end
