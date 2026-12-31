import BUFM.RealOrigin
import CoreBatch00737
import CoreBatch00202
import BUFM.ChosenView
import CoreBatch00231
import CoreBatch00733


-- Positive.GaloisRealPlace
section



/-! # Total reality detected by conjugation in the subgroup over the rational field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module PositiveBG.Completions NumberField NumberField.ComplexEmbedding
universe u v w
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (W : FieldView F K) {c : GK F} {φ : F →+* ℂ}

omit [NumberField K] in
theorem real_of_conjugates (hF : finrank ℚ F = 1) (hc : RealLift φ c)
    (hn : ∀ g, g⁻¹ * c * g ∈ W.emb.range) : RealBase K := by
  intro ψ x
  obtain ⟨ι,_,he⟩ := hc.lift
  let τ := (NumberField.ComplexEmbedding.lift (AlgebraicClosure K) ψ).comp W.e.toRingEquiv.toRingHom
  have ht : ι.comp (algebraMap F _) = τ.comp (algebraMap F _) := by
    obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp ((Embeddings.card F ℂ).trans hF)
    exact (ha _).trans (ha _).symm
  obtain ⟨g,hg⟩ := exists_comp_symm_eq_of_comp_eq ι τ ht
  let b : GK F := g.symm
  have hf (z : AlgebraicClosure F) : ι (actOn b z) = τ z := RingHom.congr_fun hg _
  have hφ : ι (actOn b (W.subfield x)) = ψ x := by
    rw [hf]
    change (NumberField.ComplexEmbedding.lift (AlgebraicClosure K) ψ) (W.e (W.subfield x)) = _
    rw [W.over,lift_algebraMap_apply]
  have hx := (W.mem_range _).mp (hn b) x
  rw [← hφ,← he]
  apply congrArg ι
  apply (actOn b⁻¹).injective
  exact hx.trans ((actOn b).symm_apply_apply _).symm

end BUFM.Reduction.FieldView

end
end


-- Positive.AdjoinConjugation
section


/-! # The quadratic index over the subgroup obtained by adjoining conjugation -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module PositiveBG.Completions NumberField NumberField.ComplexEmbedding
universe u v w
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (W : FieldView F K) {c : GK F} {φ : F →+* ℂ}

open scoped Pointwise
variable {G H : Type u} [Group G] [Group H] {U : Subgroup G}
    {j : H →* G} {x : G}

theorem central_quotient (h : ∀ g k : G, g*k*g⁻¹*k⁻¹ ∈ U) : U.Normal := by
  refine ⟨fun u hu g ↦ ?_⟩
  exact (U.mul_mem_cancel_right (U.inv_mem hu)).mp (h g u)

theorem real_subgroup [U.Normal] (he : x*x = 1) (hx : x ∉ U)
    (hj : j.range = U ⊔ Subgroup.zpowers x) : (U.comap j).index = 2 := by
  have ht : x ∈ j.range := by rw [hj]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  obtain ⟨a,ha⟩ := ht
  rw [Subgroup.index_eq_two_iff]
  refine ⟨a,fun b ↦ ?_⟩
  simp only [Subgroup.mem_comap,map_mul,ha]
  by_cases hb : j b ∈ U
  · exact Or.inr ⟨hb,fun h ↦ hx ((U.mul_mem_cancel_left hb).mp h)⟩
  refine Or.inl ⟨?_,hb⟩
  have hh : j b ∈ (j.range : Set G) := ⟨b,rfl⟩
  rw [hj,Subgroup.normal_mul] at hh
  obtain ⟨u,hu,v,hv,huv⟩ := hh
  change u * v = j b at huv
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  obtain ⟨k,rfl|rfl⟩ := Int.even_or_odd' n
  · rw [zpow_mul,zpow_two,he,one_zpow,mul_one] at huv
    exact False.elim (hb (huv ▸ hu))
  rw [← huv,zpow_add,zpow_mul,zpow_two,he,one_zpow,zpow_one,one_mul,mul_assoc,he,mul_one]
  exact hu

end BUFM.Reduction.FieldView

end
end


-- Positive.AbelianCMBase
section




/-! # The maximal real subfield of a nonreal abelian extension of a degree-one field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module PositiveBG.Completions NumberField NumberField.ComplexEmbedding
universe u v w
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (W : FieldView F K) {c : GK F} {φ : F →+* ℂ}

open scoped Pointwise
variable {G H : Type u} [Group G] [Group H] {U : Subgroup G}
    {j : H →* G} {x : G}

omit [NumberField F] [NumberField K] in
theorem misses_real (h : Nonreal K) (hc : RealLift φ c) : c ∉ W.emb.range := by
  obtain ⟨ι,_,hg⟩ := hc.lift
  obtain ⟨y,hy⟩ := h (ι.comp W.subfield.toRingHom)
  exact fun hx ↦ hy ((hg _).symm.trans (congrArg ι ((W.mem_range c).mp hx y)))

theorem abelian_cm (hF : finrank ℚ F = 1) (hc : RealLift φ c) (hn : Nonreal K)
    (h : ∀ g k : GK F, g*k*g⁻¹*k⁻¹ ∈ W.emb.range) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra L K)
      (_ : IsScalarTower F L K) (V : FieldView F L) (Q : FieldView L K),
      RealBase L ∧ finrank L K = 2 ∧ ∀ g, V.emb (Q.emb g) = W.emb g := by
  haveI := top_group (K := F)
  letI := central_quotient h
  let S := W.emb.range ⊔ Subgroup.zpowers c
  have hs : W.emb.range ≤ S := le_sup_left
  obtain ⟨Z⟩ := realization (Subgroup.isOpen_mono hs W.opened)
  have hZ : W.emb.range ≤ Z.view.emb.range := by rw [Z.image]; exact hs
  obtain ⟨a,b,Q,hq⟩ := Z.view.between W hZ
  have hu : Q.emb.range = W.emb.range.comap Z.view.emb := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,(hq g).symm⟩
    rintro ⟨g,hg⟩
    exact ⟨g,Z.view.injective ((hq g).trans hg)⟩
  refine ⟨Z.E,Z.fieldE,Z.num,Z.alg,a,b,Z.view,Q,Z.view.real_of_conjugates hF hc ?_,?_,hq⟩
  · intro g
    have h₀ := h g⁻¹ c
    rw [inv_inv] at h₀
    have hj : c ∈ Z.view.emb.range := by rw [Z.image];exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    exact (Z.view.emb.range.mul_mem_cancel_right (Z.view.emb.range.inv_mem hj)).mp (hZ h₀)
  rw [← Q.index,hu]
  exact real_subgroup hc.square (W.misses_real hn hc) Z.image

end BUFM.Reduction.FieldView

end
end


-- Positive.AbelianComposite
section



/-! # Abelianity and disjointness of the first auxiliary cyclotomic field -/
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

variable {N : Type u} [Field N] [NumberField N] [Algebra K N] [Algebra F N]
    [IsScalarTower F K N] (Z : FieldView K N)

omit [NumberField N] [Algebra F N] [IsScalarTower F K N] in
theorem pair_disjoint (hF : finrank ℚ F = 1) (a : RationalInertia.{u})
    (h : Quiet W C B) (hq : B < q) (ht : B < t) (hne : q ≠ t)
    (he : Z.emb.range = pairedKernel K q t) :
    Z.subfield.fieldRange ⊓ C = ⊥ := by
  apply Z.field_intersection
  intro x
  obtain ⟨y,hy,hxy⟩ := W.quiet_pair hF a h hq ht hne x
  rw [← he] at hxy
  obtain ⟨z,hz⟩ := hxy
  exact ⟨z,y,hy,by rw [hz,inv_mul_cancel_right]⟩

omit [NumberField N] in
theorem composite_abelian (hF : (epsilon F p).ker ≤ W.emb.range)
    (he : Z.emb.range = pairedKernel K q t) (g k : GK F) :
    g*k*g⁻¹*k⁻¹ ∈ (W.tower Z).emb.range := by
  obtain ⟨u,hu⟩ := hF (show g*k*g⁻¹*k⁻¹ ∈ (epsilon F p).ker by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,mul_comm (epsilon F p g),
      mul_assoc _ _ (epsilon F p g)⁻¹,mul_inv_cancel,mul_one,mul_inv_cancel])
  have hi (l : ℕ) [Fact l.Prime] : u ∈ (epsBar K l).ker := by
    rw [MonoidHom.mem_ker,← epsBar_view W,hu,map_mul,map_mul,map_mul,map_inv,map_inv,
      mul_comm (epsBar F l g),mul_assoc _ _ (epsBar F l g)⁻¹,mul_inv_cancel,mul_one,mul_inv_cancel]
  have hm : u ∈ Z.emb.range := he.symm ▸ (show u ∈ pairedKernel K q t from ⟨hi q,hi t⟩)
  obtain ⟨v,rfl⟩ := hm
  exact ⟨v,(W.tower_emb Z v).symm.trans hu⟩

end BUFM.Reduction.FieldView

end
end


-- Positive.RigidShift
section


/-! # A single infinite-order weight determines the common shift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

open Isobaric
variable {c d : inertia w → D.Dˣ}

omit [NumberField K] in
theorem Shift.square (h : Shift κ w c) :
    ∃ m : ℤ, ∀ t, c t ^ 2 = inverseWeight κ w t ^ m := by
  rcases h with ⟨m,hm⟩|⟨_,_,q⟩
  · exact ⟨m*2,fun t ↦ by rw [hm,zpow_mul,zpow_ofNat]⟩
  exact q

omit [NumberField K] in
theorem Shift.principal (h : Shift κ w c)
    (hw : ∀ t, residue D.D (inverseWeight κ w t).val = 1) :
    ∀ t, residue D.D (c t).val = 1 := by
  rcases h with ⟨m,hm⟩|⟨_,h,_⟩
  · intro t
    let f := Units.map (residue D.D).toMonoidHom
    have he : f (inverseWeight κ w t) = 1 := Units.ext (hw t)
    exact congrArg Units.val (show f (c t) = 1 by rw [hm,map_zpow,he,one_zpow])
  exact h

theorem infinite_exponents {G : Type u} [Group G] {x : G} (hx : ¬ IsOfFinOrder x)
    {m n : ℤ} {k : ℕ} (hk : 0 < k) (h : (x ^ m)^k = (x ^ n)^k) : m = n := by
  apply mul_right_cancel₀ (b := (k : ℤ)) (by exact_mod_cast hk.ne')
  apply injective_zpow_iff_not_isOfFinOrder.mpr hx
  simp only [zpow_mul,zpow_natCast,h]

omit [NumberField K] in
theorem Shift.rigid (hc : Shift κ w c) (hd : Shift κ w d)
    (hw : ∀ t, residue D.D (inverseWeight κ w t).val = 1)
    {z : inertia w} (hz : ¬ IsOfFinOrder (inverseWeight κ w z))
    {k : ℕ} (hk : 0 < k) (he : c z ^ k = d z ^ k) : c = d := by
  by_cases hp : p = 2
  · obtain ⟨m,hm⟩ := hc.resolve_right (fun h ↦ h.1 hp)
    obtain ⟨n,hn⟩ := hd.resolve_right (fun h ↦ h.1 hp)
    rw [hm,hn] at he
    have e := infinite_exponents hz hk he
    exact funext fun t ↦ by rw [hm,hn,e]
  obtain ⟨m,hm⟩ := hc.square
  obtain ⟨n,hn⟩ := hd.square
  have e : m = n := infinite_exponents hz hk (by
    rw [← hm,← hn,pow_right_comm,pow_right_comm (d z),he])
  have ht : (2 : ResidueField D.D) ≠ 0 := by
    intro h
    have hv := (CharP.cast_eq_zero_iff (ResidueField D.D) p 2).mp (by simpa using h)
    exact hp (le_antisymm (Nat.le_of_dvd (by decide) hv) (Fact.out : p.Prime).two_le)
  exact funext fun t ↦ square_eq ht (hc.principal hw t) (hd.principal hw t)
    (by rw [hm,hn,e])

end AtCoefficient

end BUFM.PositiveBG

end
end
