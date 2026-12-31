import CoreBatch10248
import CoreBatch10190
import KDRatio
import BUFM.RootTest
import BUFM.AbsoluteCyclotomy
import CoreBatch00381

/-! # Cyclic coefficients, local duality under quotients, and bounds on continuous crossed homomorphisms -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

section
variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (e : F ≃ₜ* G) (H : Subgroup F)

def across : H ≃ₜ* H.comap e.symm.toMonoidHom where
  toFun := fun (x : H) ↦ ⟨e x.val,show e.symm (e x.val) ∈ H from
    (e.symm_apply_apply x.val).symm ▸ x.property⟩
  invFun := fun (y : H.comap e.symm.toMonoidHom) ↦ ⟨e.symm y.val,y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

abbrev induced (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (M : Type u) [AddCommGroup M] :=
  Vector.act (LocalRank.trivial H M)

theorem order_across (M : Type u) [AddCommGroup M] [Finite (Vector.X₀ (H.comap e.symm.toMonoidHom))]
    (ho : IsOpen (H:Set F)) :
    Nat.card (HTwo (induced G (H.comap e.symm.toMonoidHom) M)) =
      Nat.card (HTwo (LocalRank.trivial H M)) := by
  have h : IsOpen (H.comap e.symm.toMonoidHom : Set G) := ho.preimage e.symm.continuous
  rw [Nat.card_congr (Vector.shapiro₂ h (LocalRank.trivial _ M)).toEquiv,
    two_order,← CompactSupport.Chart.second_count (across e H),two_order]
  rfl
end

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

/-- The degree two order on one induced module over an arbitrarily
small open subgroup. The coefficient action on that subgroup is trivial. -/
def small_covers (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Type u) [AddCommGroup M] (a : ℕ) : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) →
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H ≤ U ∧ Nat.card (HTwo (induced G H M)) = a

variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace G] (e : F ≃ₜ* G)

include e in
theorem small_of_orders {a : ℕ} {D : Action F N} (hl : IsLocallyConstant D)
    (E : M ≃+ N) (h : ∀ H : Subgroup F, IsOpen (H:Set F) →
      Nat.card (HTwo (D.comp H.subtype)) = a) : small_covers G M a := by
  intro U ho
  let J := U.comap e.toMonoidHom ⊓ D.ker
  have hj : IsOpen (J:Set F) := (ho.preimage e.continuous).inter (hl.isOpen_fiber 1)
  let H := J.comap e.symm.toMonoidHom
  have hh : IsOpen (H:Set G) := hj.preimage e.symm.continuous
  refine ⟨H,hh,?_,?_⟩
  · intro g hg
    have ha : e (e.symm g) ∈ U := hg.1
    rwa [e.apply_symm_apply] at ha
  haveI : Finite (Vector.X₀ H) := Subgroup.quotient_finite_of_isOpen H hh
  have he : LocalRank.Equivariant (LocalRank.trivial J M) (D.comp J.subtype)
      E.toAddMonoidHom := by
    intro g x
    change E x = D g.val (E x)
    rw [show D g.val = 1 from g.property.2]
    rfl
  rw [order_across e J M hj,two_order,(Mirror.orders he E.bijective).2.2,← two_order,h J hj]

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

variable (A C)

def test (r : HTwo C →+ CompactSupport.Circle) :
    invariants (dual A C) →+ HTwo A →+ CompactSupport.Circle :=
  AddMonoidHom.mk' (fun y ↦ r.comp (down (f:=y.val)
    (show LocalRank.Equivariant A C y.val from inv_equivariant y))) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    obtain ⟨z,rfl⟩ := onto _ _ z
    simp only [AddMonoidHom.comp_apply, down_apply, AddMonoidHom.add_apply]
    rw [← map_add,← map_add]
    rfl)

variable {A C}

theorem invariant_from {f : M →+ N} (hf : LocalRank.Equivariant A B f) :
    f ∈ invariants (dual A B) := by
  rw [mem_invariants]
  intro g
  apply AddMonoidHom.ext
  intro x
  change B g (f (A g⁻¹ x)) = f x
  rw [hf]
  change (B g * B g⁻¹) (f x) = _
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

theorem compose {i : M →+ N} {j : N →+ L} (hi : LocalRank.Equivariant A B i)
    (hj : LocalRank.Equivariant B C j) (hij : LocalRank.Equivariant A C (j.comp i))
    (x : HTwo A) : down hj (down hi x) = down hij x := by
  obtain ⟨x,rfl⟩ := onto _ _ x
  rw [down_apply,down_apply,down_apply]
  rfl

theorem trivial_map {i : M →+ N} (hi : LocalRank.Equivariant A B i)
    (h : ∀ m, i m = 0) (x : HTwo A) : down hi x = 0 := by
  obtain ⟨x,rfl⟩ := onto _ _ x
  rw [down_apply]
  have h₀ : LocalRank.push hi x = 0 := Subtype.ext (funext fun g ↦ funext fun j ↦ h _)
  rw [h₀,map_zero]

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

theorem descend {j : M →+ N} (hj : LocalRank.Equivariant A B j)
    (hs : Function.Surjective j) (P : Action G j.ker)
    (hi : LocalRank.Equivariant P A j.ker.subtype)
    (r : HTwo C →+ CompactSupport.Circle) (he : Function.Surjective (down hj))
    (h0 : Function.Injective (test P C r)) (h1 : Function.Surjective (test A C r)) :
    Function.Surjective (test B C r) := by
  intro χ
  obtain ⟨y,hy⟩ := h1 (χ.comp (down hj))
  let i := j.ker.subtype
  have hf : LocalRank.Equivariant A C y.val := inv_equivariant y
  have hfi : LocalRank.Equivariant P C (y.val.comp i) := by
    intro g x
    exact (congrArg y.val (hi g x)).trans (hf g _)
  let a : invariants (dual P C) := ⟨y.val.comp i,invariant_from hfi⟩
  have hz : a = 0 := by
    apply h0
    rw [map_zero]
    apply AddMonoidHom.ext
    intro z
    have hji : LocalRank.Equivariant P B (j.comp i) :=
      fun g x ↦ (congrArg j (hi g x)).trans (hj g _)
    change r (down hfi z) = 0
    rw [← compose hi hf hfi]
    change test A C r y (down hi z) = 0
    rw [hy,AddMonoidHom.comp_apply,compose hi hj hji,
      trivial_map hji (fun x ↦ x.property),map_zero]
  have hk : j.ker ≤ y.val.ker := by
    intro x hx
    exact DFunLike.congr_fun (congrArg Subtype.val hz) ⟨x,hx⟩
  let l := j.liftOfSurjective hs ⟨y.val,hk⟩
  have hl (x) : l (j x) = y.val x := by simp [l]
  have heq : LocalRank.Equivariant B C l := by
    intro g x
    obtain ⟨z,rfl⟩ := hs x
    rw [← hj,hl,hl,hf]
  refine ⟨⟨l,invariant_from heq⟩,AddMonoidHom.ext fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := he x
  have t : LocalRank.Equivariant A C (l.comp j) :=
    fun g x ↦ (congrArg l (hj g x)).trans (heq g _)
  change r (down heq (down hj z)) = _
  rw [compose hj heq t]
  let w : invariants (dual A C) := ⟨l.comp j,invariant_from t⟩
  change test A C r w z = _
  rw [show w = y from Subtype.ext (AddMonoidHom.ext hl),hy]
  rfl

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

theorem surj_of_small [Finite (HTwo A)] (r : HTwo C →+ CompactSupport.Circle)
    (he : Function.Injective (test A C r))
    (h : Nat.card (HTwo A) ≤ Nat.card (invariants (dual A C))) :
    Function.Surjective (test A C r) := by
  haveI : Finite (HTwo A →+ CompactSupport.Circle) :=
    Nat.finite_of_card_ne_zero ((dual_order _).trans_ne Nat.card_pos.ne')
  exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨he,le_antisymm
    (Nat.card_le_card_of_injective _ he) ((dual_order _).le.trans h)⟩).2

theorem order [Finite M] [Finite L] [Finite (HTwo A)] (r : HTwo C →+ CompactSupport.Circle)
    (he : Function.Injective (test A C r))
    (hs : Function.Surjective (test A C r)) : h₂ A = h₀ (dual A C) := by
  rw [← two_order,← dual_order]
  exact (Nat.card_congr (Equiv.ofBijective (test A C r) ⟨he,hs⟩)).symm

theorem order_of_cyclic [Finite N] [Finite L] [Finite (HTwo B)] [Finite (HTwo A)]
    {j : M →+ N} (hj : LocalRank.Equivariant A B j)
    (hs : Function.Surjective j) (P : Action G j.ker)
    (hi : LocalRank.Equivariant P A j.ker.subtype)
    (r : HTwo C →+ CompactSupport.Circle) (he : Function.Surjective (down hj))
    (h0 : Function.Injective (test P C r)) (h1 : Function.Injective (test A C r))
    (h2 : Function.Injective (test B C r))
    (h : Nat.card (HTwo A) ≤ Nat.card (invariants (dual A C))) : h₂ B = h₀ (dual B C) :=
  order r h2 (descend hj hs P hi r he h0 (surj_of_small r h1 h))

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open BUFM.Induction PadicInt Primes.NormSymbol
variable {K : Type u} [Field K] [NumberField K] (χ ψ : G →* ℤ_[p])

theorem generator {n : ℕ} (E : ZMod (p^n) ≃+ M) (x : M) :
    ∃ a : ℕ, a • E 1 = x := by
  obtain ⟨t,rfl⟩ := E.surjective x
  exact ⟨t.val,by rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]⟩

def coordinate (K : Type u) [Field K] [NumberField K] (p b : ℕ) [Fact p.Prime] :
    ZMod (p^b) ≃+ Mu K p b :=
  identify (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)).choose_spec

theorem annihilator {g : G} (h : χ g ≠ ψ g)
    (f : invariants (dual (Tate K χ b) (Tate K ψ b))) (x : Mu K p b) :
    p ^ (χ g - ψ g).valuation • f.val x = 0 := by
  have hs : red χ b g • f.val x = red ψ b g • f.val x := by
    rw [← ZMod.map_smul]
    exact inv_equivariant f g x
  have hu : toZModPow b (χ g - ψ g) • f.val x = 0 := by
    rw [map_sub,sub_smul]
    exact sub_eq_zero.mpr hs
  have hd := sub_ne_zero.mpr h
  have hi : (↑(unitCoeff hd)⁻¹ : ℤ_[p]) * (χ g - ψ g) = p ^ (χ g - ψ g).valuation := by
    calc
      _ = (↑(unitCoeff hd)⁻¹ : ℤ_[p]) * (↑(unitCoeff hd) * p ^ (χ g - ψ g).valuation) :=
        congrArg _ (unitCoeff_spec hd)
      _ = _ := by rw [← mul_assoc,Units.inv_mul,one_mul]
  have hb : toZModPow b ((↑(unitCoeff hd)⁻¹ : ℤ_[p]) * (χ g - ψ g)) • f.val x = 0 := by
    rw [map_mul,mul_smul,hu,smul_zero]
  rw [hi,map_pow,map_natCast,← Nat.cast_pow,Nat.cast_smul_eq_nsmul] at hb
  exact hb

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open BUFM.Induction PadicInt Primes.NormSymbol
variable {K : Type u} [Field K] [NumberField K] (χ ψ : G →* ℤ_[p])

theorem mu_size (K : Type u) [Field K] [NumberField K] (p b : ℕ) [Fact p.Prime] :
    Nat.card ↥(Mu K p b) = p^b :=
  (Nat.card_congr (coordinate K p b).symm.toEquiv).trans (Nat.card_zmod _)

theorem dual_small {g : G} (h : χ g ≠ ψ g) :
    h₀ (dual (Tate K χ b) (Tate K ψ b)) ≤ p ^ (χ g - ψ g).valuation := by
  let d := (χ g - ψ g).valuation
  let E := coordinate K p b
  let F : invariants (dual (Tate K χ b) (Tate K ψ b)) → Mu K p d :=
    fun y ↦ ⟨(y.val (E 1)).val,congrArg Subtype.val (annihilator χ ψ h y (E 1))⟩
  haveI : Finite (Mu K p d) := Nat.finite_of_card_ne_zero
    ((mu_size K p d).trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine (Nat.card_le_card_of_injective F ?_).trans (mu_size K p d).le
  intro y z hy
  have he : y.val (E 1) = z.val (E 1) := Subtype.ext (congrArg (fun x : Mu K p d ↦ x.val) hy)
  refine Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)
  obtain ⟨n,rfl⟩ := generator E x
  rw [map_nsmul,map_nsmul,he]

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open BUFM.Induction PadicInt Primes.NormSymbol
variable {K : Type u} [Field K] [NumberField K] (χ ψ : G →* ℤ_[p])

theorem finite_estimate (K : Type u) [Field K] [NumberField K] {g : G} (h : χ g ≠ ψ g)
    (d : ℕ) (hl : IsLocallyConstant (Tate K χ b))
    (he : h₁ (Tate K χ b) = h₀ (Tate K χ b) * h₂ (Tate K χ b) * Nat.card (Mu K p b)^d)
    (hd : h₂ (Tate K χ b) = h₀ (dual (Tate K χ b) (Tate K ψ b))) :
    Nat.card (cocycles (Tate K χ b)) ≤ p^((χ g - ψ g).valuation + b*(d+1)) := by
  haveI ht : Finite (Mu K p b) := Nat.finite_of_card_ne_zero
    ((mu_size K p b).trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let A := Tate K χ b
  haveI hm : Finite (invariants A) := inferInstance
  have h₀' : 0 < h₀ A := Nat.card_pos
  have hc := count hl
  rw [he,hd] at hc
  change Nat.card (cocycles A) * h₀ A =
    h₀ A * h₀ (dual A (Tate K ψ b)) * Nat.card (Mu K p b)^d * Nat.card (Mu K p b) at hc
  rw [mu_size, mul_assoc, mul_assoc, ← pow_succ] at hc
  apply le_of_mul_le_mul_right _ h₀'
  rw [hc, mul_comm _ (h₀ A),pow_add p,pow_mul p]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (dual_small χ ψ h))

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open PadicInt
variable [CompactSpace G] {m : ℕ}
  {χ : G →* ℤ_[p]}
  (F : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] C(G,ℚ_[p]))

theorem hom_bound (hF : Function.Injective F) :
    ∃ a c : ℕ, (∀ x, ‖F x‖ ≤ (p:ℝ)^a * ‖x‖) ∧
    (∀ x, ‖x‖ ≤ (p:ℝ)^c * ‖F x‖) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let U := F.toContinuousLinearMap
  let e := LinearEquiv.ofInjective F hF
  let V := e.symm.toLinearMap.toContinuousLinearMap
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt ‖U‖ hp
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt ‖V‖ hp
  refine ⟨a,c,fun x ↦ (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)),?_⟩
  intro x
  have hs := (V.le_opNorm (e x)).trans (mul_le_mul_of_nonneg_right hc.le (norm_nonneg _))
  rw [show V (e x) = x from e.symm_apply_apply x] at hs
  exact hs

def reps {b : ℕ} (x : Fin m → ZMod (p^b)) : Fin m → ℚ_[p] :=
  fun i ↦ ((x i).val : ℚ_[p])

theorem reps_norm {b : ℕ} (x : Fin m → ZMod (p^b)) : ‖reps x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  exact_mod_cast (show ‖(((x i).val : ℤ_[p]) : ℚ_[p])‖ ≤ 1 from ((x i).val : ℤ_[p]).property)

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open PadicInt
variable [CompactSpace G] {m : ℕ}
  {χ : G →* ℤ_[p]}
  (F : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] C(G,ℚ_[p]))

theorem congruent {b : ℕ} (x y : ℤ_[p]) :
    toZModPow b x = toZModPow b y ↔ ‖x - y‖ ≤ (p:ℝ)^(-(b:ℤ)) := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,norm_le_pow_iff_mem_span_pow]

theorem residue_equal {b : ℕ} {x y : Fin m → ZMod (p^b)}
    (h : ‖reps x - reps y‖ ≤ (p:ℝ)^(-(b:ℤ))) : x = y := by
  funext i
  have hh := (norm_le_pi_norm (reps x - reps y) i).trans h
  have hv : ‖((x i).val : ℤ_[p]) - ((y i).val : ℤ_[p])‖ ≤ (p:ℝ)^(-(b:ℤ)) := by
    change ‖((((x i).val : ℤ_[p]) - ((y i).val : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤ _
    simpa only [PadicInt.coe_sub,PadicInt.coe_natCast,reps,Pi.sub_apply] using hh
  simpa only [map_natCast,ZMod.natCast_zmod_val] using (congruent (b:=b) _ _).mpr hv

variable {a : ℕ} (hu : ∀ x, ‖F x‖ ≤ (p:ℝ)^a * ‖x‖)

def integral (hu : ∀ x, ‖F x‖ ≤ (p:ℝ)^a * ‖x‖)
    {b : ℕ} (x : Fin m → ZMod (p^b)) (g : G) : ℤ_[p] :=
  ⟨(p:ℚ_[p])^a * F (reps x) g, by
    have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have ht := ((F (reps x)).norm_coe_le_norm g).trans (hu (reps x))
    rw [norm_mul,norm_pow,padicNormE.norm_p,inv_pow]
    exact (inv_mul_le_iff₀ (by positivity : 0 < (p:ℝ)^a)).mpr
      (ht.trans (mul_le_mul_of_nonneg_left (reps_norm x) (by positivity)))⟩

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open PadicInt
variable [CompactSpace G] {m : ℕ}
  {χ : G →* ℤ_[p]}
  (F : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] C(G,ℚ_[p]))

variable {a c : ℕ} (hu : ∀ x, ‖F x‖ ≤ (p:ℝ)^a * ‖x‖)
  (hl : ∀ x, ‖x‖ ≤ (p:ℝ)^c * ‖F x‖)

include hl in
theorem detects {b : ℕ} (x y : Fin m → ZMod (p^b))
    (h : ∀ g : G, toZModPow (a+c+b) (integral F hu x g) =
      toZModPow (a+c+b) (integral F hu y g)) : x = y := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hf : ‖F (reps x - reps y)‖ ≤ (p:ℝ)^(-(↑(c+b):ℤ)) := by
    rw [map_sub]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro g
    have hx := (congruent _ _).mp (h g)
    change ‖(p:ℚ_[p])^a * F (reps x) g - (p:ℚ_[p])^a * F (reps y) g‖ ≤ _ at hx
    rw [← mul_sub, norm_mul,norm_pow,padicNormE.norm_p,inv_pow,
      inv_mul_le_iff₀ (by positivity),zpow_neg,zpow_natCast,add_assoc a c b,pow_add,
      _root_.mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity : (p:ℝ)^a ≠ 0),one_mul] at hx
    rw [zpow_neg,zpow_natCast]
    exact hx
  apply residue_equal
  refine (hl _).trans ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (p:ℝ)^c)).trans ?_)
  rw [zpow_neg,zpow_natCast,pow_add,_root_.mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),
    one_mul,zpow_neg,zpow_natCast]

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open PadicInt
variable [CompactSpace G] {m : ℕ}
  {χ : G →* ℤ_[p]}
  (F : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] C(G,ℚ_[p]))

variable {a c : ℕ} (hu : ∀ x, ‖F x‖ ≤ (p:ℝ)^a * ‖x‖)
  (hl : ∀ x, ‖x‖ ≤ (p:ℝ)^c * ‖F x‖)

variable (K : Type u) [Field K] [NumberField K]

theorem digits (n : ℕ) : IsLocallyConstant (toZModPow n : ℤ_[p] → ZMod (p^n)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < (p:ℝ)^(-(n:ℤ)) by positivity)] with y hy
  rw [congruent]
  rw [Metric.mem_ball,dist_eq_norm] at hy
  exact hy.le

def crossed (χ : G →* ℤ_[p]) (z : C(G, ℚ_[p])) :=
  ∀ g h, z (g*h) = z g + (χ g : ℚ_[p]) * z h

theorem integral_cross (hF : ∀ x, crossed χ (F x))
    {b : ℕ} (x : Fin m → ZMod (p^b)) (g h : G) :
    integral F hu x (g*h) = integral F hu x g + χ g * integral F hu x h := by
  apply Subtype.ext
  change (p:ℚ_[p])^a * F (reps x) (g*h) =
    (p:ℚ_[p])^a * F (reps x) g + (χ g : ℚ_[p]) * ((p:ℚ_[p])^a * F (reps x) h)
  rw [hF _ g h,mul_add,mul_left_comm ((p:ℚ_[p])^a)]

def reduce (hF : ∀ x, crossed χ (F x)) {b : ℕ} (x : Fin m → ZMod (p^b))
    (d : ℕ) : cocycles (Tate K χ d) := by
  let E := coordinate K p d
  have hi : Continuous (integral F hu x) :=
    (continuous_const.mul (F (reps x)).continuous).subtype_mk _
  refine ⟨fun g ↦ E (toZModPow d (integral F hu x g)),Z₁.of_rule
    (((digits d).comp_continuous hi).comp E) ?_⟩
  intro g h
  rw [integral_cross F hu hF,map_add,map_mul,map_add]
  exact congrArg (_ + ·) (ZMod.map_smul E (toZModPow d (χ g)) (toZModPow d (integral F hu x h)))

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open PadicInt
variable [CompactSpace G] {m : ℕ}
  {χ : G →* ℤ_[p]}
  (F : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] C(G,ℚ_[p]))

variable {a c : ℕ} (hu : ∀ x, ‖F x‖ ≤ (p:ℝ)^a * ‖x‖)
  (hl : ∀ x, ‖x‖ ≤ (p:ℝ)^c * ‖F x‖)

variable (K : Type u) [Field K] [NumberField K]

theorem count_lower (hF : ∀ x, crossed χ (F x))
    [Finite (cocycles (Tate K χ (a+c+b)))] :
    Function.Injective (reduce F hu K hF (b:=b) · (a+c+b)) → p^(b*m) ≤
      Nat.card (cocycles (Tate K χ (a+c+b))) := by
  intro hinj
  have h := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_fun,show Nat.card (Fin m) = m by simp,Nat.card_zmod,← pow_mul] at h

def estimate (K : Type u) [Field K] (χ : G →* ℤ_[p]) (d : ℕ) : Prop :=
  ∃ r : ℕ, ∀ t : ℕ, 0 < t →
    Finite (cocycles (Tate K χ t)) ∧ Nat.card (cocycles (Tate K χ t)) ≤ p^(r+t*d)

theorem bound (hf : Function.Injective F) (hF : ∀ x, crossed χ (F x))
    {d : ℕ} (he : estimate K χ d) : m ≤ d := by
  obtain ⟨a,c,hu,hl⟩ := hom_bound F hf
  obtain ⟨r,hr⟩ := he
  let b := r+(a+c)*d+1
  obtain ⟨hf',ht⟩ := hr (a+c+b) (by omega)
  have hi : Function.Injective (reduce F hu K hF (b:=b) · (a+c+b)) := by
    intro x y hxy
    apply detects F hu hl x y
    intro g
    exact (coordinate K p (a+c+b)).injective
      (congrFun (congrArg Subtype.val hxy) g)
  have h := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    ((count_lower F hu K hF hi).trans ht)
  rw [Nat.add_mul (a+c) b d] at h
  by_contra! hlt
  have h₁ := Nat.mul_le_mul_left b hlt
  rw [Nat.mul_succ] at h₁
  omega

end BUFM.PositiveBG.Signed.LocalBound
end




#print axioms BUFM.PositiveBG.Signed.LocalBound.small_of_orders

#print axioms BUFM.PositiveBG.Signed.LocalBound.order_of_cyclic

#print axioms BUFM.PositiveBG.Signed.LocalBound.dual_small

#print axioms BUFM.PositiveBG.Signed.LocalBound.finite_estimate

#print axioms BUFM.PositiveBG.Signed.LocalBound.bound

