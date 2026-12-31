import MovingField
import LineDiscSpecialization
import BUFM.CyclotomicKernel
import CoreBatch10448

/-! # Cyclotomic specialization and the restriction to decomposition groups -/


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

open Reduction
variable {k : Type w} [Field k] [NumberField k]
def twist (p : ℕ) [Fact p.Prime] (σ : S →* GK k) : S →* ℤ_[p] :=
  (Units.coeHom ℤ_[p]).comp ((epsilon k p).comp σ)

theorem cont_twist (p : ℕ) [Fact p.Prime] {σ : S →* GK k} (h : Continuous σ) :
    Continuous (twist p σ) :=
  Units.continuous_val.comp ((epsilon_continuous k).comp h)

theorem abstract_cyclo (p : ℕ) [Fact p.Prime] {L : BUFM.Sen.Action S K} (σ : S →* GK k)
    (e : AlgebraicClosure k →+* K)
    (h : ∀ s x, e (actOn (σ s) x) = L.act s (e x)) : Local.Cyclo L (twist p σ) := by
  intro d
  haveI : NeZero (p^d) := ⟨pow_ne_zero d (Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) (p^d)
  refine ⟨e z,hz.map_of_injective e.injective,fun s ↦ ?_⟩
  have g : actOn (σ s) z = z ^ Kummer.exponent d (twist p σ s) :=
    CyclotomicCharacter.spec p (actOn (σ s)).toRingEquiv z (n:=d) hz.pow_eq_one
  rw [← h,g,map_pow]

end BUFM.Motion.Raise
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

variable (P : Spot b (0:k)) (p : Path U (initial k m)) {c : K}

open BUFM.Sen BUFM.Sen.Rational
universe w₁ w₂
variable {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : BUFM.Sen.Action S K}
    {χ : S →* ℚ_[ℓ]} {ε : S → ℤ_[ℓ]} {V : OpenSubgroup S} {d₀ : ℝ}
    {ι : Type w₁} [Fintype ι] [DecidableEq ι]

open BUFM.Motion.Raise

theorem specialized_of_action [CompactSpace Γ] (j : Scalars L ℓ)
    (hd : 0 ≤ d₀) (hA : L.Approx d₀) (M : ℕ) (σ : S →* GK k)
    (hm : Continuous (twist ℓ σ))
    (hσ : ∀ s x, P.embed (actOn (σ s) x) = L.act s (P.embed x))
    (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ) (hn : ∀ i, n i ≤ M)
    (hρ : ∀ i j, Continuous (fun g ↦ ρ g i j))
    (he : ∀ s i j, (↑(twist ℓ σ s) : ℚ_[ℓ]) ^ n i * ρ (Paths.via a p (σ s)) i j =
      (1 : Matrix ι ι ℚ_[ℓ]) i j) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} (Q : Spot b t), ‖Q.location‖ < ‖(ℓ:K)^N‖ →
        ∀ q : Path U ht, ∃ d : Γ,
        ∀ (s : K →+* K) (_hiso : ∀ x, ‖s x‖ = ‖x‖) (g : GK H) (r : GK k),
          (∀ x, Q.embed (actOn g x) = s (Q.embed x)) →
          (∀ x, P.embed (actOn r x) = s (P.embed x)) →
          (∀ i j, i ≠ j → ρ (Paths.via a p r) i j = 0) →
          ∀ i j, n j ≤ n i → ρ (d * Paths.via a q g * d⁻¹) i j = ρ (Paths.via a p r) i j := by
  have cyc := abstract_cyclo (L:=L) ℓ σ P.embed hσ
  obtain ⟨R,V,hz⟩ := choose_roots j hm cyc
  have hi := infinite_character R cyc (rational_cont hm) (fun _ ↦ rfl)
  exact specialized a P p j cyc R hz hd hA (rational_cont hm) hi (fun _ ↦ rfl) M σ hσ ρ n hn
    (fun i j ↦ (hρ i j).sub continuous_const) he

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

variable (P : Spot b (0:k)) (p : Path U (initial k m)) {c : K}

open BUFM.Sen BUFM.Sen.Rational
universe w₁ w₂
variable {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
    [CharZero F] {L : BUFM.Sen.Action S F}
    {χ : S →* ℚ_[ℓ]} {ε : S → ℤ_[ℓ]} {V : OpenSubgroup S} {d₀ : ℝ}
    {ι : Type w₁} [Fintype ι] [DecidableEq ι]

open BUFM.Motion.Raise

theorem over_small_field [CompactSpace Γ]
    (e : AlgebraicClosure k →+* F) (j : Scalars L ℓ)
    (hd : 0 ≤ d₀) (hA : L.Approx d₀) (M : ℕ) (σ : S →* GK k)
    (hm : Continuous (twist ℓ σ))
    (hσ : ∀ s x, e (actOn (σ s) x) = L.act s (e x))
    (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ) (hn : ∀ i, n i ≤ M)
    (hρ : ∀ i j, Continuous (fun g ↦ ρ g i j))
    (he : ∀ s i j, (↑(twist ℓ σ s) : ℚ_[ℓ]) ^ n i * ρ (Paths.via a p (σ s)) i j =
      (1 : Matrix ι ι ℚ_[ℓ]) i j) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} (f : AlgebraicClosure H →+* F),
        (∀ x, f (algebraMap k (AlgebraicClosure H) x) = e (algebraMap k (AlgebraicClosure k) x)) →
        ‖f (algebraMap H (AlgebraicClosure H) t)‖ < ‖(ℓ:F)^N‖ →
        ∀ q : Path U ht, ∃ d : Γ,
        ∀ (s : F →+* F) (_hiso : ∀ x, ‖s x‖ = ‖x‖) (g : GK H) (r : GK k),
          (∀ x, f (actOn g x) = s (f x)) →
          (∀ x, e (actOn r x) = s (e x)) →
          (∀ i j, i ≠ j → ρ (Paths.via a p r) i j = 0) →
          ∀ i j, n j ≤ n i → ρ (d * Paths.via a q g * d⁻¹) i j = ρ (Paths.via a p r) i j := by

  let v := up.{u} (K:=F)
  let e' := v.toRingHom.comp e
  let base := e'.comp (algebraMap k (AlgebraicClosure k))
  let P : Spot base (0:k) := ⟨e',fun _ ↦ rfl,by rw [map_zero,map_zero,norm_zero];exact zero_lt_one⟩
  obtain ⟨N,hN⟩ := specialized_of_action a P p (Raise.scalar L j) hd (accuracy L hA) M σ hm
    (fun s x ↦ congrArg v (hσ s x)) ρ n hn hρ he
  refine ⟨N,?_⟩
  intro H _ _ _ t ht f hs hf q
  have hp : ‖(ℓ:F)^N‖ ≤ 1 := by
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    rw [← map_natCast j.val,j.norm,padicNormE.norm_p]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.out.one_lt)).le
  let Q : Spot base t := ⟨v.toRingHom.comp f, fun x ↦ congrArg v (hs x), hf.trans_le hp⟩
  have hQ : ‖Q.location‖ < ‖(ℓ:FieldCopy.{u} F)^N‖ := by
    rw [← map_natCast v,← map_pow]
    exact hf
  obtain ⟨d,hd⟩ := hN Q hQ q
  refine ⟨d,?_⟩
  intro s hi g r hg hr
  exact hd (v.toRingHom.comp (s.comp v.symm.toRingHom)) (fun x ↦ hi (v.symm x)) g r
    (fun x ↦ congrArg v (hg x)) (fun x ↦ congrArg v (hr x))

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

theorem embedding_continuous : Continuous (atEmbedding e) := by
  haveI := top_group (K := k)
  apply continuous_of_continuousAt_one (atEmbedding e)
  rw [ContinuousAt,map_one,Filter.tendsto_def]
  intro U hU
  obtain ⟨E,hE,hfix⟩ := (krullTopology_mem_nhds_one_iff k (AlgebraicClosure k) U).mp hU
  obtain ⟨s,hs⟩ := hE.1
  let S := (fun x : E ↦ e x) '' (s : Set E)
  haveI : Finite S := (s.finite_toSet.image _).to_subtype
  let T := IntermediateField.adjoin ℚ_[ℓ] S
  have hT : FiniteDimensional ℚ_[ℓ] T := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have ho : IsOpen ((localGroup e).subtype ⁻¹' (T.fixingSubgroup : Set (G ℓ))) :=
    T.fixingSubgroup_isOpen.preimage continuous_subtype_val
  refine Filter.mem_of_superset (ho.mem_nhds (x:=1) (T.fixingSubgroup.one_mem)) ?_
  intro g hg
  apply hfix
  apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
  have hx : (actOn (atEmbedding e g)).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply LinearMap.ext_on hs
    intro a ha
    apply e.injective
    change e (actOn (atEmbedding e g) a) = e a
    rw [← embedding_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff T g.val).mp hg _
      (IntermediateField.subset_adjoin ℚ_[ℓ] S ⟨a,ha,rfl⟩)
  intro x hx'
  exact LinearMap.congr_fun hx ⟨x,hx'⟩

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

variable (f : AlgebraicClosure H →+* A ℓ)

/-- Only the restrictions to the number field must agree. -/
def LiesOver : Prop := ∀ x, f (algebraMap k (AlgebraicClosure H) x) =
    e (algebraMap k (AlgebraicClosure k) x)

theorem LiesOver.le {e : AlgebraicClosure k →+* A ℓ} {f : AlgebraicClosure H →+* A ℓ}
    (h : LiesOver e f) : localGroup f ≤ localGroup e := by
  intro g hg x
  rw [← h x,IsScalarTower.algebraMap_apply k H (AlgebraicClosure H)]
  exact hg _

theorem finite_base (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [NumberField k] :
    Finite (k →+* A ℓ) :=
  Finite.of_injective (fun z ↦ z.toRatAlgHom) (fun _ _ h ↦ RingHom.ext fun x ↦ DFunLike.congr_fun h x)

def viewpoint (j : k →+* A ℓ) : AlgebraicClosure k →+* A ℓ := by
  letI := j.toAlgebra
  exact (IsAlgClosed.lift (R:=k) (S:=AlgebraicClosure k) (M:=A ℓ)).toRingHom

theorem viewpoint_spec (j : k →+* A ℓ) (x : k) :
    viewpoint j (algebraMap k (AlgebraicClosure k) x) = j x := by
  letI := j.toAlgebra
  exact (IsAlgClosed.lift (R:=k) (S:=AlgebraicClosure k) (M:=A ℓ)).commutes x

def centre (k : Type u) [Field k] [NumberField k] [Algebra k H] :=
    viewpoint (f.comp (algebraMap k (AlgebraicClosure H)))

theorem centre_spec : LiesOver (centre f k) f := fun x ↦ (viewpoint_spec (f.comp (algebraMap k (AlgebraicClosure H))) x).symm

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.over_small_field

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.embedding_continuous

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.centre_spec

