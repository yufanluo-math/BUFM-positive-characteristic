import MarkedSpecialization
import CompleteAlgebraic
import AxIsometry

/-! # Uniform comparison at local decomposition groups -/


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

variable (D : Cp.{0} ℓ)

theorem complete_char : CharZero D.C :=
  ⟨fun m n h ↦ Nat.cast_injective (R := A ℓ) ((emb D).injective ((map_natCast (emb D) m).trans
      (h.trans (map_natCast (emb D) n).symm)))⟩

theorem magnitude (n : ℕ) : ‖(n:D.C)‖ = ‖(n:ℤ_[ℓ])‖ := by
  simpa only [map_natCast] using D.norm (n:ℤ_[ℓ])

theorem ultra_cp : IsUltrametricDist D.C :=
  isUltrametricDist_iff_forall_norm_natCast_le_one.mpr fun n ↦ by
    rw [magnitude D]
    exact PadicInt.norm_le_one _

theorem cp_algebraically_closed : IsAlgClosed D.C := by
  letI := ultra_cp D
  exact Motion.Dense.algebraically_closed (emb D) (dense D)

def localEmbed := (emb D).comp e

theorem over_local (g : localGroup e) (x : AlgebraicClosure k) :
    localEmbed e D (actOn (atEmbedding e g) x) = action D g.val (localEmbed e D x) := by
  simp only [localEmbed,RingHom.comp_apply,on_base,embedding_apply]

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

open BUFM.Sen BUFM.Sen.Rational
universe w₁
variable (D : Cp.{0} ℓ)
  {ι : Type w₁} [Fintype ι] [DecidableEq ι]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
  (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ)

def side (x : localGroup e) := ρ (Paths.via a p (atEmbedding e x))

def diagonal : Prop := ∀ x : localGroup e, ∀ i j, i ≠ j → side e a p ρ x i j = 0

def pure (I : Subgroup (G ℓ)) (hI : I ≤ localGroup e) : Prop :=
  ∀ g : I, ∀ i j, (↑(χ g.val).val : ℚ_[ℓ]) ^ n i *
      side e a p ρ (Subgroup.inclusion hI g) i j = (1 : Matrix ι ι ℚ_[ℓ]) i j

variable (f : AlgebraicClosure H →+* A ℓ) (q : Path U ht)

/-- Along and below the diagonal, the special fibre is unchanged. -/
def matched (h : LiesOver e f) : Prop :=
  ∃ d : Γ, ∀ g : localGroup f, ∀ i j, n j ≤ n i →
    ρ (d * Paths.via a q (atEmbedding f g) * d⁻¹) i j =
      side e a p ρ (Subgroup.inclusion h.le g) i j

def depth (t : H) (N : ℕ) : Prop :=
  ‖localEmbed f D (algebraMap H (AlgebraicClosure H) t)‖ < ‖(ℓ:D.C)^N‖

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

open BUFM.Sen BUFM.Sen.Rational
universe w₁
variable (D : Cp.{0} ℓ)
  {ι : Type w₁} [Fintype ι] [DecidableEq ι]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
  (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ)

open Raise

theorem matched_near {I : Subgroup (G ℓ)} [CompactSpace I] (hI : I ≤ localGroup e)
    (L : Sen.Action I D.C) (j : Scalars L ℓ)
    (hact : ∀ (s : I) x, L.act s x = SinglePlace.Hodge.TateFixed.action D s.val x)
    {d₀ : ℝ} (hd : 0 ≤ d₀) (hA : L.Approx d₀)
    (hρ : ∀ i j, Continuous (fun g ↦ ρ g i j))
    (hh : diagonal e a p ρ) (he : pure e a p ρ n I hI) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} (f : AlgebraicClosure H →+* A ℓ) (h : LiesOver e f),
        depth D f t N → ∀ q : Path U ht, matched e a p ρ n f q h := by
  letI := ultra_cp D
  letI := cp_algebraically_closed D
  letI := complete_char D
  let σ := (atEmbedding e).comp (Subgroup.inclusion hI)
  have hm : Continuous σ := (embedding_continuous e).comp
    (show Continuous (Subgroup.inclusion hI) from continuous_subtype_val.subtype_mk _)
  have hσ (s : I) (x : AlgebraicClosure k) :
      localEmbed e D (actOn (σ s) x) = L.act s (localEmbed e D x) := by
    rw [hact]
    exact over_local e D (Subgroup.inclusion hI s) x
  have h₁ (s : I) (i j : ι) :
      (↑(twist ℓ σ s) : ℚ_[ℓ]) ^ n i * ρ (Paths.via a p (σ s)) i j =
        (1 : Matrix ι ι ℚ_[ℓ]) i j := by
    have hε : twist ℓ σ s = (χ s.val).val :=
      congrArg Units.val (character_embedding e (Subgroup.inclusion hI s)).symm
    rw [hε]
    exact he s i j
  obtain ⟨M,bM⟩ := Finite.bddAbove_range n
  obtain ⟨N,hN⟩ := over_small_field a p (localEmbed e D) j hd hA M σ (cont_twist ℓ hm)
    hσ ρ n (fun i ↦ bM ⟨i,rfl⟩) hρ h₁
  refine ⟨N,?_⟩
  intro H _ _ _ t ht f h hf q
  obtain ⟨d,hg⟩ := hN (localEmbed f D) (fun x ↦ congrArg (emb D) (h x)) hf q
  refine ⟨d,fun g ↦ ?_⟩
  let r := Subgroup.inclusion h.le g
  exact hg (SinglePlace.Hodge.TateFixed.action D g.val).toRingHom
    (FixedField.norm_action D g.val) (atEmbedding f g) (atEmbedding e r)
    (over_local f D g) (over_local e D r) (hh r)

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

open BUFM.Sen BUFM.Sen.Rational
universe w₁
variable (D : Cp.{0} ℓ)
  {ι : Type w₁} [Fintype ι] [DecidableEq ι]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
  (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ)

theorem depth.mono {D : Cp.{0} ℓ} {f : AlgebraicClosure H →+* A ℓ} {N M : ℕ}
    (ht : depth D f t N) (h : M ≤ N) : depth D f t M := by
  apply lt_of_lt_of_le ht
  rw [norm_pow,norm_pow]
  apply pow_le_pow_of_le_one (norm_nonneg _) _ h
  rw [magnitude D]
  exact PadicInt.norm_le_one _

def around (N : ℕ) : Prop :=
  ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
    {t : H} {ht : t^m ≠ 1} (f : AlgebraicClosure H →+* A ℓ) (h : LiesOver e f),
      depth D f t N → ∀ q : Path U ht, matched e a p ρ n f q h

def baseOf (k : Type u) [Field k] [Algebra k H] (f : AlgebraicClosure H →+* A ℓ) :=
  f.comp (algebraMap k (AlgebraicClosure H))

/-- The integral system may be put into a different basis for each embedding. -/
theorem uniform
    (r : (k →+* A ℓ) → Γ →* Matrix ι ι ℚ_[ℓ]) (w : (k →+* A ℓ) → ι → ℕ)
    (hs : ∀ j : k →+* A ℓ, ∃ N, around (viewpoint j) D a p (r j) (w j) N) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} (f : AlgebraicClosure H →+* A ℓ),
        depth D f t N → ∀ q : Path U ht, matched (centre f k) a p
          (r (baseOf k f)) (w (baseOf k f)) f q (centre_spec f) := by
  letI := finite_base ℓ k
  choose N hN using hs
  obtain ⟨M,bM⟩ := Finite.bddAbove_range N
  refine ⟨M,?_⟩
  intro H _ _ _ t ht f hf q
  exact hN (baseOf k f) f (centre_spec f) (hf.mono (bM ⟨baseOf k f,rfl⟩)) q

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.cp_algebraically_closed

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.matched_near

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.uniform

