import OriginSpecialization
import WittStalk

/-! # Simultaneous crystalline, regular and ordinary specialization over arbitrary finite extensions -/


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

open Matrix Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial Crystalline.Rational OverUnramified
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open AbovePrime
namespace AtCrystal
variable {ℓ : ℕ} [Fact ℓ.Prime]
  {I : Type u} [Fintype I] [DecidableEq I]
  {W : Type u} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {a : Γ ≃ₜ* Aut (fibre U)} {p : Path U (initial k m)}
  {ρ : Γ →* Matrix I I ℚ_[ℓ]} {n : I → ℕ}
  {e : AlgebraicClosure k →+* A ℓ} {q : Path U ht}
  {v : PointAt H ℓ} (d : Position v)
  {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (r : GK H →* GL J V.D)

def switched (v : PointAt H ℓ) (a : Γ ≃ₜ* Aut (fibre U)) (q : Path U ht)
    (ρ : Γ →* Matrix I I ℚ_[ℓ]) (b : Γ) (g : decomp v.w) :=
  ρ (b * Paths.via a q g.val * b⁻¹)

theorem law (b : Γ) (g h : decomp v.w) :
    switched v a q ρ b (g*h) = switched v a q ρ b g * switched v a q ρ b h := by
  unfold switched
  rw [← map_mul,Subgroup.coe_mul,map_mul (Paths.via a q)]
  congr 1
  group

theorem entries (hρ : ∀ i j, Continuous fun g ↦ ρ g i j) (b : Γ) (i j : I) :
    Continuous (fun g : decomp v.w ↦ switched v a q ρ b g i j) := by
  have h : Continuous (fun g : decomp v.w ↦ Paths.via a q g.val) :=
    (a.symm.continuous.comp q.continuous).comp continuous_subtype_val
  simp only [switched,map_mul,Matrix.mul_apply]
  apply continuous_finset_sum
  intro l _
  exact (continuous_finset_sum _ fun u _ ↦ continuous_const.mul ((hρ u l).comp h)).mul
    continuous_const

theorem switch_embedding (b : Γ) (hr : Label.subsystem (scalarExtension (Coefficient.base V) r)
    a q ρ (closureScalar κ)) : etale_embedding κ r (switched v a q ρ b) := by
  obtain ⟨B,hB,hg⟩ := hr
  let L := (closureScalar κ).mapMatrix (ρ b)
  refine ⟨L * B,?_,fun g ↦ ?_⟩
  · have hu : IsUnit L := ((Group.isUnit b).map ρ).map (closureScalar κ).mapMatrix
    intro x y hxy
    rw [← mulVec_mulVec,← mulVec_mulVec] at hxy
    exact hB (Matrix.mulVec_injective_of_isUnit hu hxy)
  have he : (closureScalar κ).mapMatrix (switched v a q ρ b g) * L =
      L * (closureScalar κ).mapMatrix (ρ (Paths.via a q g.val)) := by
    dsimp only [switched,L]
    rw [← map_mul,← map_mul,inv_mul_cancel_right,map_mul,map_mul]
  rw [Matrix.mul_assoc,hg,← Matrix.mul_assoc,← he,Matrix.mul_assoc]

end AtCrystal

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open Matrix Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial Crystalline.Rational OverUnramified
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open AbovePrime Division.Fontaine
namespace AtCrystal
variable {ℓ : ℕ} [Fact ℓ.Prime]
  {I : Type u} [Fintype I] [DecidableEq I]
  {W : Type u} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {a : Γ ≃ₜ* Aut (fibre U)} {p : Path U (initial k m)}
  {ρ : Γ →* Matrix I I ℚ_[ℓ]} {n : I → ℕ}
  {e : AlgebraicClosure k →+* A ℓ} {q : Path U ht}
  {v : PointAt H ℓ} (d : Position v)
  {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (r : GK H →* GL J V.D)

def constants (e : AlgebraicClosure k →+* A ℓ) (a : Γ ≃ₜ* Aut (fibre U))
    (p : Path U (initial k m)) (ρ : Γ →* Matrix I I ℚ_[ℓ]) (n : I → ℕ) : Prop :=
  ∃ (u : I → ℤ_[ℓ]ˣ) (x : I → (W₀ ℓ)ˣ), same_weight u n ∧
    (∀ i, WittVector.frobenius (x i).val = Constants.base ℓ (u i).val * (x i).val) ∧
    ∀ i (g : localGroup e), constant_factor (x i) (n i) g.val (side e a p ρ g i i)

theorem propagate (M : Frobenii) {h : LiesOver e d.globalMap}
    (hρ : ∀ i j, Continuous fun g ↦ ρ g i j)
    (hD : DiscPath.diagonal e a p ρ)
    (hc : constants e a p ρ n) (hm : matched e a p ρ n d.globalMap q h)
    (hr : Label.subsystem (scalarExtension (Coefficient.base V) r) a q ρ (closureScalar κ)) :
    cut_at d κ r M := by
  obtain ⟨u,x,hw,hf,he⟩ := hc
  obtain ⟨b,hb⟩ := hm
  have matchAt (g : decomp v.w) (i j : I) (hij : n j ≤ n i) :
      switched v a q ρ b g i j = side e a p ρ (Subgroup.inclusion h.le (restrict d g)) i j := by
    have h₀ := hb (restrict d g) i j hij
    rw [restriction] at h₀
    exact h₀
  refine stalk_dimension d κ r M (law (v:=v) (a:=a) (q:=q) (ρ:=ρ) b) (entries hρ b) ?_ hf hw ?_
    (switch_embedding κ r b hr)
  · intro g i j hne hn
    rw [matchAt g i j hn]
    exact hD (Subgroup.inclusion h.le (restrict d g)) i j hne
  · intro i g
    rw [matchAt g i i le_rfl]
    exact he i (Subgroup.inclusion h.le (restrict d g))

end AtCrystal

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

open Matrix Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial Crystalline.Rational OverUnramified
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open AbovePrime Division.Fontaine
namespace AtCrystal
variable {ℓ : ℕ} [Fact ℓ.Prime]
  {I : Type u} [Fintype I] [DecidableEq I]
  {W : Type u} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {a : Γ ≃ₜ* Aut (fibre U)} {p : Path U (initial k m)}
  {ρ : Γ →* Matrix I I ℚ_[ℓ]} {n : I → ℕ}
  {e : AlgebraicClosure k →+* A ℓ} {q : Path U ht}
  {v : PointAt H ℓ} (d : Position v)
  {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (r : GK H →* GL J V.D)
open BUFM.Sen.Concrete
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
variable {R : Γ →* Matrix W W ℚ_[ℓ]} (M : Frobenii)

def has_periods (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
    (R : Γ →* Matrix W W ℚ_[ℓ]) (I : Type u) [Fintype I] [DecidableEq I] : Prop :=
  ∀ e : AlgebraicClosure k →+* A ℓ, ∃ T : Spectrum a p R I (witness e),
    constants e a p T.representation T.weight

theorem uniform_crystalline (hc : ∀ i j, Continuous fun g ↦ R g i j)
    (hp : has_periods a p R I) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1}, Close ℓ N t → ∀ q : Path U ht, ∀ r : GK H →* GL J V.D,
        Label.subsystem (scalarExtension (Coefficient.base V) r) a q R (closureScalar κ) →
          Completion.isCrystalline (period_model M) κ r := by
  choose S hS using hp
  let L := fun i : k →+* A ℓ ↦ S (viewpoint i)
  obtain ⟨N,hN⟩ := uniform (standardCp ℓ) a p (fun i ↦ (L i).representation)
    (fun i ↦ (L i).weight) (fun i ↦ enough a p R I hc _ (L i))
  refine ⟨N,?_⟩
  intro H _ _ _ t ht hh q r hr z w hw
  let d := position (Completion.point z w hw)
  let f := d.globalMap
  let i := baseOf k f
  exact propagate d κ r M ((L i).continuous hc) (Spectrum.diagonal_at _ (L i))
    (hS (viewpoint i)) (hN f (depth_of_small _ f hh) q)
    ((L i).carries (closureScalar κ) q (scalarExtension _ r) hr)

end AtCrystal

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

open Matrix Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial Crystalline.Rational OverUnramified
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open AbovePrime Division.Fontaine
namespace AtCrystal
variable {ℓ : ℕ} [Fact ℓ.Prime]
  {I : Type u} [Fintype I] [DecidableEq I]
  {W : Type u} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {a : Γ ≃ₜ* Aut (fibre U)} {p : Path U (initial k m)}
  {ρ : Γ →* Matrix I I ℚ_[ℓ]} {n : I → ℕ}
  {e : AlgebraicClosure k →+* A ℓ} {q : Path U ht}
  {v : PointAt H ℓ} (d : Position v)
  {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (r : GK H →* GL J V.D)
open BUFM.Sen.Concrete
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
variable {R : Γ →* Matrix W W ℚ_[ℓ]} (M : Frobenii)

def good_stalk (r : GK H →* GL J V.D) : Prop :=
  Completion.isCrystalline (period_model M) κ r ∧ local_result κ r

theorem uniform_stalk {P : Matrix W W ℚ_[ℓ]} (hc : ∀ i j, Continuous fun g ↦ R g i j)
    (hp : has_periods a p R I) (hr : condition a p R P I) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1}, Close ℓ N t → ∀ q : Path U ht, ∀ r : GK H →* GL J V.D,
        Spectrum.in_image (a:=a) (ρ:=R) (closureScalar κ) q
          (scalarExtension (Coefficient.base V) r) P → good_stalk κ M r := by
  obtain ⟨N,hN⟩ := uniform_crystalline (J:=J) κ M hc hp
  obtain ⟨F,hF⟩ := uniform_specialization (J:=J) a p R κ P hc hr
  refine ⟨max N F,?_⟩
  intro H _ _ _ t ht hh q r he
  refine ⟨hN (Label.narrow hh (le_max_left _ _)) q r ?_,
    hF (Label.narrow hh (le_max_right _ _)) q r he⟩
  obtain ⟨B,hi,_,hb⟩ := he
  exact ⟨B,hi,hb⟩

end AtCrystal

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

open Matrix Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial Crystalline.Rational OverUnramified
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open AbovePrime Division.Fontaine
namespace AtCrystal
variable {ℓ : ℕ} [Fact ℓ.Prime]
  {I : Type u} [Fintype I] [DecidableEq I]
  {W : Type u} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {a : Γ ≃ₜ* Aut (fibre U)} {p : Path U (initial k m)}
  {ρ : Γ →* Matrix I I ℚ_[ℓ]} {n : I → ℕ}
  {e : AlgebraicClosure k →+* A ℓ} {q : Path U ht}
  {v : PointAt H ℓ} (d : Position v)
  {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (r : GK H →* GL J V.D)

variable (r₀ : GK k →* Matrix W W ℤ_[ℓ]) (P : Matrix W W ℚ_[ℓ])
  {z : Primes.Frobenius k} {hz : Primes.below z.v = ℓ}
  {X : Matrix W I ℚ_[ℓ]} {Y : Matrix I W ℚ_[ℓ]}

def twist (z : Primes.Frobenius k) (c : ℤ_[ℓ]ˣ) (n : ℕ) (g : decomp z.w) : ℚ_[ℓ] :=
  (↑c.val : ℚ_[ℓ]) * (↑(epsilon k ℓ g.val).val : ℚ_[ℓ])^n

theorem twist_nonzero (c : ℤ_[ℓ]ˣ) (n : ℕ) (g : decomp z.w) : twist z c n g ≠ 0 :=
  mul_ne_zero (c.isUnit.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).ne_zero (pow_ne_zero _
    ((epsilon k ℓ g.val).isUnit.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).ne_zero)

def columns (hz : Primes.below z.v = ℓ) (X : Matrix W I ℚ_[ℓ]) (n : I → ℕ) : Prop :=
  ∃ (y : Position (localPoint z hz)) (u : I → ℤ_[ℓ]ˣ) (x : I → (W₀ ℓ)ˣ), same_weight u n ∧
    (∀ i, WittVector.frobenius (x i).val = Constants.base ℓ (u i).val * (x i).val) ∧
    ∀ (g : decomp z.w) i, ∃ c : ℤ_[ℓ]ˣ, (g.val ∈ Primes.inertia z.w → c = 1) ∧
      WittVector.map (Constants.residueAction (y.lift g)) (x i).val =
        Constants.base ℓ c.val * (x i).val ∧
      ∀ j, ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r₀ g.val) * X) j i * twist z c (n i) g = X j i

def crystalline_zero (I : Type u) [Fintype I] [DecidableEq I] : Prop :=
  ∀ z : Primes.Frobenius k, ∀ hz : Primes.below z.v = ℓ,
    ∃ (X : Matrix W I ℚ_[ℓ]) (Y : Matrix I W ℚ_[ℓ]) (n : I → ℕ),
      X * Y = 1 ∧ Y * X = 1 ∧ Label.minors n (Y * P * X) ∧ columns r₀ hz X n

theorem factors (h : columns r₀ hz X n) (g : decomp z.w) (i : I) :
    ∃ d : ℚ_[ℓ], d ≠ 0 ∧
      (g.val ∈ Primes.inertia z.w → d = (↑(epsilon k ℓ g.val).val : ℚ_[ℓ]) ^ n i) ∧
      ∀ j, ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r₀ g.val) * X) j i * d = X j i := by
  obtain ⟨_,_,_,_,_,hb⟩ := h
  obtain ⟨c,hi,_,hc⟩ := hb g i
  exact ⟨_,twist_nonzero c _ g,fun h ↦ by simp [twist,hi h],hc⟩

theorem to_spectrum (h : crystalline_zero r₀ P I) : TowerAction.spectrum_zero r₀ P I := by
  intro z hz
  obtain ⟨X,Y,n,hX,hY,hm,hb⟩ := h z hz
  exact ⟨X,Y,n,hX,hY,hm,factors r₀ hb⟩

end AtCrystal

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

open Matrix Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial Crystalline.Rational OverUnramified
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open AbovePrime Division.Fontaine
namespace AtCrystal
variable {ℓ : ℕ} [Fact ℓ.Prime]
  {I : Type u} [Fintype I] [DecidableEq I]
  {W : Type u} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {a : Γ ≃ₜ* Aut (fibre U)} {p : Path U (initial k m)}
  {ρ : Γ →* Matrix I I ℚ_[ℓ]} {n : I → ℕ}
  {e : AlgebraicClosure k →+* A ℓ} {q : Path U ht}
  {v : PointAt H ℓ} (d : Position v)
  {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (r : GK H →* GL J V.D)

variable (r₀ : GK k →* Matrix W W ℤ_[ℓ]) (P : Matrix W W ℚ_[ℓ])
  {z : Primes.Frobenius k} {hz : Primes.below z.v = ℓ}
  {X : Matrix W I ℚ_[ℓ]} {Y : Matrix I W ℚ_[ℓ]}

theorem read_entry (hY : Y * X = 1) {g : decomp z.w} {i : I} {c : ℤ_[ℓ]ˣ}
    (h : ∀ j, ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r₀ g.val) * X) j i *
      twist z c (n i) g = X j i) :
    twist z c (n i) g * (Y * (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r₀ g.val) * X) i i = 1 := by
  rw [mul_comm,Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_mul,
    ← (show (Y * X) i i = 1 by rw [hY,Matrix.one_apply_eq]),Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc,h j]

theorem to_periods {R : Γ →* Matrix W W ℚ_[ℓ]}
    (hR : ∀ g, R (Paths.via a p g) = (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r₀ g))
    (h : crystalline_zero r₀ P I) : has_periods a p R I := by
  intro e
  obtain ⟨X,Y,n,hX,hY,_,hb⟩ := h (witness e) (under_place e)
  have hF := factors r₀ hb
  let T : Spectrum a p R I (witness e) := ⟨X,Y,hX,hY,n,fun g i ↦ by rw [hR]; exact hF g i⟩
  obtain ⟨y,u,x,hu,hx,hg⟩ := hb
  refine ⟨T,u,x,hu,hx,?_⟩
  intro i g
  let g₀ : decomp (witness e).w := ⟨atEmbedding e g,inside e g⟩
  obtain ⟨c,_,hc,hs⟩ := hg g₀ i
  refine ⟨c.val,?_,?_⟩
  · rw [residue_independent y (e:=e) (g:=g₀) (s:=g.val) (embedding_apply e g)]
    exact hc
  · change ((↑c.val : ℚ_[ℓ]) * (↑(χ g.val).val : ℚ_[ℓ]) ^ n i) *
      (Y * R (Paths.via a p (atEmbedding e g)) * X) i i = 1
    rw [hR,character_embedding e g]
    exact read_entry r₀ (n:=n) (g:=g₀) (i:=i) (c:=c) hY hs

end AtCrystal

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

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

open AtCrystal Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
variable (M : Frobenii) (c : T.Tower) (s : Compass.AnalyticAt β m) (hm : 2 < m)
  {B : ZMod m → Matrix W W ℤ} (hx : X.Acts B)

open SinglePlace SinglePlace.OrdinaryGrading SinglePlace.Potential Label AbovePrime
variable {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (R : Matrix W W ℚ_[ℓ])

variable {I : Type u} [Fintype I] [DecidableEq I]
  (hR : ∀ i, Commute R ((Int.castRingHom ℚ_[ℓ]).mapMatrix (B i)))
  {r₀ : GK k →* Matrix W W ℤ_[ℓ]} (hr₀ : ∀ g, T.atOrigin g (r₀ g))
  (hs : crystalline_zero r₀ R I)
include hr₀ hs in
theorem fixed_periods :
    has_periods P.identify P.paths.zero (rational P c) I := by
  apply to_periods r₀ R _ hs
  intro g
  have he : integral P c (sigma P g) = r₀ g := by
    refine positive_ext fun a ha ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_
    exact (origin P c g a ha _).symm.trans (hr₀ g a ha _)
  exact congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix he

include hx s hm hR hr₀ hs in
theorem crystalline_specialize :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} {u₀ : FieldView k H}, Close ℓ N t →
      ∀ (η : Between u₀ t ht) (r : GK H →* GL J V.D),
        on_stalk κ R (c.stalk η) r → good_stalk κ M r := by
  let P := (generic_gives_all GenericSets.affine_sites).line k m
  obtain ⟨N,hN⟩ := uniform_stalk (J:=J) κ M (rational_continuous P c) (fixed_periods P c R hr₀ hs)
    (all_ranks P c (from_loops P c s hm hx hR) (from_zero P c hr₀ (to_spectrum r₀ R hs)))
  refine ⟨N,?_⟩
  intro H _ _ _ t ht u₀ h η r hr
  exact hN h (sectionPath P η) r (to_image P η c κ R r hr)

include hx s hm hR hr₀ hs in
theorem crystalline_specialize_over :
    ∃ N : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra k H]
      [Field F] [NumberField F] [Algebra H F] [Algebra k F] [IsScalarTower k H F]
      {t : H} {ht : t^m ≠ 1} {u₀ : FieldView k H}, Close ℓ N t →
      ∀ (η : Between u₀ t ht) (Z : FieldView H F) (r : GK F →* GL J V.D),
        on_stalk κ R ((c.stalk η).comp Z.emb) r → good_stalk κ M r := by
  let P := (generic_gives_all GenericSets.affine_sites).line k m
  obtain ⟨N,hN⟩ := uniform_stalk (J:=J) κ M (rational_continuous P c) (fixed_periods P c R hr₀ hs)
    (all_ranks P c (from_loops P c s hm hx hR) (from_zero P c hr₀ (to_spectrum r₀ R hs)))
  refine ⟨N,?_⟩
  intro H F _ _ _ _ _ _ _ _ t ht u₀ h η Z r hr
  exact hN (over_close F h) (liftPath Z (nonboundary F ht) (sectionPath P η)) r
     (to_image_over P η c κ R Z _ r hr)


end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AtCrystal.propagate

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AtCrystal.uniform_crystalline

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.TowerAction.crystalline_specialize

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.TowerAction.crystalline_specialize_over

