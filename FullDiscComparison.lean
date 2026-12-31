import FlagCriterion

/-! # Uniform crystalline and Hodge comparison at the auxiliary coefficient prime -/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4500
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
open BUFM.Periods.FiniteFiltration


attribute [local instance] crystallineAlg


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
attribute [local instance] structureMap
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
  (d : Position v) {M : Frobenii}
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {ρ : decomp v.w → Matrix ι ι ℚ_[p]} {n : ι → ℕ}
  {t₀ u₀ : ι → (Bcris p)ˣ} {a : ι → ℤ_[p]ˣ}
  {W : Type u} [AddCommGroup W] [Module ℚ_[p] W]
  {E : Type w} [AddCommGroup E] [Module ℚ_[p] E]


theorem witt_basis (M : Frobenii)
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    {x : ι → (W₀ p)ˣ}
    (hf : ∀ i, WittVector.frobenius (x i).val = Constants.base p (a i).val * (x i).val)
    (hw : same_weight a n)
    (he : ∀ i g, constant_factor (x i) (n i) (d.lift g) (ρ g i i))
    : ∃ T : Matrix ι ι (period_model M p).R, IsUnit T ∧
      ∀ g, (algebraMap ℚ_[p] (period_model M p).R).mapMatrix (ρ g) *
        ((period_model M p).σ (d.lift g)).toRingEquiv.toRingHom.mapMatrix T = T := by
  have hu₀ : ∀ i g, ∃ c : ℚ_[p], c * ρ g i i = 1 ∧
      actB (d.lift g) (witt_unit (x i) * tUnit p ^ n i).val =
        algebraMap ℚ_[p] (Bcris p) c * (witt_unit (x i) * tUnit p ^ n i).val := by
    intro i g
    obtain ⟨c,hc,he⟩ := he i g
    exact ⟨_,he, unit_twist d hc _⟩
  obtain ⟨T,hT,hg⟩ := crystalline_basis d (model_valid M p)
    (t₀ := fun i ↦ witt_unit (x i) * tUnit p ^ n i)
    hr hc hu hu₀ (fun i ↦ ⟨witt_unit (x i),rfl,unit_bounds _⟩)
    (fun i ↦ unit_frob (hf i) _) (avoids_tate hw)
  refine ⟨T,hT,fun g ↦ ?_⟩
  exact Matrix.ext fun i j ↦ congrFun ((hg j).2.2 g) i

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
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

open Matrix
namespace Adapted
variable {I W G : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Group G]
    {F : Type v} [Field F] {C : Type w} [CommRing C]
    (r : G →* Matrix W W F) (X : Matrix W I F) (Y : Matrix I W F)
    (hX : X * Y = 1) (hY : Y * X = 1) (b : G)

include hX hY in
theorem descend {D : Type u} (A : D → Matrix W W F) (B : D → Matrix I I F)
    (f : F →+* C) (δ : D → C →+* C) (T : Matrix I I C)
    (hA : ∀ g, A g * X = X * B g)
    (hδ : ∀ g z, δ g (f z) = f z) (hT : IsUnit T)
    (ht : ∀ g, f.mapMatrix (B g) * (δ g).mapMatrix T = T) :
    ∃ L : Matrix.GeneralLinearGroup W C, ∀ g, f.mapMatrix (A g) *
      (δ g).mapMatrix L.val = L.val := by
  have hc : IsUnit (X.map f * T * Y.map f) := by
    have aux (U V : Matrix I I C) (hu : U * V = 1) :
        (X.map f * U * Y.map f) * (X.map f * V * Y.map f) = 1 := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (Y.map f),
          ← Matrix.map_mul,hY,show (1 : Matrix I I F).map f = 1 from f.mapMatrix.map_one,
          Matrix.mul_one,Matrix.mul_assoc _ U,hu,Matrix.mul_one,← Matrix.map_mul,hX]
      exact f.mapMatrix.map_one
    exact ⟨⟨_,X.map f * hT.unit.inv * Y.map f,
      aux _ _ hT.unit.mul_inv,aux _ _ hT.unit.inv_mul⟩,rfl⟩
  refine ⟨hc.unit,fun g ↦ ?_⟩
  have he : (X.map f).map (δ g) = X.map f := by ext i j; apply hδ
  have hy : (Y.map f).map (δ g) = Y.map f := by ext i j; apply hδ
  rw [hc.unit_spec,RingHom.mapMatrix_apply (δ g),Matrix.map_mul,Matrix.map_mul,he,hy,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,RingHom.mapMatrix_apply,← Matrix.map_mul,hA,
    Matrix.map_mul,Matrix.mul_assoc _ ((B g).map f)]
  exact congrArg (fun N ↦ X.map f * N * Y.map f) (ht g)
end Adapted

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
theorem match_periods (M : Frobenii) {h : LiesOver e d.globalMap}
    (hρ : ∀ i j, Continuous fun g ↦ ρ g i j) (hD : DiscPath.diagonal e a p ρ)
    (hc : constants e a p ρ n) (b : Γ)
    (hb : ∀ g : localGroup d.globalMap, ∀ i j, n j ≤ n i →
      ρ (b * Paths.via a q (atEmbedding d.globalMap g) * b⁻¹) i j =
        side e a p ρ (Subgroup.inclusion h.le g) i j)
    : ∃ T : Matrix I I (period_model M ℓ).R, IsUnit T ∧
      ∀ g, (algebraMap ℚ_[ℓ] (period_model M ℓ).R).mapMatrix (switched v a q ρ b g) *
        ((period_model M ℓ).σ (d.lift g)).toRingEquiv.toRingHom.mapMatrix T = T := by
  obtain ⟨u,x,hw,hf,he⟩ := hc
  have matchAt (g : decomp v.w) (i j : I) (hij : n j ≤ n i) :
      switched v a q ρ b g i j = side e a p ρ (Subgroup.inclusion h.le (restrict d g)) i j := by
    have h₀ := hb (restrict d g) i j hij
    rw [restriction] at h₀
    exact h₀
  refine witt_basis d M (law (v:=v) (a:=a) (q:=q) (ρ:=ρ) b) (entries hρ b) ?_ hf hw ?_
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

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
theorem periods_at (M : Frobenii) {h : LiesOver e d.globalMap}
    (R : Γ →* Matrix W W ℚ_[ℓ]) (S : Spectrum a p R I (witness e))
    (hR : ∀ i j, Continuous fun g ↦ R g i j)
    (hc : constants e a p S.representation S.weight)
    (hm : matched e a p S.representation S.weight d.globalMap q h) :
    Completion.localBasis (period_model M ℓ) d (fun σ ↦
      R (Paths.via a q (Completion.localMap d σ))) := by
  obtain ⟨b,hb⟩ := hm
  obtain ⟨T,hT,ht⟩ := match_periods d M (h:=h) (S.continuous hR)
    (Spectrum.diagonal_at e S) hc b hb
  obtain ⟨hX,hY⟩ := Adapted.switched_change R S.X S.Y S.XY S.YX b
  have hR' := fun g : decomp v.w ↦
    Adapted.switched_equation R S.X S.Y S.XY b (Paths.via a q g.val)
  obtain ⟨L,hL⟩ := Adapted.descend _ _ hX hY
    (fun g : decomp v.w ↦ R (Paths.via a q g.val)) (switched v a q S.representation b)
    (algebraMap ℚ_[ℓ] (period_model M ℓ).R)
    (fun g ↦ ((period_model M ℓ).σ (d.lift g)).toRingEquiv.toRingHom) T hR'
    (fun g z ↦ AlgEquiv.commutes _ z) hT ht
  refine ⟨L,fun σ ↦ ?_⟩
  have he := hL (d.C.onto v.above σ)
  have eq : d.lift (d.C.onto v.above σ) = d.i.push σ := by
    change d.i.push ((d.C.onto v.above).symm _) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [eq] at he
  exact he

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


def all_bases (M : Frobenii) (r : GK H → Matrix W W ℚ_[ℓ]) : Prop :=
  ∀ v : PointAt H ℓ, Completion.localBasis (period_model M ℓ) (position v)
    (fun σ ↦ r (Completion.localMap (position v) σ))

theorem uniform_bases (hc : ∀ i j, Continuous fun g ↦ R g i j)
    (hp : has_periods a p R I) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1}, Close ℓ N t → ∀ q : Path U ht,
        all_bases M (fun g ↦ R (Paths.via a q g)) := by
  choose S hS using hp
  let L := fun i : k →+* A ℓ ↦ S (viewpoint i)
  obtain ⟨N,hN⟩ := uniform (standardCp ℓ) a p (fun i ↦ (L i).representation)
    (fun i ↦ (L i).weight) (fun i ↦ enough a p R I hc _ (L i))
  refine ⟨N,?_⟩
  intro H _ _ _ t ht hh q v
  let d := position v
  let f := d.globalMap
  let i := baseOf k f
  exact periods_at d M R (L i) hc (hS (viewpoint i))
    (hN f (depth_of_small _ f hh) q)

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
theorem specialize_basis :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} {w : FieldView k H}, Close ℓ N t →
      ∀ η : Between w t ht,
        all_bases M (fun g ↦ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (c.stalk η g)) := by
  let P := (generic_gives_all GenericSets.affine_sites).line k m
  obtain ⟨N,hN⟩ := uniform_bases M (rational_continuous P c) (fixed_periods P c R hr₀ hs)
  refine ⟨N,?_⟩
  intro H _ _ _ t ht w hh η
  have he : (fun g ↦ rational P c (Paths.via P.identify (sectionPath P η) g)) =
      (fun g ↦ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (c.stalk η g)) :=
    funext fun g ↦ congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (stalk P η c _)
  rw [← he]
  exact hN hh _

include hr₀ hs in
theorem specialize_basis_over :
    ∃ N : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra k H]
      [Field F] [NumberField F] [Algebra H F] [Algebra k F] [IsScalarTower k H F]
      {t : H} {ht : t^m ≠ 1} {w : FieldView k H}, Close ℓ N t →
      ∀ (η : Between w t ht) (Z : FieldView H F),
        all_bases M (fun g ↦ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (((c.stalk η).comp Z.emb) g)) := by
  let P := (generic_gives_all GenericSets.affine_sites).line k m
  obtain ⟨N,hN⟩ := uniform_bases M (rational_continuous P c) (fixed_periods P c R hr₀ hs)
  refine ⟨N,?_⟩
  intro H F _ _ _ _ _ _ _ _ t ht w hh η Z
  let q := liftPath Z (nonboundary F ht) (sectionPath P η)
  have he : (fun g ↦ rational P c (Paths.via P.identify q g)) =
      (fun g ↦ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (((c.stalk η).comp Z.emb) g)) := by
    funext g
    rw [show Paths.via P.identify q g = _ from liftVia Z _ _ _ _]
    exact congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (stalk P η c _)
  rw [← he]
  exact hN (over_close F hh) q

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000
open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}
    {β : AlgebraicClosure K →+* ℂ}
    (O : Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O p) (o : Odd (D.m-3+1))
    (hp : ¬p ∣ D.m) (h : Fermat.oddExplicit Q hz O Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) (hs : D.m ∣ p-1)

open Matching AtCoefficient CharacterProjection
variable {O' : Type u} [CommRing O'] [IsDomain O'] {ξ : O'ˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O' →+* ℚ_[p]) (hd : Injective d₀)

open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open Specialization.RadicalCover.Generic.Splitting
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open SinglePlace.Potential Label AbovePrime
variable (u' : ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).OneTurn)
  (hv : X₀.Acts ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).circleMatrix)

open AtCrystal TowerAction
variable (M : Frobenii) {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)


include hr hn d hp h hs in
theorem zero_full :
    AtCrystal.crystalline_zero (c.stalk (startPath (selfView K) D.m))
      0
      (Characters (Slots (labels D e)) D.m) := by
  intro z hv
  let y := position (localPoint z hv)
  let b := cs y.i.e
  let j := y.C.i.comp Q.subfield.toRingHom
  let a := (Section.splitData_exists (b.comp (down p).toRingHom) j hs hz).choose
  obtain ⟨T⟩ := rational_table hz Y.projective b j hs
  let n := fun i : Characters (Slots (labels D e)) D.m => (Ground.index i).toNat
  refine ⟨T.U,T.L,n,T.ul,T.lu,by intro i j hij k l; simp,?_⟩
  choose r ψ hψ hφ hT using odd_lines Q hr hn d hz O Y T₀ o hp h c hs hv y T
  have hweight := Archimedean.pure_split j b a y.i.e.toRingHom hs
    (slot_count (admissible D e).injective) (n:=n) (a:=r) hφ
  exact Archimedean.from_unramified y hweight (fun i => ⟨ψ i,hψ i,hT i⟩)


include hr hn d hp h hs in
theorem odd_smooth (M : Frobenii) :
    ∃ N : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra K H]
      [Field F] [NumberField F] [Algebra H F] [Algebra K F] [IsScalarTower K H F]
      {t : H} {ht : t^D.m ≠ 1} {w : FieldView K H}, Close p N t →
      ∀ (η : Between w t ht) (Z₀ : FieldView H F),
        IntegralStalk.pointSmooth ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
          ((c.stalk η).comp Z₀.emb) (Ordinary.period_model M) (algebraMap H F t) := by
  obtain ⟨B,hB⟩ := specialize_basis_over M c 0 (origin_entries c)
    (zero_full Q hr hn d hz O Y T₀ o hp h c hs)
  refine ⟨B,?_⟩
  intro H F _ _ _ _ _ _ _ _ t ht w hh η Z₀ v _ _ _ z hm
  exact hB hh η Z₀ (Completion.point v z hm)


end Local
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000
open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 500000
variable {m : ℕ} [Fact m.Prime] (hr : RealBase K) (hm : 2 < m) (ho : Odd m)
    (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
    (Y : Central.EvenMarking m K)
    (o : Odd (m-3+1)) (ht : RootTrace m K)
    (hp : ¬p ∣ m)
    (Z : PencilCheck.Levels Y.reversal.L.j Y.U p)

    (h : Fermat.evenExplicit O Y (Z.cover.betti O o) o ht)

    (c : (BettiCovers.levels (Z.cover.betti O o) o).Tower)


    (hs : m ∣ p-1) {n : ℕ} (he : Even n) (hd : n+2 < m)
    (f : ℚ_[p] →+* E) (j : AlgebraicClosure K →+* E)

open IntegralPencil.Circles Pole Mirror SinglePlace.Potential Label AbovePrime
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Specialization.RadicalCover.Generic.Splitting
variable (hdisc : FermatDisc (Y.reversal.ranked ht.choose_spec.1) Y.U.matrix)

open AtCrystal TowerAction
variable (M : Frobenii) {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)


include hr hm ho hp h hs in
theorem even_complete (M : Frobenii) :
    ∃ B : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
      {t : H} {h₀ : t^m ≠ 1} {w : FieldView K H}, Close p B t →
      ∀ (η : Between w t h₀) (v : atPrime H p),
        pointCompletion (c.stalk η) (Ordinary.period_model M) v := by
  obtain ⟨E,hE,h₀,hc',hi,hτ,hT,hR,hA,A,hA'⟩ := coefficient_field.{u} p
  let j := (IsAlgClosed.lift (R:=ℚ) (S:=AlgebraicClosure K) (M:=E)).toRingHom
  let f := coeff (algebraMap ℤ_[p] E)
  obtain ⟨B,hB⟩ := specialize_basis M c _ (origin_entries c)
    (zero_even hr hm ho O Y o ht hp Z h c hs (n:=0) Even.zero hm f j)
  refine ⟨B,?_⟩
  intro H _ _ _ t h₀ w hh η v z hvm
  exact hB hh η (Completion.point v z hvm)

end Local
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000
open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}
    {β : AlgebraicClosure K →+* ℂ}
    (O : Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O p) (o : Odd (D.m-3+1))
    (hp : ¬p ∣ D.m) (h : Fermat.oddExplicit Q hz O Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) (hs : D.m ∣ p-1)

open Matching AtCoefficient CharacterProjection
variable {O' : Type u} [CommRing O'] [IsDomain O'] {ξ : O'ˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O' →+* ℚ_[p]) (hd : Injective d₀)

open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open Specialization.RadicalCover.Generic.Splitting
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open SinglePlace.Potential Label AbovePrime
variable (u' : ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).OneTurn)
  (hv : X₀.Acts ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).circleMatrix)

open AtCrystal TowerAction
variable (M : Frobenii) {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)



open BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective

abbrev fixedFrobenii : Frobenii := selected (complete_frobenius Fundamental.proved)
abbrev fixedModel := Ordinary.period_model fixedFrobenii

include hr hn d hp h hs hd u' hv in
theorem odd_local :
    ∃ B : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra K H]
      [Field F] [NumberField F] [Algebra K F] [Algebra H F] [Algebra N F]
      [IsScalarTower K H F] [IsScalarTower K N F]
      {t : H} {ht : t^D.m ≠ 1} {v₀ : FieldView K H}, Close p B t →
      ∀ (η : Between v₀ t ht) (Z₀ : FieldView H F), FieldView.Rigidity.Constants Q v₀ Z₀ →
      (∀ (C : Cp.{u} p) (V : Relative (labels D e) N),
        V.C = BUFM.PoleProof.family (oddDegree D).le (slot_count (admissible D e).injective) N →
        ∀ j : F →+* A p, ∃ τ : AlgebraicClosure F →+* A p,
          (∀ x : F, τ (algebraMap F _ x) = j x) ∧
          IntegralStalk.pointHodge ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
            ((c.stalk η).comp Z₀.emb) V (nonboundary F ht) C τ) ∧
      IntegralStalk.pointSmooth ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
        ((c.stalk η).comp Z₀.emb) fixedModel (algebraMap H F t) ∧
      letI := matrixOrder ι
      ∀ r : GK F →* GL ι V.D,
        on_stalk κ (odd_projector hz hx d₀ Y.projective) ((c.stalk η).comp Z₀.emb) r →
        AuxiliaryPrime.Crystals p e (scalarExtension (Coefficient.base V) r) ∧
        good_stalk κ fixedFrobenii r := by
  letI := matrixOrder ι
  obtain ⟨b,hb⟩ := odd_hodge_over Q hr hn d hz O Y T₀ o hp h c hs u' hv fixedFrobenii
  obtain ⟨a,ha⟩ := odd_smooth Q hr hn d hz O Y T₀ o hp h c hs fixedFrobenii
  obtain ⟨l,hl⟩ := odd_specialize_over (J:=ι) Q hr hn d hz O Y T₀ o hp h c hs hx d₀ hd u' hv
    fixedFrobenii κ
  refine ⟨max b (max a l),?_⟩
  intro H F _ _ _ _ _ _ _ _ _ _ t ht w hh η Z₀ hZ
  have he := Label.narrow hh (le_max_right _ _)
  refine ⟨hb (Label.narrow hh (le_max_left _ _)) η Z₀ hZ,
    ha (Label.narrow he (le_max_left _ _)) η Z₀,?_⟩
  intro r h
  have hg := hl (Label.narrow he (le_max_right _ _)) η Z₀ r h
  exact ⟨(FlagCriterion.crystals_iff κ r e hs).mpr hg.2.1,hg⟩


end Local
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000
open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 500000
variable {m : ℕ} [Fact m.Prime] (hr : RealBase K) (hm : 2 < m) (ho : Odd m)
    (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
    (Y : Central.EvenMarking m K)
    (o : Odd (m-3+1)) (ht : RootTrace m K)
    (hp : ¬p ∣ m)
    (Z : PencilCheck.Levels Y.reversal.L.j Y.U p)

    (h : Fermat.evenExplicit O Y (Z.cover.betti O o) o ht)

    (c : (BettiCovers.levels (Z.cover.betti O o) o).Tower)


    (hs : m ∣ p-1) {n : ℕ} (he : Even n) (hd : n+2 < m)
    (f : ℚ_[p] →+* E) (j : AlgebraicClosure K →+* E)

open IntegralPencil.Circles Pole Mirror SinglePlace.Potential Label AbovePrime
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Specialization.RadicalCover.Generic.Splitting
variable (hdisc : FermatDisc (Y.reversal.ranked ht.choose_spec.1) Y.U.matrix)

open AtCrystal TowerAction
variable (M : Frobenii) {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)


include hr hm ho hp h he hd hdisc in
theorem even_local :
    let R := rational_cut Y.reversal.betti f hs ht.choose_spec.1 (Betti.primitiveAt j ht.choose_spec.1) n
    ∃ B : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
      {t : H} {h₀ : t^m ≠ 1} {w : FieldView K H}, Close p B t →
      ∀ (η : Between w t h₀),
        (∀ v : atPrime H p, pointCompletion (c.stalk η) fixedModel v) ∧
        ∀ r : GK H →* GL J V.D, on_stalk κ R (c.stalk η) r → good_stalk κ fixedFrobenii r := by
  obtain ⟨a,ha⟩ := even_complete hr hm ho O Y o ht hp Z h c hs fixedFrobenii
  obtain ⟨b,hb⟩ := even_specialize (J:=J) hr hm ho O Y o ht hp Z h c hs he hd f j hdisc fixedFrobenii κ
  refine ⟨max a b,?_⟩
  intro H _ _ _ t h₀ w hh η
  exact ⟨ha (Label.narrow hh (le_max_left _ _)) η,hb (Label.narrow hh (le_max_right _ _)) η⟩

end Local
end Jacobi
end BUFM.PoleProof
end



