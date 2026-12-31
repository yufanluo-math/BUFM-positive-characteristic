import CoreBatch10041
import CoreBatch00515
import CoreBatch10042
import CoreBatch00544
import CoreBatch00525


-- Positive.ClearingDenominatorsOfASeriesAlgebraicOverTheLaurentField
section


/-! # Passing from a Laurent relation to an integral relation -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C E : Type u} [Field C] [Field E] {b : C →+* E}
abbrev inAlgebraicPart (b : C →+* E) (x : Laurent E) : Prop :=
  letI := (extend b).toAlgebra
  IsIntegral (Laurent C) x

abbrev series (E : Type u) [Field E] := algebraMap E⟦X⟧ (Laurent E)

theorem first_coefficient [IsAlgClosed C] {x : E⟦X⟧}
    (h : inAlgebraicPart b (series E x)) :
    ∃ y, b y = PowerSeries.constantCoeff E x := by
  letI := (extend b).toAlgebra
  letI := ((series E).comp (PowerSeries.map b)).toAlgebra
  letI : IsScalarTower C⟦X⟧ (Laurent C) (Laurent E) :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (extend_series b x).symm)
  obtain ⟨P,hP,h₁⟩ := (IsFractionRing.isAlgebraic_iff C⟦X⟧ (Laurent C) (Laurent E)).mpr
    (IsIntegral.isAlgebraic h)
  apply constant_in_base b hP
  apply IsFractionRing.injective E⟦X⟧ (Laurent E)
  rw [Polynomial.hom_eval₂,map_zero]
  exact h₁


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.RemovingOneCoefficientFromAnAlgebraicLaurentSeries
section


/-! # Algebraicity of the shifted tail of a power series -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C E : Type u} [Field C] [Field E] {b : C →+* E}
theorem from_small (b : C →+* E) (z₀ : Laurent C) : inAlgebraicPart b (extend b z₀) := by
  letI := (extend b).toAlgebra
  exact isIntegral_algebraMap (x:=z₀) (A:=Laurent E)

theorem tail {x y : E⟦X⟧} {a : C} (h : inAlgebraicPart b (series E x))
    (e : x - PowerSeries.C E (b a) = PowerSeries.X * y) :
    inAlgebraicPart b (series E y) := by
  letI := (extend b).toAlgebra
  have hv : IsIntegral (Laurent C) (scalar E (b a)) := by
    rw [← extend_scalar]
    exact from_small b _
  have hz : IsIntegral (Laurent C) (z E) := by
    rw [← extend_z b]
    exact from_small b _
  have hy : series E y = (z E)⁻¹ * (series E x - scalar E (b a)) := by
    have ey : z E * series E y = series E x - scalar E (b a) :=
      ((map_mul (series E) PowerSeries.X y).symm.trans
      ((congrArg (series E) e.symm).trans (map_sub _ _ _)))
    rw [← ey,inv_mul_cancel_left₀ (z_ne E)]
  rw [hy]
  exact hz.inv.mul ((show IsIntegral (Laurent C) (series E x) from h).sub hv)


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AllCoefficientsOfAnAlgebraicPowerSeriesDescend
section


/-! # Descent of all coefficients and reconstruction of the power series -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C E : Type u} [Field C] [Field E] {b : C →+* E}
variable [IsAlgClosed C]

theorem coefficients {x : E⟦X⟧} (h : inAlgebraicPart b (series E x)) (n : ℕ) :
    ∃ a, b a = PowerSeries.coeff E n x := by
  induction n generalizing x with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact first_coefficient h
  | succ n ih =>
    obtain ⟨a,ha⟩ := first_coefficient h
    have hd : PowerSeries.X ∣ x - PowerSeries.C E (b a) := by
      rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,ha,sub_self]
    obtain ⟨y,hy⟩ := hd
    have he := congrArg (PowerSeries.coeff E (n+1)) hy
    rw [map_sub,PowerSeries.coeff_C,if_neg (Nat.succ_ne_zero _),sub_zero,
      PowerSeries.coeff_succ_X_mul] at he
    rw [he]
    exact ih (tail h hy)

theorem series_descend {x : E⟦X⟧} (h : inAlgebraicPart b (series E x)) :
    ∃ y : C⟦X⟧, PowerSeries.map b y = x := by
  choose a ha using coefficients h
  refine ⟨PowerSeries.mk a,?_⟩
  ext n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,ha]


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheOriginalLaurentFieldIsRelativelyAlgebraicallyClosed
section


/-! # Relative algebraic closedness under extension of the constants -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C E : Type u} [Field C] [Field E] {b : C →+* E}
variable [IsAlgClosed C]

theorem relative_laurent {x : Laurent E} (h : inAlgebraicPart b x) :
    ∃ y, extend b y = x := by
  letI := (extend b).toAlgebra
  have aux (z₀ : Laurent E) (ha : inAlgebraicPart b z₀)
      (hi : IsLocalization.IsInteger E⟦X⟧ z₀) : ∃ y, extend b y = z₀ := by
    obtain ⟨a,rfl⟩ := hi
    obtain ⟨c,hc⟩ := series_descend ha
    exact ⟨series C c,(extend_series b c).trans (congrArg (series E) hc)⟩
  rcases ValuationRing.isInteger_or_isInteger E⟦X⟧ x with hi|hi
  · exact aux x h hi
  · obtain ⟨y,hy⟩ := aux x⁻¹ (IsIntegral.inv h) hi
    exact ⟨y⁻¹,by rw [map_inv₀,hy,inv_inv]⟩


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ChangingTheConstantsAndRotatingTheParameterOfABranch
section


/-! # Radical branches and rotations over the extended field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}

abbrev Root (C₀ : Type u) [Field C₀] (d : ℕ) := RootRing d (z C₀)

abbrev inc (C₀ : Type u) [Field C₀] (d : ℕ) :=
  algebraMap (Laurent C₀) (Root C₀ d)

def turn (ξ : C₀) (h : ξ ^ d = 1) : Root C₀ d →ₐ[Laurent C₀] Root C₀ d :=
  evaluate (radical d (z C₀) * inc C₀ d (scalar C₀ ξ)) (by
    rw [mul_pow,satisfies,← map_pow,← map_pow,h,map_one,map_one,mul_one])

theorem turn_radical (ξ : C₀) (h : ξ ^ d = 1) :
    turn ξ h (radical d (z C₀)) = radical d (z C₀) * inc C₀ d (scalar C₀ ξ) :=
  evaluate_apply _ _

def expand (b : C₀ →+* C₁) (d : ℕ) : Root C₀ d →+* Root C₁ d :=
  AdjoinRoot.lift (f:=equation d (z C₀)) ((inc C₁ d).comp (extend b)) (radical d (z C₁)) (by
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,RingHom.comp_apply,extend_z,
      satisfies,sub_self])

theorem expand_radical (b : C₀ →+* C₁) :
    expand b d (radical d (z C₀)) = radical d (z C₁) :=
  AdjoinRoot.lift_root _

theorem expand_inc (b : C₀ →+* C₁) (v : Laurent C₀) :
    expand b d (inc C₀ d v) = inc C₁ d (extend b v) :=
  AdjoinRoot.lift_of _

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ScalarExtensionIntertwinesTheTwoRotationsOfTheBranch
section


/-! # A turn of the parameter is preserved by extension of constants -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}

theorem same {D : Type u} [CommRing D] {f g : Root C₀ d →+* D}
    (h : ∀ x, f (inc C₀ d x) = g (inc C₀ d x))
    (hx : f (radical d (z C₀)) = g (radical d (z C₀))) : f = g := by
  have e : f.comp (AdjoinRoot.mk (equation d (z C₀))) =
      g.comp (AdjoinRoot.mk (equation d (z C₀))) := Polynomial.ringHom_ext h hx
  apply RingHom.ext
  intro x
  exact AdjoinRoot.induction_on _ x (fun q ↦ DFunLike.congr_fun e q)

theorem expand_turn (b : C₀ →+* C₁) (ξ : C₀) (h : ξ ^ d = 1)
    (h' : b ξ ^ d = 1) (y : Root C₀ d) :
    turn (b ξ) h' (expand b d y) = expand b d (turn ξ h y) := by
  suffices he : (turn (b ξ) h').toRingHom.comp (expand b d) =
      (expand b d).comp (turn ξ h).toRingHom from DFunLike.congr_fun he y
  apply same
  · intro x
    change turn (b ξ) h' (expand b d (inc C₀ d x)) = expand b d (turn ξ h (inc C₀ d x))
    rw [expand_inc,inc,inc,AlgHom.commutes,AlgHom.commutes,expand_inc]
  · change turn (b ξ) h' (expand b d (radical d (z C₀))) =
      expand b d (turn ξ h (radical d (z C₀)))
    rw [expand_radical,turn_radical,turn_radical,map_mul,expand_radical,expand_inc,
      extend_scalar]

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ExtendingATurnOfTheParameterToAnAlgebraicClosure
section


/-! # The rotation on a geometric generic field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}

theorem extend_lift {K F E : Type u} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra.IsAlgebraic K F] [IsAlgClosed E] (j : K →+* E) :
    ∃ τ : F →+* E, ∀ x, τ (algebraMap K F x) = j x := by
  letI := j.toAlgebra
  let φ : F →ₐ[K] E := IsAlgClosed.lift
  exact ⟨φ.toRingHom,φ.commutes⟩

theorem extend_turn (ξ : C₀) (h : ξ ^ d = 1)
    [Fact (Irreducible (equation d (z C₀)))] :
    ∃ (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (i : Root C₀ d →+* F)
      (σ : F →+* F), ∀ x, σ (i x) = i (turn ξ h x) := by
  let K := Root C₀ d
  let F := AlgebraicClosure K
  let i := algebraMap K F
  obtain ⟨τ,hτ⟩ := extend_lift (F:=F) (i.comp (turn ξ h).toRingHom)
  exact ⟨F,inferInstance,inferInstance,i,τ,hτ⟩

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AnAlgebraicBranchOfTheIntegralCoverAtInfinity
section



/-! # One geometric branch before the choice of a local place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open OpenLine
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}
    {R G A : Type u} [CommRing R] [Group G] [CommRing A] {m p : ℕ}
    {U : Torsor R m p G} {a : G} {c : R →+* C₀}

/-- A branch of a finite cover, with the turn determined at the
geometric puncture. The field of constants does not depend on a pole. -/
structure Germ (U : Torsor R m p G) (c : R →+* C₀) (a : G) where
  d : ℕ
  pos : d ≠ 0
  ξ : C₀
  power : ξ ^ d = 1
  β : U.V →+* Root C₀ d
  fixed : ∀ x, β (algebraMap (Base R m p) U.V (ofPoly m p (C x))) =
    inc C₀ d (scalar C₀ (c x))
  reciprocal : inc C₀ d (z C₀) * β (algebraMap (Base R m p) U.V (ofPoly m p X)) = 1
  action : ∀ y, turn ξ power (β y) = β (U.r a y)

def Germ.extendCoefficients (D : Germ U c a) (b : C₀ →+* C₁) :
    Germ U (b.comp c) a where
  d := D.d
  pos := D.pos
  ξ := b D.ξ
  power := by rw [← map_pow,D.power,map_one]
  β := (expand b D.d).comp D.β
  fixed x := by
    rw [RingHom.comp_apply,D.fixed,expand_inc,extend_scalar]
    rfl
  reciprocal := by
    have h := congrArg (expand b D.d) D.reciprocal
    rw [map_mul,expand_inc,extend_z,map_one] at h
    exact h
  action y := by rw [RingHom.comp_apply,expand_turn,D.action]; rfl

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.PowerSubstitutionAndRotationInTheLaurentField
section



/-! # Rotation in the Laurent field fixes the substituted series -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open RootAction RootAction.Radical Finset
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 390000
variable {k : Type u} [Field k] {d : ℕ} [NeZero d]
def substitute (k : Type u) [Field k] (d : ℕ) [NeZero d] : Laurent k →+* Laurent k :=
  IsFractionRing.lift (g:=(algebraMap k⟦X⟧ (Laurent k)).comp (spreadHom k d))
    ((IsFractionRing.injective _ _).comp spread_inj)

theorem substitute_series (f : k⟦X⟧) :
    substitute k d (algebraMap k⟦X⟧ (Laurent k) f) =
    algebraMap k⟦X⟧ (Laurent k) (spreadHom k d f) :=
  IsFractionRing.lift_algebraMap _ _

theorem substitute_scalar (x : k) : substitute k d (scalar k x) = scalar k x := by
  unfold scalar
  rw [RingHom.comp_apply, substitute_series]
  exact congrArg _ (spread_C x)

theorem substitute_z : substitute k d (z k) = z k ^ d := by
  rw [z,substitute_series,spread_X,map_pow]

omit [NeZero d] in
theorem rotation_nonzero {ξ : k} (h : ξ ^ d = 1) (hd : d ≠ 0) : ξ ≠ 0 := by
  rintro rfl
  rw [zero_pow hd] at h
  exact zero_ne_one h

def rotate {ξ : k} (h : ξ ^ d = 1) : Laurent k →+* Laurent k :=
  IsFractionRing.lift (g:=(algebraMap k⟦X⟧ (Laurent k)).comp (PowerSeries.rescale ξ))
    ((IsFractionRing.injective _ _).comp
      (PowerSeries.rescale_injective (rotation_nonzero h (NeZero.ne d))))

theorem rotate_series {ξ : k} (h : ξ ^ d = 1) (f : k⟦X⟧) :
    rotate h (algebraMap k⟦X⟧ (Laurent k) f) =
    algebraMap k⟦X⟧ (Laurent k) (PowerSeries.rescale ξ f) :=
  IsFractionRing.lift_algebraMap _ _

theorem rotate_z {ξ : k} (h : ξ ^ d = 1) :
    rotate h (z k) = z k * scalar k ξ := by
  rw [z,rotate_series,PowerSeries.rescale_X,map_mul,mul_comm]
  rfl

theorem rotate_substitute {ξ : k} (h : ξ ^ d = 1) (f : Laurent k) :
    rotate h (substitute k d f) = substitute k d f := by
  obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective (A:=k⟦X⟧) f
  rw [map_div₀,map_div₀,substitute_series,substitute_series,rotate_series,rotate_series]
  exact congrArg₂ (· / ·) (congrArg _ (scaled_fixed h a)) (congrArg _ (scaled_fixed h b))
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.TheRootExtensionAsOneLaurentSeriesField
section


/-! # A Laurent parameter identifies the extension by a root of the old parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open RootAction RootAction.Radical Finset
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 390000
variable {k : Type u} [Field k] {d : ℕ} [NeZero d]
def laurentMap (k : Type u) [Field k] (d : ℕ) [NeZero d] : Root k d →+* Laurent k :=
  AdjoinRoot.lift (f:=equation d (z k)) (substitute k d) (z k) (by
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,substitute_z,sub_self])

theorem laurent_inc (a : Laurent k) :
    laurentMap k d (inc k d a) = substitute k d a :=
  AdjoinRoot.lift_of _

theorem laurent_root : laurentMap k d (radical d (z k)) = z k :=
  AdjoinRoot.lift_root _

theorem laurent_inj : Function.Injective (laurentMap k d) := by
  letI : Fact (Irreducible (equation d (z k))) := ⟨equation_irreducible k (NeZero.ne d)⟩
  exact (laurentMap k d).injective

theorem preimage_series (f : k⟦X⟧) :
    ∃ x, laurentMap k d x = algebraMap k⟦X⟧ (Laurent k) f := by
  let j := algebraMap k⟦X⟧ (Laurent k)
  refine ⟨∑ i ∈ range d, inc k d (j (part d i f)) * (radical d (z k))^i, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← by_residues d f, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,laurent_inc,map_pow,laurent_root,map_mul,map_pow]
  exact congrArg (· * (z k)^i) (substitute_series (d:=d) _)

theorem laurent_surj : Function.Surjective (laurentMap k d) := by
  letI : Fact (Irreducible (equation d (z k))) := ⟨equation_irreducible k (NeZero.ne d)⟩
  intro x
  obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective (A:=k⟦X⟧) x
  obtain ⟨u,hu⟩ := preimage_series (d:=d) a
  obtain ⟨v,hv⟩ := preimage_series (d:=d) b
  exact ⟨u/v, by rw [map_div₀,hu,hv]⟩

def laurentEquiv (k : Type u) [Field k] (d : ℕ) [NeZero d] : Root k d ≃+* Laurent k :=
  RingEquiv.ofBijective (laurentMap k d) ⟨laurent_inj,laurent_surj⟩
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.RotationInTheBranchCoordinateGivesTheRootAction
section


/-! # Transporting Laurent rotations through the field isomorphism -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open RootAction RootAction.Radical Finset
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 390000
variable {k : Type u} [Field k] {d : ℕ} [NeZero d]
theorem transport_turn {ξ : k} (h : ξ ^ d = 1) (x : Root k d) :
    laurentMap k d (turn ξ h x) = rotate h (laurentMap k d x) := by
  let m := AdjoinRoot.mk (equation d (z k))
  have same : ((laurentMap k d).comp (turn ξ h).toRingHom).comp m =
      ((rotate h).comp (laurentMap k d)).comp m := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change laurentMap k d (turn ξ h (inc k d a)) =
        rotate h (laurentMap k d (inc k d a))
      rw [show turn ξ h (inc k d a) = inc k d a from (turn ξ h).commutes a,
        laurent_inc,rotate_substitute]
    · change laurentMap k d (turn ξ h (radical d (z k))) =
        rotate h (laurentMap k d (radical d (z k)))
      rw [turn_radical,map_mul,laurent_root,laurent_inc,substitute_scalar,rotate_z]
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  exact DFunLike.congr_fun same f

theorem recover_turn {ξ : k} (h : ξ ^ d = 1) (x : Laurent k) :
    (laurentEquiv k d).symm (rotate h x) = turn ξ h ((laurentEquiv k d).symm x) := by
  apply (laurentEquiv k d).injective
  rw [RingEquiv.apply_symm_apply]
  exact ((transport_turn h _).trans
    (congrArg (rotate h) ((laurentEquiv k d).apply_symm_apply x))).symm

theorem recover_scalar (a : k) :
    (laurentEquiv k d).symm (scalar k a) = inc k d (scalar k a) :=
  (laurentEquiv k d).symm_apply_eq.mpr
    ((laurent_inc (d:=d) (scalar k a)).trans (substitute_scalar a)).symm

theorem recover_parameter :
    (laurentEquiv k d).symm (z k ^ d) = inc k d (z k) :=
  (laurentEquiv k d).symm_apply_eq.mpr
    ((laurent_inc (d:=d) (z k)).trans substitute_z).symm
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.EveryAutomorphismOfTheRamifiedLaurentExtensionIsARotation
section


/-! # Automorphisms of the Laurent extension over its field of definition -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open RootAction RootAction.Radical Finset
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 390000
variable {k : Type u} [Field k] {d : ℕ} [NeZero d]
theorem ratio_root {η : k} (hu : IsPrimitiveRoot η d) (σ : Laurent k →+* Laurent k)
    (hσ : ∀ x, σ (substitute k d x) = substitute k d x) :
    ∃ ξ : k, ξ ^ d = 1 ∧ σ (z k) = z k * scalar k ξ := by
  have h : (σ (z k) / z k) ^ d = 1 := by
    rw [div_pow,← map_pow,← substitute_z,hσ,div_self]
    exact (map_ne_zero_iff _ (substitute k d).injective).mpr (z_ne k)
  obtain ⟨i,-,hi⟩ := (hu.map_of_injective (scalar k).injective).eq_pow_of_pow_eq_one h
  refine ⟨η^i,?_,?_⟩
  · rw [← pow_mul,mul_comm,pow_mul,hu.pow_eq_one,one_pow]
  · rw [map_pow,mul_comm]
    exact (div_eq_iff (z_ne k)).mp hi.symm

theorem rotation_of_action {η : k} (hu : IsPrimitiveRoot η d) (σ : Laurent k →+* Laurent k)
    (hσ : ∀ x, σ (substitute k d x) = substitute k d x) :
    ∃ (ξ : k) (h : ξ ^ d = 1), σ = Branch.rotate h := by
  obtain ⟨ξ,h,hz⟩ := ratio_root hu σ hσ
  refine ⟨ξ,h,?_⟩
  let f := (laurentMap k d).comp (AdjoinRoot.mk (equation d (z k)))
  have he : σ.comp f = (Branch.rotate h).comp f := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change σ (laurentMap k d (inc k d a)) = Branch.rotate h (laurentMap k d (inc k d a))
      rw [laurent_inc,hσ,rotate_substitute]
    · change σ (laurentMap k d (radical d (z k))) = Branch.rotate h
        (laurentMap k d (radical d (z k)))
      rw [laurent_root,hz,rotate_z]
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := laurent_surj (d:=d) y
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  exact DFunLike.congr_fun he p
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.FixingTheBaseParameterFixesTheWholeLaurentSubfield
section


/-! # The action on the parameter determines the action on the Laurent base -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open RootAction RootAction.Radical Finset
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 390000
variable {k : Type u} [Field k] {d : ℕ} [NeZero d]
open PowerSeries
theorem fixes_spread (s : k⟦X⟧ ≃+* k⟦X⟧)
    (hc : ∀ a, s (C k a) = C k a) (hx : s (X^d) = X^d) (f : k⟦X⟧) :
    s (spreadHom k d f) = spreadHom k d f := by
  have hc' (a : k) : spreadHom k d (C k a) = C k a := spread_C a
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rw [eq_shift_mul_X_add_const f,map_add,map_mul,spread_X,hc',map_add,map_mul,hx,hc,
      map_add,map_add,coeff_mul_X_pow',coeff_mul_X_pow']
    split_ifs with hn
    · rw [ih (n-d) (Nat.sub_lt (lt_of_lt_of_le (NeZero.pos d) hn) (NeZero.pos d))]
    · rfl

def onFractions (s : k⟦X⟧ ≃+* k⟦X⟧) : Laurent k ≃+* Laurent k :=
  IsFractionRing.ringEquivOfRingEquiv s

theorem fixes_substitute (s : k⟦X⟧ ≃+* k⟦X⟧)
    (hc : ∀ a, s (C k a) = C k a) (hx : s (X^d) = X^d) (f : Laurent k) :
    onFractions s (substitute k d f) = substitute k d f := by
  obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective (A:=k⟦X⟧) f
  unfold onFractions
  rw [map_div₀,map_div₀,substitute_series,substitute_series,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    fixes_spread s hc hx,fixes_spread s hc hx]

omit [NeZero d] in
theorem fixes_parameter_from_inverse (s : k⟦X⟧ ≃+* k⟦X⟧) {t : Laurent k}
    (hp : z k ^ d * t = 1) (ht : onFractions s t = t) :
    s (X ^ d) = (X : k⟦X⟧) ^ d := by
  have hn : t ≠ 0 := by
    intro h
    rw [h,mul_zero] at hp
    exact zero_ne_one hp
  apply IsFractionRing.injective k⟦X⟧ (Laurent k)
  apply mul_right_cancel₀ hn
  have hv (a : k⟦X⟧) : algebraMap k⟦X⟧ (Laurent k) (s a) =
      onFractions s (algebraMap _ _ a) :=
    (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).symm
  rw [hv,map_pow]
  change onFractions s (z k ^ d) * t = z k ^ d * t
  conv_lhs => rhs; rw [← ht]
  rw [← map_mul,hp,map_one]
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.TheActionOnLocalFractionsAfterChangingTheUniformizer
section




/-! # The action on the Laurent field after a formal change of uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 410000
variable {k : Type u} [Field k]
def reparam (b : k⟦X⟧ˣ) (s : k⟦X⟧ ≃+* k⟦X⟧) : k⟦X⟧ ≃+* k⟦X⟧ :=
  ((changeParameter b).trans s).trans (changeParameter b).symm

theorem reparam_constants (b : k⟦X⟧ˣ) (s : k⟦X⟧ ≃+* k⟦X⟧)
    (hc : ∀ x, s (C k x) = C k x) (x : k) : reparam b s (C k x) = C k x := by
  change (changeParameter b).symm (s (changeParameter b (C k x))) = _
  rw [changeParameter_C,hc]
  exact (changeParameter b).symm_apply_eq.mpr (changeParameter_C b x).symm

theorem extend_change (b : k⟦X⟧ˣ) (s : k⟦X⟧ ≃+* k⟦X⟧) (y : Laurent k) :
    onFractions (reparam b s) ((onFractions (changeParameter b)).symm y) =
      (onFractions (changeParameter b)).symm (onFractions s y) := by
  have he (x : k⟦X⟧) (e : k⟦X⟧ ≃+* k⟦X⟧) :
      onFractions e (algebraMap k⟦X⟧ (Laurent k) x) = algebraMap _ _ (e x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e x
  have hi (x : k⟦X⟧) : (onFractions (changeParameter b)).symm
      (algebraMap k⟦X⟧ (Laurent k) x) = algebraMap _ _ ((changeParameter b).symm x) := by
    apply (onFractions (changeParameter b)).injective
    rw [RingEquiv.apply_symm_apply,he,RingEquiv.apply_symm_apply]
  have hs (x : k⟦X⟧) : reparam b s ((changeParameter b).symm x) =
      (changeParameter b).symm (s x) := by
    change (changeParameter b).symm (s (changeParameter b _)) = _
    rw [RingEquiv.apply_symm_apply]
  obtain ⟨a,c,-,rfl⟩ := IsFractionRing.div_surjective (A:=k⟦X⟧) y
  simp only [map_div₀,hi,he,hs]

theorem fractions_constant (b : k⟦X⟧ˣ) (x : k) :
    (onFractions (changeParameter b)).symm (scalar k x) = scalar k x := by
  apply (onFractions (changeParameter b)).injective
  rw [RingEquiv.apply_symm_apply,scalar,RingHom.comp_apply,onFractions,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,changeParameter_C]

theorem inverse_parameter [IsAlgClosed k] [CharZero k] {t : Laurent k}
    (f : k⟦X⟧) (hf : algebraMap k⟦X⟧ (Laurent k) f * t = 1)
    (h₀ : constantCoeff k f = 0) :
    ∃ (d : ℕ) (_ : NeZero d) (b : k⟦X⟧ˣ),
      z k ^ d * (onFractions (changeParameter b)).symm t = 1 := by
  have hn : f ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul] at hf
    exact zero_ne_one hf
  obtain ⟨d,hd,b,hb⟩ := flatten f hn h₀
  refine ⟨d,hd,b,?_⟩
  apply (onFractions (changeParameter b)).injective
  rw [map_mul,map_pow,RingEquiv.apply_symm_apply,map_one,z,onFractions,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,changeParameter_X,← map_pow,hb,hf]
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.TransportOfADeckTransformationThroughLocalExpansion
section




/-! # Transport of a deck transformation through Laurent expansion -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries IsLocalRing IsDiscreteValuationRing
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 410000
variable {k A : Type u} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
namespace RationalPoint
variable (P : RationalPoint k A)
def unitSeries (u : Aˣ) : k⟦X⟧ˣ :=
  Units.map P.taylor.toMonoidHom u

theorem moved_step (s : A ≃+* A) (hs : ∀ a, s (P.c a) = P.c a)
    {u : Aˣ} (hu : s P.t = u.val * P.t) (x : A) :
    P.taylor (s x) =
      P.taylor (s (P.tail x)) * ((P.unitSeries u).val * X) + C k (P.value x) := by
  conv_lhs => rw [P.step x,map_add,hs,map_mul,hu,map_add,P.taylor_c,
      map_mul,map_mul,P.taylor_t,add_comm,mul_comm]
  rfl

theorem taylor_step (x : A) :
    P.taylor x = P.taylor (P.tail x) * X + C k (P.value x) :=
  P.expansion_step x

theorem move_expansion (s : A ≃+* A) (hs : ∀ a, s (P.c a) = P.c a)
    {u : Aˣ} (hu : s P.t = u.val * P.t) (x : A) :
    changeParameter (P.unitSeries u) (P.taylor x) = P.taylor (s x) := by
  ext n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    conv_lhs => rw [P.taylor_step x,map_add,map_mul,changeParameter_X,changeParameter_C]
    conv_rhs => rw [P.moved_step s hs hu x]
    rw [map_add,map_add,coeff_mul,coeff_mul]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro ij h
    by_cases hj : ij.2 = 0
    · rw [hj,coeff_zero_eq_constantCoeff]
      simp
    · have hm := Finset.mem_antidiagonal.mp h
      rw [ih ij.1 (by omega)]

def expansion : FractionRing A →+* Laurent k :=
  IsFractionRing.lift (g := (algebraMap k⟦X⟧ (Laurent k)).comp P.taylor)
    ((IsFractionRing.injective _ _).comp P.taylor_injective)

theorem expansion_base (x : A) :
    P.expansion (algebraMap A (FractionRing A) x) =
      algebraMap k⟦X⟧ (Laurent k) (P.taylor x) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap k⟦X⟧ (Laurent k)).comp P.taylor)
    ((IsFractionRing.injective _ _).comp P.taylor_injective) x

theorem expansion_c (x : k) :
    P.expansion (algebraMap A (FractionRing A) (P.c x)) = scalar k x := by
  rw [P.expansion_base,P.taylor_c]
  rfl

theorem moved_field (s : A ≃+* A) (hs : ∀ a, s (P.c a) = P.c a)
    {u : Aˣ} (hu : s P.t = u.val * P.t) (x : FractionRing A) :
    P.expansion (IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing A)
      (L:=FractionRing A) s x) =
        onFractions (changeParameter (P.unitSeries u)) (P.expansion x) := by
  obtain ⟨a,t,-,rfl⟩ := IsFractionRing.div_surjective (A:=A) x
  simp only [map_div₀,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    expansion_base,onFractions,move_expansion P s hs hu]
end RationalPoint

end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.MappingThePuncturedSeriesRingToTheLaurentFieldOfACoefficientExtension
section



/-! # The punctured series ring in a Laurent series field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open OpenLine
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}
    {R G A : Type u} [CommRing R] [Group G] [CommRing A] {m p : ℕ}
    {U : Torsor R m p G} {a : G} {c : R →+* C₀}

theorem toLaurent (b : A →+* C₀) :
    ∃ f : Punctured A →+* Laurent C₀,
      f (parameter A (Punctured A)) = z C₀ ∧
      ∀ a, f (algebraMap A⟦X⟧ (Punctured A) (PowerSeries.C A a)) =
        scalar C₀ (b a) := by
  let g := (algebraMap C₀⟦X⟧ (Laurent C₀)).comp (PowerSeries.map b)
  have hx : g PowerSeries.X = z C₀ := by simp [g,z]
  have hu : IsUnit (g PowerSeries.X) := hx.symm ▸ isUnit_iff_ne_zero.mpr (z_ne C₀)
  let f : Punctured A →+* Laurent C₀ := IsLocalization.Away.lift _ hu
  have h (x : A⟦X⟧) : f (algebraMap _ _ x) = g x := IsLocalization.Away.lift_eq _ hu _
  refine ⟨f,(h _).trans hx,fun a ↦ ?_⟩
  rw [h]
  simp [g,scalar]

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
