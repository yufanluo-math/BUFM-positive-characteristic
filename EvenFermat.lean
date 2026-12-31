import Thm13Six
import PencilJSplit




/-! # Local arithmetic of the even pencil at its Fermat fibre

The base field contains the trace of a primitive root. Compare the
actions after passing to the quadratic field that contains the root
itself. For the auxiliary prime the decomposition group and its
arithmetic Frobenius lift without changing the residue degree.
-/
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

variable {N : Type u} [Field N]
variable {J B : Type u} [Fintype J] [Field B]
    {m : ℕ} [NeZero m] {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hp : ¬p ∣ m) (Y : Lattice N J m)

include hp hξ in
theorem order_unit : IsUnit (Fintype.card (J → rootsOfUnity m N) : ℤ_[p]) := by
  rw [Fintype.card_fun,(anchor_primitive hξ).card_rootsOfUnity',Nat.cast_pow]
  apply IsUnit.pow
  by_contra h
  have h₀ := mem_nonunits_iff.mpr h
  rw [← IsLocalRing.mem_maximalIdeal,← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast,
    CharP.cast_eq_zero_iff _ p] at h₀
  exact hp h₀

theorem from_reductions (ρ₀ : rootsOfUnity m N ≃* rootsOfUnity m B) (q : ℕ)
    (A : Matrix Y.W Y.W ℤ_[p])
    (he : ∀ a : ℕ, 0 < a → (PadicInt.toZModPow a).mapMatrix A =
      Fermat.fermatEnd Y (Fermat.reduced_unit hξ _ hp a) ρ₀ q) :
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A =
      Fermat.fermatEnd Y (unit_card p _) ρ₀ q := by
  have hG := order_unit (J:=J) hξ hp
  have hi : A = Fermat.fermatEnd Y hG ρ₀ q := by
    apply Matrix.ext
    intro i j
    apply PadicInt.ext_of_toZModPow.mp
    intro a
    rcases Nat.eq_zero_or_pos a with h|h
    · subst a
      haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    have ht := he a h
    rw [← Fermat.fermatEnd_map Y hG ρ₀ _ (PadicInt.toZModPow a)] at ht
    exact congrArg (fun X => X i j) ht
  rw [hi,Fermat.fermatEnd_map Y hG ρ₀ (unit_card p _) (algebraMap ℤ_[p] ℚ_[p])]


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

variable {N : Type u} [Field N] [NumberField N] {m : ℕ} [Fact m.Prime]
    [Algebra K N] (Q : FieldView K N) (hr : RealBase K) (hn : Nonreal N)
    (d : finrank K N = 2) {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hm : 2 < m) (hcnd : General.Indices.conductor m)
    (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
    (Y : Central.EvenMarking m K)
    (o : Odd (m-3+1)) (ht : RootTrace m K)
    (hp : ¬p ∣ m)
    (Z : PencilCheck.Levels Y.reversal.L.j Y.U p)

    (h : Fermat.evenExplicit O Y (Z.cover.betti O o) o ht)

include h hξ hr hn d hm hcnd in
theorem even_over (a : ℕ) (ha : 0 < a) :
    ∃ r : GK K →* Matrix Y.W Y.W (ZMod (p^a)), Realizes O Y Y.reversal.L.j o (Z a ha) r ∧
      General.Prescribed Y.projective
        ((std.symm.toRingHom.comp Y.j).comp Q.subfield.toRingHom).toRatAlgHom
        (Fermat.reduced_unit ht.choose_spec.1 _ hp a) (r.comp Q.emb) := by
  let j₀ := std.symm.toRingHom.comp Y.j
  let θ := (j₀.comp Q.subfield.toRingHom).toRatAlgHom
  obtain ⟨r,hl,hc,he⟩ := origin_real (PositiveBG.Orientation.unit_primitive hξ)
    (hξ.map_of_injective Q.subfield.injective)
    (MirrorArithmetic.count_slots m) θ (Fermat.reduced_unit ht.choose_spec.1 _ hp a)
    O Y Q Y.reversal.L.j hr hn d rfl hm hcnd (all_chebotarev N) (actual_ray N _)
  refine ⟨r,realizes_follows O Y Y.reversal.L.j hr o _ _ (atMostTwo.of_trace ht) hl hc (h a ha).1 ?_,he⟩
  intro z hu hv hg v
  obtain ⟨w,hw,hb,hq,hφ⟩ := fix_lift Q hr hn d hξ hm z hg
  have hm' := he w (awayAbove hb hv) (away_pow (awayAbove hb hu) a)
    (lifted_red Q hw) _ (compatible_above Q hw ht.choose_spec.1 j₀ hv)
  rw [MonoidHom.comp_apply,hφ,hq] at hm'
  exact ((h a ha).2 hp z hu hv hg v).trans (congrArg (fun X => X *ᵥ v) hm').symm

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

variable {M N L J : Type u} [Fintype J] [Field M] [Field N] [Field L] [NumberField N]
  {m : ℕ} [NeZero m] {ξ : N} (hξ : IsPrimitiveRoot ξ m)
  (Y : ProjectiveBetti.Lattice M J m) (f : N →+* M)
  (r : GK N →* Matrix Y.W Y.W ℚ_[p])
attribute [local instance] PositiveBG.CharacterPair.atResidue

def goodAfter : Prop :=
  ∀ z : Primes.Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N m,
    haveI := res_max z.v
    r z.φ⁻¹ = Fermat.fermatEnd Y (unit_card p _)
      (matchRoots (PositiveBG.Orientation.tag_primitive hξ hv)
        (anchor_primitive (hξ.map_of_injective f.injective))).symm
      (Primes.norm z.v)

section

variable {N : Type u} [Field N] [NumberField N] {m : ℕ} [Fact m.Prime]
    [Algebra K N] (Q : FieldView K N) (hr : RealBase K) (hn : Nonreal N)
    (d : finrank K N = 2) {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hm : 2 < m) (hcnd : General.Indices.conductor m)
    (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
    (Y : Central.EvenMarking m K)
    (o : Odd (m-3+1)) (ht : RootTrace m K)
    (hp : ¬p ∣ m)
    (Z : PencilCheck.Levels Y.reversal.L.j Y.U p)

    (h : Fermat.evenExplicit O Y (Z.cover.betti O o) o ht)

include h hr hn d hm hcnd hp in
theorem start_after (c : (BettiCovers.levels (Z.cover.betti O o) o).Tower) :
    goodAfter hξ Y.projective Q.subfield.toRingHom
      (rationalize (c.stalk (HodgeColumn.startPath Q m))) := by
  intro z hu hv
  haveI := res_max z.v
  apply from_reductions ht.choose_spec.1 hp
  intro a ha
  obtain ⟨r,hr,he⟩ := even_over Q hr hn d hξ hm hcnd O Y o ht hp Z h a ha
  let f := algebraMap (residueAt z.v) (AlgebraicClosure (residueAt z.v))
  let j₀ := std.symm.toRingHom.comp Y.j
  let θ := (j₀.comp Q.subfield.toRingHom).toRatAlgHom
  have hh := he z hv (away_pow hu a) f _ (General.compatible_matching (General.point z.v) f j₀ θ
    (integral_primitive hξ) (hξ.map_of_injective Q.subfield.injective)
    (PositiveBG.Orientation.tag_primitive hξ hv) rfl (not_mem z.v hv) rfl)
  apply Matrix.ext_of_mulVec_single
  intro i
  exact ((c.agrees (HodgeColumn.startPath Q m) z.φ⁻¹ a ha (Pi.single i 1)).symm.trans
    ((HodgeColumn.origin_action Q _ _ _).trans ((hr _ _).trans
      (congrArg (fun X => X *ᵥ Pi.single i 1) hh))))
end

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

variable {M N L J : Type u} [Fintype J] [Field M] [Field N] [Field L] [NumberField N]
  {m : ℕ} [NeZero m] {ξ : N} (hξ : IsPrimitiveRoot ξ m)
  (Y : ProjectiveBetti.Lattice M J m) (f : N →+* M)
  (r : GK N →* Matrix Y.W Y.W ℚ_[p])
attribute [local instance] PositiveBG.CharacterPair.atResidue

variable (β : ℚ_[p] →+* L) (j : M →+* L) (hs : m ∣ p-1)
    [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j (f a)) = τ a)
    (ho : Odd m) (hc : Fintype.card J = m)
include hσ in
theorem coeff_tower (t : Characters J m) (f : (J → rootsOfUnity m M) → ℤ) :
    coeff (algebraMap ℤ_[p] E) (coefficient f (label_p β j hs t)) =
      Fourier.coeff (fun g => (f g : E)) (Diamond.value (label (σ.comp j) t.val)) /
        (Fintype.card (J → rootsOfUnity m M) : E) := by
  rw [coefficient,map_div₀,map_natCast,Fourier.coeff,Fourier.coeff,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [map_mul,map_intCast,← hσ,send_label]
  rfl

include ho hc in
theorem jac_tower {B : Type u} [Field B] [IsAlgClosed B] (w : PrimeOf N)
    (f : General.kappa w →+* B) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (hw : General.Regular m (General.red w))
    (ha : General.Compatible w f (σ.comp j) ρ τ) (t : Characters J m) :
    (ideal_jac τ t.prop.2 (primeIdeal (primeOf w))).val =
      Fourier.coeff (fun g => (Fermat.middle (Primes.norm (primeOf w)) (Fermat.change J ρ g) : E))
        (Diamond.value (label (σ.comp j) t.val)) / Fintype.card (J → rootsOfUnity m M) := by
  have hg : (Fintype.card (J → rootsOfUnity m M) : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq : (Fintype.card (General.kappa w) : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [General.jac_spec τ t.prop.2 hw,General.prime_norm,div_eq_div_iff hq hg]
  rw [mul_comm,← General.gauss_number w f (σ.comp j) ρ τ hw ha ho hc t,mul_comm]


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

variable {M N L J : Type u} [Fintype J] [Field M] [Field N] [Field L] [NumberField N]
  {m : ℕ} [NeZero m] {ξ : N} (hξ : IsPrimitiveRoot ξ m)
  (Y : ProjectiveBetti.Lattice M J m) (f : N →+* M)
  (r : GK N →* Matrix Y.W Y.W ℚ_[p])
attribute [local instance] PositiveBG.CharacterPair.atResidue

variable (β : ℚ_[p] →+* L) (j : M →+* L) (hs : m ∣ p-1)
    [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j (f a)) = τ a)
    (ho : Odd m) (hc : Fintype.card J = m)

include hσ hτ ho hc in
theorem after_samples
    (T : Fourier.Table (Fourier.act ℚ_[p] (pull Y.action)) (label_p (J:=J) β j hs))
    (hr : goodAfter hξ Y f r) :
    samples T r (fun t => ideal_jac τ t.prop.2) (bad N p m) := by
  intro z hv
  have hu : z.v ∉ atPrime N p := fun h => hv (.inl h)
  have hw : z.v ∉ atPrime N m := fun h => hv (.inr h)
  haveI := res_max z.v
  let ρ := (matchRoots (PositiveBG.Orientation.tag_primitive hξ hw)
    (anchor_primitive (hξ.map_of_injective f.injective))).symm
  let t₀ := fun g => Fermat.middle (Primes.norm z.v) (Fermat.change J ρ g)
  refine ⟨fun t => coefficient t₀ (label_p β j hs t),?_,?_⟩
  · rw [hr z hu hw]
    exact recovered T _ t₀
  · intro t
    rw [coeff_tower β j hs σ hσ]
    let g := algebraMap (residueAt z.v) (AlgebraicClosure (residueAt z.v))
    have hw₀ := regular_point z.v hw (integral_primitive hξ)
    have ha := General.compatible_matching (General.point z.v) g (σ.comp j) τ
      (integral_primitive hξ) (hξ.map_of_injective f.injective)
      (PositiveBG.Orientation.tag_primitive hξ hw) rfl hw₀.nonzero (hτ _)
    exact jac_tower j τ σ ho hc (General.point z.v) g ρ hw₀ ha t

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

open Hodge.TateFixed DirectArtin.AlgebraicUnits
variable [Algebra ℤ_[p] E] (P : AdicPlace p E)
    {v : PointAt K p} (y : Position v)
    (σ : A p →+* E) (hσ : ∀ a, σ (algebraMap ℚ_[p] (A p) a) = coeff (algebraMap ℤ_[p] E) a)

include hσ in
theorem σ_integral (a : D v.v) : IsIntegral ℤ_[p] (σ (y.i.e a.val)) := by
  refine IsIntegral.map_of_comp_eq (RingHom.id ℤ_[p]) σ ?_ ((y.i.integral _).mp a.prop)
  apply RingHom.ext
  intro x
  change algebraMap ℤ_[p] E x = σ (algebraMap ℤ_[p] (A p) x)
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (A p),hσ,coeff_integer]

def onChart (hσ : ∀ a, σ (algebraMap ℚ_[p] (A p) a) = coeff (algebraMap ℤ_[p] E) a) :
    D v.v →+* integralClosure ℤ_[p] E :=
  (σ.comp (y.i.e.toRingHom.comp (D v.v).val.toRingHom)).codRestrict _
    (σ_integral y σ hσ)

include hσ in
theorem chart_maximal :
    P.P.comap (onChart y σ hσ) = IsLocalRing.maximalIdeal (D v.v) := by
  haveI := P.prime
  apply IsLocalRing.eq_maximalIdeal
  apply Ideal.IsPrime.isMaximal (Ideal.comap_isPrime _ P.P)
  intro h
  have he : (p : D v.v) ∈ P.P.comap (onChart y σ hσ) := by
    rw [Ideal.mem_comap,map_natCast]
    exact P.above
  rw [h,Ideal.mem_bot] at he
  exact (Nat.cast_ne_zero.mpr (NeZero.ne p)) he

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

open Hodge.TateFixed DirectArtin.AlgebraicUnits
variable [Algebra ℤ_[p] E] (P : AdicPlace p E)
    {v : PointAt K p} (y : Position v)
    (σ : A p →+* E) (hσ : ∀ a, σ (algebraMap ℚ_[p] (A p) a) = coeff (algebraMap ℤ_[p] E) a)

include hσ in
theorem chart_prime :
    (P.atField (σ.comp y.globalMap)).val = v.w := by
  apply Ideal.ext
  intro x
  rw [← y.C.place,← chart_maximal P y σ hσ]
  exact Iff.rfl

variable {B : Type u} [Field B] [NumberField B] [Algebra K B] (V : FieldView K B)

include hσ in
theorem chart_above {w : Primes.Frobenius B} (hw : w.w = V.transfer v.w) :
    P.atField ((σ.comp y.globalMap).comp V.subfield.toRingHom) = w.v := by
  apply Subtype.ext
  apply Ideal.ext
  intro x
  rw [w.frob.1.2 x,hw]
  let b : AInt B := (RingOfIntegers.mapRingHom (algebraMap B (AlgebraicClosure B))) x
  have hh : (∃ y ∈ V.transfer v.w, y.val = algebraMap B (AlgebraicClosure B) x.val) ↔
      b ∈ V.transfer v.w :=
    ⟨by rintro ⟨z,hz,h⟩;exact (show z = b from Subtype.ext h) ▸ hz,
      fun h => ⟨b,h,rfl⟩⟩
  rw [hh,FieldView.transfer,Ideal.mem_comap,← chart_prime P y σ hσ]
  exact Iff.rfl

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

open Hodge.TateFixed
variable {N : Type u} [Field N] [NumberField N] {m : ℕ} [NeZero m]
    [Algebra K N] (Q : FieldView K N) (hr : RealBase K) (hn : Nonreal N)
    (d : finrank K N = 2) {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hm : 2 < m) (hs : m ∣ p-1)
    {z : Primes.Frobenius K} (hv : Primes.below z.v = p)

include hs hv in
theorem split_at_decomp (g : decomp z.w) : fixesRoots m g.val := by
  let y := position (localPoint z hv)
  intro x hx
  have hx' : y.globalMap x ≠ 0 := by
    intro e
    have h := congrArg y.globalMap hx
    rw [map_pow,e,zero_pow (NeZero.ne m),map_one] at h
    exact zero_ne_one h
  let b := (algebraMap ℚ_[p] (A p)).comp (down.{0} p).toRingHom
  obtain ⟨a,ha⟩ := Section.scalar_of_finite b hs (Units.mk0 _ hx')
    (Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_mk0,← map_pow,hx,map_one,Units.val_one]))
  apply y.globalMap.injective
  rw [← y.onGlobal g x]
  change y.lift g (y.globalMap x) = y.globalMap x
  change algebraMap ℚ_[p] (A p) (down p a.val) = y.globalMap x at ha
  rw [←ha]
  exact (y.lift g).commutes _

include hr hn d hξ hm in
theorem lifts_of_fixed (g : GK K) (hf : fixesRoots m g) : g ∈ Q.emb.range := by
  rw [← quadraticSign_ker Q d]
  by_contra h
  let t : rootsOfUnity m N :=
    ⟨Units.mk0 ξ (hξ.ne_zero (NeZero.ne _)),Units.ext hξ.pow_eq_one⟩
  have hy := invert_root Q hr hn d (g:=g) h t
  change actOn g (Q.subfield ξ) = Q.subfield (t.val⁻¹).val at hy
  rw [hf (Q.subfield ξ) (hξ.map_of_injective Q.subfield.injective).pow_eq_one] at hy
  have hi : ξ = ξ⁻¹ := (Q.subfield.injective hy).trans (Units.val_inv_eq_inv_val t.val)
  have h₂ : ξ^2 = 1 := by
    rw [sq]
    exact (congrArg (ξ * ·) hi).trans (mul_inv_cancel₀ (hξ.ne_zero (NeZero.ne _)))
  exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) (hξ.dvd_of_pow_eq_one 2 h₂))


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

open Hodge.TateFixed
variable {N : Type u} [Field N] [NumberField N] {m : ℕ} [NeZero m]
    [Algebra K N] (Q : FieldView K N) (hr : RealBase K) (hn : Nonreal N)
    (d : finrank K N = 2) {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hm : 2 < m) (hs : m ∣ p-1)
    {z : Primes.Frobenius K} (hv : Primes.below z.v = p)

include hr hn d hξ hm hs hv in
theorem lifted_decomp :
    ∃ (w : Primes.Frobenius N) (D : decomp z.w →* decomp w.w),
      w.w = Q.transfer z.w ∧ Reduction.below K w.v = z.v ∧ Primes.norm w.v = Primes.norm z.v ∧
      (∀ g, Q.emb (D g).val = g.val) ∧
      Continuous D ∧ D ⟨z.φ,frob_decomp z.frob⟩ = ⟨w.φ,frob_decomp w.frob⟩ := by
  obtain ⟨w,hw,hb,hq,hφ⟩ := General.fix_lift Q hr hn d hξ hm z
    (split_at_decomp hs hv ⟨z.φ⁻¹,(decomp z.w).inv_mem (frob_decomp z.frob)⟩)
  have hl (g : decomp z.w) : ∃ u : decomp w.w, Q.emb u.val = g.val := by
    obtain ⟨u,hu⟩ := lifts_of_fixed Q hr hn d hξ hm g.val (split_at_decomp hs hv g)
    exact ⟨⟨u,by rw [hw,← Q.stabilizes,hu];exact g.prop⟩,hu⟩
  choose f he using hl
  let D : decomp z.w →* decomp w.w :=
    { toFun := f
      map_one' := Subtype.ext (Q.injective ((he 1).trans Q.emb.map_one.symm))
      map_mul' := fun g h => Subtype.ext (Q.injective (by
        rw [he,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,he,he])) }
  refine ⟨w,D,hw,hb,hq,he,?_,?_⟩
  · apply Continuous.subtype_mk
    apply Q.open_embedding.isEmbedding.continuous_iff.mpr
    exact (show Q.emb ∘ (fun g => (f g).val) = Subtype.val from funext he).symm ▸ continuous_subtype_val
  apply Subtype.ext
  apply Q.injective
  rw [map_inv,_root_.inv_inj] at hφ
  exact (he _).trans hφ.symm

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

open Hodge.TateFixed
variable {N : Type u} [Field N] [NumberField N] {m : ℕ} [NeZero m]
    [Algebra K N] (Q : FieldView K N) (hr : RealBase K) (hn : Nonreal N)
    (d : finrank K N = 2) {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hm : 2 < m) (hs : m ∣ p-1)
    {z : Primes.Frobenius K} (hv : Primes.below z.v = p)

variable {L B : Type u} [Field L] [Field B] [NumberField L] [NumberField B]
    [Algebra K L] [Algebra L B] (W : FieldView K L) (D : FieldView L B)
    {ζ : B} (hζ : IsPrimitiveRoot ζ m)

include W in
theorem trace_above (ht : RootTrace m K) : RootTrace m L := by
  obtain ⟨z,hz,a,e⟩ := ht
  refine ⟨W.e z,hz.map_of_injective W.e.injective,algebraMap K L a,?_⟩
  rw [← IsScalarTower.algebraMap_apply,← W.e.commutes,e,map_add,map_inv₀]

include hζ in
theorem upper_fixed (g : GK B) : fixesRoots m (W.emb (D.emb g)) := by
  intro x hx
  apply W.e.injective
  apply D.e.injective
  rw [W.compat,D.compat]
  obtain ⟨k,_,hk⟩ := (hζ.map_of_injective (algebraMap B (AlgebraicClosure B)).injective).eq_pow_of_pow_eq_one
    (show D.e (W.e x) ^ m = 1 by rw [← map_pow,← map_pow,hx,map_one,map_one])
  rw [← hk,map_pow]
  exact congrArg (· ^ k) (g.commutes ζ)

include hζ hr hn d hξ hm in
theorem fits_after :
    ∃ _ : Algebra N B, FieldView.Rigidity.Constants Q W D := by
  let F := D.e.toRingHom.comp (W.e.toRingHom.comp Q.subfield.toRingHom)
  have ht (x : N) : F x ∈ (⊥ : IntermediateField B (AlgebraicClosure B)) := by
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    intro g _
    change actOn g (D.e (W.e (Q.subfield x))) = D.e (W.e (Q.subfield x))
    rw [← D.compat,← W.compat]
    obtain ⟨u,hu⟩ := lifts_of_fixed Q hr hn d hξ hm _ (upper_fixed W D hζ g)
    rw [←hu]
    apply congrArg D.e
    apply congrArg W.e
    apply Q.e.injective
    rw [Q.compat]
    change actOn u (Q.e (Q.e.symm (algebraMap N (AlgebraicClosure N) x))) =
      Q.e (Q.e.symm (algebraMap N (AlgebraicClosure N) x))
    rw [AlgEquiv.apply_symm_apply,(actOn u).commutes]
  let G := algebraMap B (AlgebraicClosure B)
  let e := RingEquiv.ofBijective G.rangeRestrict
    ⟨fun _ _ h => G.injective (congrArg Subtype.val h),G.rangeRestrict_surjective⟩
  let f := F.codRestrict G.range (fun x => IntermediateField.mem_bot.mp (ht x))
  letI := (e.symm.toRingHom.comp f).toAlgebra
  exact ⟨inferInstance,fun x => (congrArg Subtype.val (e.apply_symm_apply (f x))).symm⟩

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

open Hodge.TateFixed
variable {N : Type u} [Field N] [NumberField N] {m : ℕ} [NeZero m]
    [Algebra K N] (Q : FieldView K N) (hr : RealBase K) (hn : Nonreal N)
    (d : finrank K N = 2) {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hm : 2 < m) (hs : m ∣ p-1)
    {z : Primes.Frobenius K} (hv : Primes.below z.v = p)

variable {L B : Type u} [Field L] [Field B] [NumberField L] [NumberField B]
    [Algebra K L] [Algebra L B] (W : FieldView K L) (D : FieldView L B)
    {ζ : B} (hζ : IsPrimitiveRoot ζ m)

open DirectArtin.AlgebraicUnits
variable [Algebra N B] (H : FieldView.Rigidity.Constants Q W D)
    {v : PointAt L p} (y : Position v)
    [Algebra ℤ_[p] E] (P : AdicPlace p E)
    (σ : A p →+* E) (hσ : ∀ a, σ (algebraMap ℚ_[p] (A p) a) = coeff (algebraMap ℤ_[p] E) a)

include H hσ in
theorem contracted_chart {w : Primes.Frobenius B} (hw : w.w = D.transfer v.w) :
    let β := MirrorArithmetic.cs y.i.e
    let ι := σ.comp y.i.e.toRingHom
    let j := y.C.i.comp W.e.toRingHom
    let τ := ((ι.comp j).comp Q.subfield.toRingHom).toRatAlgHom
    (∀ x, ι (β x) = coeff (algebraMap ℤ_[p] E) x) ∧
      P.atField τ.toRingHom = Reduction.below N w.v := by
  intro β ι j τ
  constructor
  · intro x
    change σ (y.i.e (y.i.e.symm _)) = _
    rw [RingEquiv.apply_symm_apply,hσ]
  let ξ := ((σ.comp y.globalMap).comp D.subfield.toRingHom).toRatAlgHom
  have h₀ : τ.toRingHom = ξ.toRingHom.comp (algebraMap N B) := by
    apply RingHom.ext
    intro x
    have he : W.e (Q.subfield x) = D.e.symm (algebraMap B (AlgebraicClosure B) (algebraMap N B x)) := by
      rw [← H x,D.e.symm_apply_apply]
    exact congrArg (σ.comp y.globalMap) he
  rw [h₀,contract]
  exact congrArg (Reduction.below N) (chart_above P y σ hσ D hw)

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

variable {M N L J : Type u} [Fintype J] [Field M] [Field N] [Field L] [NumberField N]
  {m : ℕ} [NeZero m] {ξ : N} (hξ : IsPrimitiveRoot ξ m)
  (Y : ProjectiveBetti.Lattice M J m) (f : N →+* M)
  (r : GK N →* Matrix Y.W Y.W ℚ_[p])
attribute [local instance] PositiveBG.CharacterPair.atResidue

variable (β : ℚ_[p] →+* L) (j : M →+* L) (hs : m ∣ p-1)
    [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j (f a)) = τ a)
    (ho : Odd m) (hc : Fintype.card J = m)

variable (ρ : rootsOfUnity m M ≃* rootsOfUnity m (Section.residue.{u} p))
    (hρ : Section.splitData j (β.comp (down p).toRingHom) ρ)
variable [Algebra N K] (D : FieldView N K)
    (z : Primes.Frobenius K) (hv : Primes.below z.v = p)
    [TopologicalSpace E] [T2Space E] [IsTopologicalRing E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (P : AdicPlace p E)
    (hP : P.atField τ.toRingHom = Reduction.below N z.v)
    (hm : 2 < m) (hcnd : General.Indices.conductor m)


include hρ hξ hσ ho hc hv hA hP hm hcnd in
theorem transfer_across (t : Characters J m) (μ : GK N →* ℤ_[p]ˣ)
    (hμc : Continuous μ) (hμ : matching (ideal_jac τ t.prop.2) μ (bad N p m)) :
    let b := β.comp (down p).toRingHom
    let y := Section.splitScalar b j hs ρ t
    ∃ a : ℤ_[p]ˣ, characterAt (z:=z) (unram z (μ.comp D.emb) (Ground.index t).toNat) a ∧
      down p y = Ordinary.eigenvalue a (Ground.index t).toNat := by
  intro b y
  let f₀ := reference (Reduction.below N z.v)
  have h₀ : P.atField τ.toRingHom = f₀.v := hP
  let hξ := integral_primitive hξ
  obtain ⟨B,hB⟩ := choose_maps (K:=N) P
  have h := corrected_values B (reciprocity (imaginary hξ hm)) A hA hB hξ hs hc t hm hcnd
    (density N) μ hμ hμc (bad_finite N p m)
  have e := congrArg Units.val (h f₀ h₀).2
  have hp := power_split b j hs σ (fun a => hσ (down p a))
    _ hρ t f₀ h₀ hξ ho hc
  unfold at_power at hp
  rw [shifted_value,hp] at e
  obtain ⟨a,ha,hy⟩ := split_unit (down p y) _ (v:=f₀.v) (below_is_p z hv) (Ground.index t).toNat e
  refine ⟨a,?_,hy⟩
  have hall (f : Primes.Frobenius N) (hf : f.v = Reduction.below N z.v) :=
    h f (hP.trans hf.symm)
  obtain ⟨hi,hf⟩ := power_comp D z hv μ (Ground.index t).toNat a (algebraMap ℤ_[p] E)
    (fun f hf => ⟨(hall f hf).1,by
      apply scalar_injective (E:=E)
      rw [(hall f hf).2,hf]
      change _ = scalar p E (a ^ Nat.log p (Primes.norm f₀.v))
      rw [← ha,(h f₀ h₀).2]; rfl⟩)
  exact character_at z _ _ a (hμc.comp D.continuous) hi hf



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

variable {B : Type u} [Field B] [NumberField B] [Algebra K B] (D : FieldView K B)
    {z : Primes.Frobenius K} (hv : Primes.below z.v = p)
    {w : Primes.Frobenius B} (hB : Primes.below w.v = p)
    (d : decomp z.w →* decomp w.w)
    (hw : w.w = D.transfer z.w) (hq : Primes.norm w.v = Primes.norm z.v)
    (hd : ∀ g, D.emb (d g).val = g.val)
    (hdc : Continuous d)
    (hφ : d ⟨z.φ,frob_decomp z.frob⟩ = ⟨w.φ,frob_decomp w.frob⟩)
    (y : Position (localPoint z hv))

include hw hq hd hdc hφ in
theorem move_character {ψ : decomp w.w →* ℤ_[p]ˣ} {a : ℤ_[p]ˣ} (hψ : characterAt ψ a) :
    characterAt (z:=z) (ψ.comp d) a := by
  refine ⟨hψ.1.comp hdc,?_,?_⟩
  · intro g hg
    apply hψ.2.1
    have hh : InertiaAt (D.transfer z.w) (d g).val := D.inert.mp (by rw [hd]; exact hg)
    rwa [←hw] at hh
  rw [MonoidHom.comp_apply,hφ,hψ.2.2,hq]

include hB hd in
theorem across_cancels (μ : GK B →* ℤ_[p]ˣ) (n : ℕ) (g : decomp z.w) :
    algebraMap ℤ_[p] ℚ_[p] (μ (d g).val).val *
      multiplier y ((unram w μ n).comp d) n g = 1 := by
  let x := position (localPoint w hB)
  have he : localEpsilon y.lift g = localEpsilon x.lift (d g) := by
    change Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (Hodge.TateFixed.χ (y.lift g)) =
      Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (Hodge.TateFixed.χ (x.lift (d g)))
    rw [y.cyclotomic,x.cyclotomic,← D.cyclotomic,hd]
  simpa only [multiplier,he,MonoidHom.comp_apply] using weight_cancels w μ n x (d g)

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

variable {M N L J : Type u} [Fintype J] [Field M] [Field N] [Field L] [NumberField N]
  {m : ℕ} [NeZero m] {ξ : N} (hξ : IsPrimitiveRoot ξ m)
  (Y : ProjectiveBetti.Lattice M J m) (f : N →+* M)
  (r : GK N →* Matrix Y.W Y.W ℚ_[p])
attribute [local instance] PositiveBG.CharacterPair.atResidue

variable {z : Primes.Frobenius K} (hv : Primes.below z.v = p)
    (y : Position (localPoint z hv)) (hs : m ∣ p-1)
    (β : ℚ_[p] →+* L) (j : M →+* L)
    (ρ : rootsOfUnity m M ≃* rootsOfUnity m (Section.residue.{u} p))

def root_lines (s : decomp z.w → Matrix Y.W Y.W ℚ_[p]) : Prop :=
  ∀ (T : Fourier.Table (Fourier.act ℚ_[p] (pull Y.action)) (label_p (J:=J) β j hs))
    (t : Characters J m),
    ∃ (a : ℤ_[p]ˣ) (ψ : decomp z.w →* ℤ_[p]ˣ),
      characterAt ψ a ∧
      down p (Section.splitScalar (β.comp (down p).toRingHom) j hs ρ t) =
        Ordinary.eigenvalue a (Ground.index t).toNat ∧
      ∀ (g : decomp z.w) l, (s g * T.U) l t * multiplier y ψ (Ground.index t).toNat g = T.U l t

variable {B : Type u} [Field B] [NumberField B] [Algebra K B] (D : FieldView K B)
    {w : Primes.Frobenius B} (hB : Primes.below w.v = p)
    (d : decomp z.w →* decomp w.w)
    (hw : w.w = D.transfer z.w) (hq : Primes.norm w.v = Primes.norm z.v)
    (hd : ∀ g, D.emb (d g).val = g.val)
    (hdc : Continuous d)
    (hφ : d ⟨z.φ,frob_decomp z.frob⟩ = ⟨w.φ,frob_decomp w.frob⟩)

variable [Algebra N B] (V : FieldView N B)
    (hr : Continuous r) (hg : goodAfter hξ Y f r)
    (ho : Odd m) (hc : Fintype.card J = m) (hm : 2 < m) (hcnd : General.Indices.conductor m)
    [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j (f a)) = τ a)
    (hρ : Section.splitData j (β.comp (down p).toRingHom) ρ)
    [TopologicalSpace E] [T2Space E] [IsTopologicalRing E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A₀ : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A₀) (P : AdicPlace p E)
    (hP : P.atField τ.toRingHom = Reduction.below N w.v)

include hB hw hq hd hdc hφ hr hg ho hc hm hcnd hσ hτ hρ hA hP in
theorem between_fields : root_lines Y hv y hs β j ρ (fun g => r (V.emb (d g).val)) := by
  intro T t
  have hh := after_samples hξ Y f r β j hs τ σ hσ hτ ho hc T hg
  obtain ⟨μ,hμ,hχ,he⟩ := characters_of_samples T r hr _ _ (bad_finite N p m) hh t
  obtain ⟨a,ha,hx⟩ := transfer_across hξ β j hs τ σ hσ ho hc ρ hρ V w hB A₀ hA P hP hm hcnd t μ hμ hχ
  refine ⟨a,_,move_character D d hw hq hd hdc hφ ha,hx,?_⟩
  intro g l
  rw [he,mul_assoc]
  exact (congrArg (T.U l t * ·)
    (across_cancels D hv hB d hd y (μ.comp V.emb) (Ground.index t).toNat g)).trans (mul_one _)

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

variable {N : Type u} [Field N] [NumberField N] {m : ℕ} [Fact m.Prime]
    [Algebra K N] (Q : FieldView K N) (hr : RealBase K) (hn : Nonreal N)
    (d : finrank K N = 2) {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hm : 2 < m) (hcnd : General.Indices.conductor m)
    (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
    (Y : Central.EvenMarking m K)
    (o : Odd (m-3+1)) (ht : RootTrace m K)
    (hp : ¬p ∣ m)
    (Z : PencilCheck.Levels Y.reversal.L.j Y.U p)

    (h : Fermat.evenExplicit O Y (Z.cover.betti O o) o ht)

    (c : (BettiCovers.levels (Z.cover.betti O o) o).Tower)
    (hs : m ∣ p-1)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (W : FieldView K L) (hr' : RealBase L)
    {z : Primes.Frobenius L} (hv : Primes.below z.v = p)
    (y : Position (localPoint z hv))
open HodgeColumn MirrorArithmetic

include hr hr' hm hp h in
theorem chosen_lines :
    let j := y.C.i.comp W.e.toRingHom
    root_lines Y.projective hv y hs (cs y.i.e) j (reductionTag hs ht.choose_spec.1 j y.i.e)
      (fun g => rationalize (c.stalk (startPath W m)) g.val) := by
  intro j
  obtain ⟨N,iN,nN,aN,hn,dN,ξ,hξ⟩ := General.root_extension hr hm ht
  let Q := FieldView.choose K N
  obtain ⟨B,iB,nB,aB,hnB,dB,ζ,hζ⟩ := General.root_extension hr' hm (trace_above W ht)
  let D := FieldView.choose L B
  obtain ⟨aNB,H⟩ := fits_after Q hr hn dN hξ hm W D hζ
  obtain ⟨V,hV⟩ := constants_view W Q D H
  obtain ⟨w,t,hw,hb,hq,hd,hdc,hφ⟩ := lifted_decomp D hr' hnB dB hζ hm hs hv
  have hw₀ : Primes.below w.v = p := by
    have hv₀ : Primes.below (Reduction.below L w.v) = p := by rw [hb,hv]
    have hmem := (not_iff_not.mp Primes.below_ne).mp hv₀
    apply (not_iff_not.mp Primes.below_ne).mpr
    change algebraMap (𝓞 L) (𝓞 B) (p:𝓞 L) ∈ w.v.val at hmem
    rwa [map_natCast] at hmem
  obtain ⟨E,hE,h₀,hc',hi,hτ,hT,hR,hA,A,hA'⟩ := coefficient_field.{u} p
  obtain ⟨P⟩ := AdicPlace.exists_place p E
  letI := (coeff (algebraMap ℤ_[p] E)).toAlgebra
  let σ : Hodge.TateFixed.A p →ₐ[ℚ_[p]] E := IsAlgClosed.lift
  obtain ⟨hσ,hP⟩ := contracted_chart Q W D H y P σ.toRingHom σ.commutes hw
  let i := σ.toRingHom.comp y.i.e.toRingHom
  let τ := ((i.comp j).comp Q.subfield.toRingHom).toRatAlgHom
  have ho := (Fact.out : m.Prime).odd_of_ne_two hm.ne'
  have hcnd : General.Indices.conductor m := ⟨ho,.inl Fact.out⟩
  have hg := start_after Q hr hn dN hξ hm hcnd O Y o ht hp Z h c
  have eq : (fun g : decomp z.w => rationalize (c.stalk (startPath W m)) g.val) =
      (fun g => rationalize (c.stalk (startPath Q m)) (V.emb (t g).val)) := by
    funext g
    refine congrArg ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m:=Y.W))
      (two_starts W Q c _ _ ?_)
    rw [←hV,hd]
  rw [eq]
  exact between_fields hξ Y.projective Q.subfield.toRingHom _ hv y hs (cs y.i.e) j _
    D hw₀ t hw hq hd hdc hφ V
    (rational_continuous (continuous_matrix (c.continuous (startPath Q m)))) hg ho
    (count_slots m) hm hcnd τ i hσ (fun _ => rfl)
    (Section.splitData_exists _ j hs ht.choose_spec.1).choose_spec A hA' P hP

end Local
end Jacobi
end BUFM.PoleProof
end




