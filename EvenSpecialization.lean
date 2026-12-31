import Thm13Origins
import JacobiStalk

/-! # Crystalline specialization of the even pencils in a uniform disc -/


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

theorem origin_entries {m : ℕ} [NeZero m] {W : Type u} [Fintype W] [DecidableEq W]
    {β : AlgebraicClosure K →+* ℂ} {V : Compass.Integral m W} {T : Levels β V p}
    (c : T.Tower) (g : GK K) :
    T.atOrigin g (c.stalk (startPath (selfView K) m) g) := by
  have he : (selfView K).emb g = g := by apply AlgEquiv.ext; intro x; rfl
  intro a ha x
  rw [← c.agrees,origin_action,he]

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

variable {m n : ℕ} [NeZero m] (Y : Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n + 2 < m)
    (hs : m ∣ p - 1) (f : ℚ_[p] →+* E) (e : AlgebraicClosure K →+* E)
    {z : Primes.Frobenius K} {hv : Primes.below z.v = p}
    (y : Position (localPoint z hv)) {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
    (β : ℚ_[p] →+* L) (j : AlgebraicClosure K →+* L)
    (δ : L →+* A p)
    (ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m (Section.residue.{u} p))
    (r : GK K →* Matrix Y.L.W Y.L.W ℤ_[p])

include ho he hd δ in
theorem even_split (hr : root_lines Y.L hv y hs β j ρ (fun g => rationalize r g.val)) :
    let R : Matrix Y.L.W Y.L.W ℚ_[p] := rational_cut Y.betti f hs hω (Betti.primitiveAt e hω) n
    ∃ (X : Matrix Y.L.W (Characters (ULift.{u} (Fin m)) m) ℚ_[p])
      (Z : Matrix (Characters (ULift.{u} (Fin m)) m) Y.L.W ℚ_[p])
      (a : Characters (ULift.{u} (Fin m)) m → ℕ),
      X * Z = 1 ∧ Z * X = 1 ∧ Label.minors a (Z * R * X) ∧ AtCrystal.columns r hv X a := by
  intro R
  have hf : m ∣ Fintype.card (ULift.{u} (ZMod p)) - 1 := by
    simpa only [Fintype.card_ulift,ZMod.card] using hs
  obtain ⟨a,V,C,_,hV,hC⟩ := scalar_columns (A:=R) Y hω ho he hd ρ e f ULift.ringEquiv
    (algebraMap (ULift.{u} (ZMod p)) (Section.residue.{u} p)) hf
    (rational_cut_map Y.betti f hs hω (Betti.primitiveAt e hω) n)
    (commutes_frob Y ρ hs f hω (Betti.primitiveAt e hω) n)
  obtain ⟨U⟩ := rational_table hω Y.L β j hs
  let w := fun i : Characters (ULift.{u} (Fin m)) m ↦ (Ground.index i).toNat
  refine ⟨U.U,U.L,w,U.ul,U.lu,?_⟩
  exact Archimedean.at_split (r:=r) (D:=actionAt Y ρ p) (n:=w) (u:=a)
    (w:=Mirror.width m n) y j β ρ δ hs (by simp) U.ul U.lu (diagonalized Y ρ hs β j U)
    (hr U) hV hC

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

include hr hm ho hp h he hd in
theorem zero_even :
    AtCrystal.crystalline_zero (c.stalk (startPath (selfView K) m))
      (rational_cut Y.reversal.betti f hs ht.choose_spec.1 (Betti.primitiveAt j ht.choose_spec.1) n)
      (Characters (ULift.{u} (Fin m)) m) := by
  intro z hv
  let y := position (localPoint z hv)
  let τ := y.C.i.comp (selfView K).e.toRingHom
  let a := reductionTag hs ht.choose_spec.1 τ y.i.e
  exact even_split Y.reversal ht.choose_spec.1 ho he hd hs f j y
    (cs y.i.e) τ y.i.e.toRingHom a (c.stalk (startPath (selfView K) m))
    (chosen_lines hr hm O Y o ht hp Z h c hs (selfView K) hr hv y)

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

include ho hdisc in
theorem even_loops :
    ∃ B : ZMod m → Matrix Y.reversal.L.W Y.reversal.L.W ℤ, Y.U.integral.Acts B ∧ ∀ i,
      Commute (rational_cut Y.reversal.betti f hs ht.choose_spec.1 (Betti.primitiveAt j ht.choose_spec.1) n)
        ((Int.castRingHom ℚ_[p]).mapMatrix (B i)) := by
  obtain ⟨b,hv,e₀,hrot⟩ := EvenFrame.loops (Y:=Y.reversal) Y.U ht.choose_spec.1 Y.acts
  have hn₀ : FermatDisc (Y.reversal.ranked ht.choose_spec.1) (b 0) := by rw [e₀]; exact hdisc
  have hn₁ := (hn₀.toSeparated.one ht.choose_spec.1).all ht.choose_spec.1
  have hg := (from_rotation Y.reversal ht.choose_spec.1 Y.U.integral (onBetti Y.reversal.betti b)
    hv hrot hn₁).geometric ht.choose_spec.1 ho
  refine ⟨_,hv,fun i ↦ ?_⟩
  apply Commute.symm
  apply commutes_cut hs f ht.choose_spec.1 (Betti.primitiveAt j ht.choose_spec.1) n Y.reversal.betti
  intro g
  have he : Commute (b i).val (Y.reversal.betti.symmetryMatrix g) := by
    have e : Commute (b i).val Y.reversal.betti.J := hg.reversal i
    have a : Commute (b i).val (Y.reversal.betti.a g.2) := hg.natural i g.2
    unfold Betti.symmetryMatrix
    split
    · exact a
    exact e.mul_right a
  exact he.map (Int.castRingHom ℚ_[p]).mapMatrix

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
theorem even_specialize :
    let R := rational_cut Y.reversal.betti f hs ht.choose_spec.1 (Betti.primitiveAt j ht.choose_spec.1) n
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
      {t : H} {ht : t^m ≠ 1} {u₀ : FieldView K H}, Close p N t →
      ∀ (η : Between u₀ t ht) (r : GK H →* GL J V.D),
        on_stalk κ R (c.stalk η) r → good_stalk κ M r := by
  obtain ⟨B,hv,hcomm⟩ := even_loops (n:=n) ho Y ht hs f j hdisc
  exact TowerAction.crystalline_specialize (J:=J) M c (Compass.analytic Y.reversal.L.j m)
    hm hv κ _ hcomm (origin_entries c) (zero_even hr hm ho O Y o ht hp Z h c hs he hd f j)

include hr hm ho hp h he hd hdisc in
theorem even_specialize_over :
    let R := rational_cut Y.reversal.betti f hs ht.choose_spec.1 (Betti.primitiveAt j ht.choose_spec.1) n
    ∃ N : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra K H]
      [Field F] [NumberField F] [Algebra H F] [Algebra K F] [IsScalarTower K H F]
      {t : H} {ht : t^m ≠ 1} {u₀ : FieldView K H}, Close p N t →
      ∀ (η : Between u₀ t ht) (Z : FieldView H F) (r : GK F →* GL J V.D),
        on_stalk κ R ((c.stalk η).comp Z.emb) r → good_stalk κ M r := by
  obtain ⟨B,hv,hcomm⟩ := even_loops (n:=n) ho Y ht hs f j hdisc
  exact TowerAction.crystalline_specialize_over (J:=J) M c (Compass.analytic Y.reversal.L.j m)
    hm hv κ _ hcomm (origin_entries c) (zero_even hr hm ho O Y o ht hp Z h c hs he hd f j)

end Local
end Jacobi
end BUFM.PoleProof
end



