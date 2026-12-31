import EvenOperator

/-! # Restoring the central fibre in even rank -/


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
set_option maxHeartbeats 770000
set_option synthInstance.maxHeartbeats 1000000

open MirrorArithmetic
variable {m : ℕ} [NeZero m] (Y : Reversal m K)
    (ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m (Section.residue.{u} p))
    (hd : m ∣ p-1)

variable {L : Type u} [Field L] (β : ℚ_[p] →+* L) (j : AlgebraicClosure K →+* L)
    (U : Fourier.Table (Fourier.act ℚ_[p] (pull Y.L.action)) (label_p β j hd))


theorem betti_basis :
    ∃ A : ((Characters (ULift.{u} (Fin m)) m) → L) ≃ₗ[L] (Y.L.W → L),
      (∀ g : Mirror.diagonals m (AlgebraicClosure K), ∀ v,
      (Y.betti.stalk L).ρ g *ᵥ A v =
        A (fun z ↦ Diamond.value (RealCohomology.Descent.label j z.val) (liftedAction g) * v z)) ∧
      ∀ i, A (Pi.single i 1) = (U.U.map β)ᵀ i := by
  have hl : U.L.map β * U.U.map β = 1 := by
    rw [← Matrix.map_mul,U.lu,Matrix.map_one β (map_zero β) (map_one β)]
  have hu : U.U.map β * U.L.map β = 1 := by
    rw [← Matrix.map_mul,U.ul,Matrix.map_one β (map_zero β) (map_one β)]
  let A := Matrix.toLin'OfInv hl hu
  have he (v : (Characters (ULift.{u} (Fin m)) m) → L) : A v = U.U.map β *ᵥ v := rfl
  refine ⟨A,?_,fun i => (he _).trans (Matrix.mulVec_single_one _ i)⟩
  intro g v
  have hg : (Y.betti.stalk L).ρ g =
      (Fourier.act ℚ_[p] (pull Y.L.action) (liftedAction g)).map β := by
    apply Matrix.ext
    intro i k
    exact (map_intCast β ((Y.betti.a g) i k)).symm
  rw [he,he,Matrix.mulVec_mulVec,hg,←Matrix.map_mul,U.eigen,Matrix.map_mul,
    ← Matrix.mulVec_mulVec,Matrix.diagonal_map (map_zero β)]
  apply congrArg (fun w => U.U.map β *ᵥ w)
  funext i
  rw [Matrix.mulVec_diagonal,send_label]
  rfl


theorem lattice_diagonalized {J M : Type u} [Fintype J] [Field M]
    (B : ProjectiveBetti.Lattice M J m)
    (a : rootsOfUnity m M ≃* rootsOfUnity m (Section.residue.{u} p))
    (f : M →+* L) (T : Fourier.Table (Fourier.act ℚ_[p] (pull B.action)) (label_p β f hd))
    (hg : IsUnit (Fintype.card (J → rootsOfUnity m M) : ℚ_[p])) :
    Fermat.fermatEnd B hg a p * T.U = T.U * Matrix.diagonal (fun i : Characters J m =>
      down p (Section.splitScalar (β.comp (down p).toRingHom) f hd a i)) := by
  unfold Fermat.fermatEnd
  rw [recovered T]
  apply congrArg (fun v => T.U * Matrix.diagonal v)
  funext i
  rw [Section.splitScalar,map_div₀,map_sum,map_natCast,coefficient,Fourier.coeff]
  simp only [map_mul,map_intCast]
  rfl

theorem diagonalized :
    actionAt Y ρ p * U.U = U.U * Matrix.diagonal (fun i : (Characters (ULift.{u} (Fin m)) m) =>
      down p (Section.splitScalar (β.comp (down p).toRingHom) j hd ρ i)) := by
  exact lattice_diagonalized hd β Y.L ρ j U (cardinal_unit ℚ_[p] _ _ _)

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
set_option maxHeartbeats 770000
set_option synthInstance.maxHeartbeats 1000000

open MirrorArithmetic
variable {m : ℕ} [NeZero m] (Y : Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : m ∣ p-1) (h₂ : 2 ≤ m)
    {D : Type u} [Field D] [CharZero D]
    (j : AlgebraicClosure K →+* D)



open Logarithm.Change
open LocalModel LocalModel.PeriodField
open LocalModel.ScalarPeriods.FieldData
attribute [local instance] Ground.LogField.base
attribute [local instance] PeriodField.fieldBase
variable {N : Type u} [Field N] [NumberField N]
    {z : Primes.Frobenius N} {hv : Primes.below z.v = p}
    (y : Position (localPoint z hv))
    (T : Ground.Rings.{u}) (ht : T.base.rings.TateFormula p)
    (he : eigenLines y T)

    {L : Type u} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (b : L →+* D)
    {u₀ : L} (h₀ : letI := Taylor.nfield L p; ‖u₀‖ < 1) (hu : u₀ = 0)
    (δ : D ≃+* Hodge.TateFixed.A p)
    (P : Matrix Y.L.W Y.L.W ℚ_[p]) (S : GL Y.L.W ℚ_[p])
    (r : decomp z.w → Matrix Y.L.W Y.L.W ℚ_[p])
    (s : decomp z.w →* Matrix Y.L.W Y.L.W ℚ_[p])
    (hP : Commute P (actionAt Y (reductionTag hd hω j δ) p))
    (hS : Commute P S.val) (hs : ∀ g, s g * S.val = S.val * r g)
    (hr : root_lines Y.L hv y hd (cs δ) j (reductionTag hd hω j δ) r)

include hu ht he hP hS hs hr in
theorem centered_crystal :
    finiteCrystal Y hω (T.atPrime p) y.lift P s hd h₂ j δ h₀ b := by
  subst u₀
  let β := cs δ
  let ρ := reductionTag hd hω j δ
  let x := fun i : (Characters (ULift.{u} (Fin m)) m) => down p (Section.splitScalar (β.comp (down p).toRingHom) j hd ρ i)
  let n := fun i : (Characters (ULift.{u} (Fin m)) m) => (Ground.index i).toNat
  obtain ⟨U⟩ := rational_table hω Y.L β j hd
  choose a χ hχ hx hr' using fun i => hr U i
  obtain ⟨w,hw,hφ,hg,hf⟩ := common_period y T ht he x n a χ hχ hx
  obtain ⟨M,hM₁,hM₂,hM₃,hM₄⟩ := make_matrix y T U.U U.L U.ul U.lu x (actionAt Y ρ p)
    P S (diagonalized Y ρ hd β j U) hP hS r s hs n χ hr' w hw hφ hg
  obtain ⟨B,hB,hb⟩ := betti_basis Y hd β j U
  letI := Taylor.nfield L p
  letI := Taylor.nalgebra L p
  letI : CharZero L := charZero_of_injective_ringHom (algebraMap ℚ_[p] L).injective
  letI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  refine ⟨M,hM₁,hM₂,hM₃,B,hB,?_⟩
  intro i l
  have hzero : liftColumn h₀ (split_tame hd) h₂ b i = Pi.single i 1 := by
    have ha := HodgeColumn.centered_column (count_slots m) h₂ hd h₀ i
    unfold liftColumn
    rw [ha]
    funext j
    by_cases hji : j = i <;> simp [Pi.single_apply,hji]
  rw [hzero,hb]
  exact filtered T U.U S w M.val β (csDR (T.atPrime p) δ)
    (cs_compat (T.atPrime p) δ) hM₄ (n i) l (hf i)

end Local
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000

open Matrix RealCohomology RealCohomology.IntegralPencil Descent.ProjectiveBetti
open BUFM.Dwork.DualPair.Integral.Diagonal SinglePlace Mirror Control.Adeles.Pieces
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000
open BUFM.Dwork.Correction Coefficient Completions
open IntegralPencil.PrimeAction RealCohomology.Sheaf

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD RealCohomology.Descent
open IntegralPencil.Circles
variable [Fact m.Prime] {ω : AlgebraicClosure K} {n : ℕ}


theorem symmetric_path (Y : IntegralPencil.Reversal m K) (U : EvenFrame.Frame Y)
    (hω : IsPrimitiveRoot ω m) (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (ho : Odd m)
    (ha : EvenFrame.acts U) (hnod : FermatDisc (Y.ranked hω) U.matrix)
    (E : Chebotarev K) (hp : ¬p ∣ m)
    {T : Levels Y.L.j U.integral p} (c : T.Tower)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T)

    {x : L} {hx : x^m ≠ 1} {w : FieldView K L}
    (η η' : Between w x hx) :
    ∃ S : GL Y.L.W ℤ_[p],
      (∀ g, S.val * (Int.castRingHom ℤ_[p]).mapMatrix (show Matrix Y.L.W Y.L.W ℤ from Y.betti.symmetryMatrix g) =
        (Int.castRingHom ℤ_[p]).mapMatrix (show Matrix Y.L.W Y.L.W ℤ from Y.betti.symmetryMatrix g) * S.val) ∧
      ∀ g, c.stalk η' g * S.val = S.val * c.stalk η g := by
  let s := Compass.analytic Y.L.j m
  obtain ⟨b,hv,e₀,hrot⟩ := EvenFrame.loops U hω ha
  have hn₀ : FermatDisc (Y.ranked hω) (b 0) := by rw [e₀]; exact hnod
  have hn₁ := (hn₀.toSeparated.one hω).all hω
  have hg := (from_rotation Y hω U.integral (onBetti Y.betti b) hv hrot hn₁).geometric hω ho
  have hs : Fintype.card (ULift.{u} (Fin m)) = m := by simp
  obtain ⟨Z,hZ⟩ := even_at_origin hr ht Y hω (h.separate hs c.addition) hJ

  have d : Levels.Transport.changes T (fun i ↦ (b i).val) := hZ.changes s hm hv E hω hp
  obtain ⟨S,hS,hs⟩ := d η η'
  refine ⟨S,fun g => hS _ ?_,fun g => (hs g _ _ (c.entries η g) (c.entries η' g)).symm⟩
  intro i
  have e : Commute (b i).val Y.betti.J := hg.reversal i
  have f : Commute (b i).val (Y.betti.a g.2) := hg.natural i g.2
  unfold Betti.symmetryMatrix
  split
  · exact f.eq
  exact (e.mul_right f).eq

end Pole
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

variable {m : ℕ} [NeZero m] (Y : Reversal m K) (hd : m ∣ p-1)
    {F : Type u} [Field F] (f : ℚ_[p] →+* F) {ω : AlgebraicClosure K}
    (hω : IsPrimitiveRoot ω m) {a : Fˣ} (ha : IsPrimitiveRoot a m) (n : ℕ)
    (B : GL Y.L.W ℤ_[p])
    (hB : ∀ g, B.val * (Int.castRingHom ℤ_[p]).mapMatrix (show Matrix Y.L.W Y.L.W ℤ from Y.betti.symmetryMatrix g) =
      (Int.castRingHom ℤ_[p]).mapMatrix (show Matrix Y.L.W Y.L.W ℤ from Y.betti.symmetryMatrix g) * B.val)

include hB in
theorem path_cut :
    Commute (rational_cut Y.betti f hd hω ha n)
      (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) B).val := by
  let d := algebraMap ℤ_[p] ℚ_[p]
  apply Commute.symm
  apply commutes_cut hd f hω ha n Y.betti
  intro g
  have hz : d.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix (show Matrix Y.L.W Y.L.W ℤ from Y.betti.symmetryMatrix g)) =
      (Int.castRingHom ℚ_[p]).mapMatrix (show Matrix Y.L.W Y.L.W ℤ from Y.betti.symmetryMatrix g) := by
    apply Matrix.ext
    intro i k
    exact map_intCast d _
  have hc : Commute B.val ((Int.castRingHom ℤ_[p]).mapMatrix
      (show Matrix Y.L.W Y.L.W ℤ from Y.betti.symmetryMatrix g)) := hB g
  have he := hc.map d.mapMatrix
  rw [hz] at he
  exact he

variable {L : Type u} [Field L] [NumberField L]
    (r s : GK L →* Matrix Y.L.W Y.L.W ℤ_[p])
    (h : ∀ g, s g * B.val = B.val * r g)

include h in
theorem path_intertwines (v : PointAt L p) :
    let S := Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) B
    ∀ g : decomp v.w, localMatrix s v g * S.val = S.val * rationalize r g.val := by
  intro S g
  have he := congrArg (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (h g.val)
  rw [map_mul,map_mul] at he
  exact he

end Local
end Jacobi
end BUFM.PoleProof
end





set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} {s₁ : Compass.AnalyticAt β m}
    {X : Compass.Integral m C.W} {ht : 2 < m} {b₀ : ZMod m → GL C.W ℤ}

open Levels.Transport


open SinglePlace.BaseChange.Satake.Cuspidal
open Descent.ProjectiveBetti Meridians Dwork.Fermat
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 740000
open BUFM.PoleProof.Ordinary
open Rational.Logarithm.Change

open BUFM.PoleProof.MirrorArithmetic
def offTaylorPeriods (B₁ : Reversal m K) {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m B₁.betti.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Ground.Rings.{u})
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (h₂ : 2 ≤ m) (c : T.Tower) :
    Prop :=
  ∀ hd : m ∣ p-1,
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A₀ := rational_cut B₁.betti (closureScalar (V:=V) κ.toRingHom) hd hω (Betti.primitiveAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1), BUFM.Disc.Near p L x → x ≠ 0 →
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    ∀ (z : Place L) (hz : Primes.below z = p),
      ∃ (a : O z) (ha : atField z x = into (O z) a) (h' : a ∈ IsLocalRing.maximalIdeal (O z)),
      ∃ (w : RootIdeal L) (hw : Above w z),
        let v : PointAt L p := ⟨z,w,hz,hw⟩
        ∃ y : Rational.Position v,
            letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
            letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
            letI := structureMap v
            letI := SinglePlace.OrdinaryGrading.finite v
            finiteCrystal B₁ hω (M.atPrime p) y.lift A₀ (localMatrix ρ v)
              hd h₂ (y.C.i.comp Y.e.toAlgHom.toRingHom) y.i.e
              (BUFM.PoleProof.Taylor.small_section v x a ha h')
              (algebraMap (localField v) (DirectArtin.AlgebraicUnits.Ω v.v))

def centralPeriods (B₁ : Reversal m K) {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m B₁.betti.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Ground.Rings.{u})
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (h₂ : 2 ≤ m) (c : T.Tower) :
    Prop :=
  ∀ hd : m ∣ p-1,
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A₀ := rational_cut B₁.betti (closureScalar (V:=V) κ.toRingHom) hd hω (Betti.primitiveAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1), BUFM.Disc.Near p L x → x = 0 →
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    ∀ (z : Place L) (hz : Primes.below z = p),
      ∃ (a : O z) (ha : atField z x = into (O z) a) (h' : a ∈ IsLocalRing.maximalIdeal (O z)),
      ∃ (w : RootIdeal L) (hw : Above w z),
        let v : PointAt L p := ⟨z,w,hz,hw⟩
        ∃ y : Rational.Position v,
            letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
            letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
            letI := structureMap v
            letI := SinglePlace.OrdinaryGrading.finite v
            finiteCrystal B₁ hω (M.atPrime p) y.lift A₀ (localMatrix ρ v)
              hd h₂ (y.C.i.comp Y.e.toAlgHom.toRingHom) y.i.e
              (BUFM.PoleProof.Taylor.small_section v x a ha h')
              (algebraMap (localField v) (DirectArtin.AlgebraicUnits.Ω v.v))

theorem offTaylorPeriods.extend (Y : Reversal m K) {M : Ground.Rings.{u}}
    {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m Y.betti.W} {T : Levels β X p}
    {hω : IsPrimitiveRoot ω m} {n : ℕ} {h₂ : 2 ≤ m} (c : T.Tower)
    (hc : centralPeriods Y T M hω n h₂ c) (ha : offTaylorPeriods Y T M hω n h₂ c) :
    nearTaylorPeriods Y T M hω n h₂ c := by
  intro hd _ _ _ _ L _ _ _ w hr x hx hnear
  rcases eq_or_ne x 0 with h|h
  · exact hc hd w hr x hx hnear h
  · exact ha hd w hr x hx hnear h

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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

open Logarithm.Change HodgeColumn MirrorArithmetic
open RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle
open LocalModel LocalModel.PeriodField
open LocalModel.ScalarPeriods.FieldData
attribute [local instance] Ground.LogField.base
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 1900000
variable {m : ℕ} [Fact m.Prime] (hr : RealBase K) (hm : 2 < m) (ho : Odd m)
    (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
    (Y : Central.EvenMarking m K)
    (o : Odd (m-3+1)) (ht : RootTrace m K)
    (hp : ¬p ∣ m)
    (Z : PencilCheck.Levels Y.reversal.L.j Y.U p)

    (h : Fermat.evenExplicit O Y (Z.cover.betti O o) o ht)

    (c : (BettiCovers.levels (Z.cover.betti O o) o).Tower)

    (h₁ : (BettiCovers.levels (Z.cover.betti O o) o).fermatAtZero (RingHom.id _)
      (Y.reversal.entire ht.choose_spec.1).a Y.reversal.L.Q.val)
    (h₂ : Y.reversal.overBase (BettiCovers.levels (Z.cover.betti O o) o))
    (hf : Circles.FermatDisc (Y.reversal.ranked ht.choose_spec.1) Y.U.matrix)
    (T : Ground.Rings.{u}) (hl : T.base.rings.TateFormula p)
    (htw : PositiveBG.CharacterPair.crystalLines T)

include hr ho hp h h₁ h₂ hf hl htw in
theorem at_center (n : ℕ) :
    centralPeriods Y.reversal (BettiCovers.levels (Z.cover.betti O o) o) T
      ht.choose_spec.1 n hm.le c := by
  intro hd _ _ _ _ L _ _ _ W hr' x hx _ hx₀ _ _ v hv
  subst x
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  let f := closureScalar (V:=V) κ.toRingHom
  let ha := Betti.primitiveAt (fieldChoice p K) ht.choose_spec.1
  let P := rational_cut Y.reversal.betti f hd ht.choose_spec.1 ha n
  let η := Between.chosenPath W 0 hx
  obtain ⟨B,hB,hg⟩ := Pole.symmetric_path Y.reversal Y.U ht.choose_spec.1 hr ht hm ho
    Y.acts hf (BUFM.Theorem13.chebotarev K).quotients hp c h₁ h₂ (startPath W m) η
  let S := Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) B
  have hS : Commute P S.val := path_cut Y.reversal hd f ht.choose_spec.1 ha n B hB
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hgg⟩ := IntegralLevels.frobenius v w hw
  let z : Primes.Frobenius L := ⟨v,w,g,hgg⟩
  let t := localPoint z hv
  let y := position t
  have h₀ : atField v 0 = into (PlaceRing.O v) 0 := by rw [map_zero,map_zero]
  have hb : (0:PlaceRing.O v) ∈ IsLocalRing.maximalIdeal (PlaceRing.O v) := Ideal.zero_mem _
  refine ⟨0,h₀,hb,w,hw,y,?_⟩
  letI : IsDomain (PlaceRing.O t.v) := (integral t).domain
  letI : Field (localField t) := @FractionRing.field _ _ (integral t).domain
  letI := structureMap t
  letI := SinglePlace.OrdinaryGrading.finite t
  let j := y.C.i.comp W.e.toRingHom
  let ρ := reductionTag hd ht.choose_spec.1 j y.i.e
  have hP : Commute P (actionAt Y.reversal ρ p) :=
    (commutes_frob Y.reversal ρ hd f ht.choose_spec.1 ha n).symm
  have hs := path_intertwines Y.reversal B (c.stalk (startPath W m)) (c.stalk η) hg t
  have hr₀ := chosen_lines hr hm O Y o ht hp Z h c hd W hr' (z:=z) hv y
  exact centered_crystal Y.reversal ht.choose_spec.1 hd hm.le j y T hl (htw z hv)
    (algebraMap (localField t) (DirectArtin.AlgebraicUnits.Ω t.v))
    (Taylor.small_section t 0 0 h₀ hb) (map_zero _) y.i.e P S
    (fun g => rationalize (c.stalk (startPath W m)) g.val) (localMatrix (c.stalk η) t)
    hP hS hs hr₀

end Local
end Jacobi
end BUFM.PoleProof
end






set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 2250000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

open Rational.Logarithm.Change
open BUFM.PoleProof.Ordinary
inductive TaylorEvenAwayData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u})
    (m : ℕ) [Fact m.Prime] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BUFM.PoleProof.Fermat.evenExplicit (evenOrigin hD m hm ho)
          (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree hm ho) ht ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        offTaylorPeriods (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal T M ht.choose_spec.1 (Fintype.card ι) hm.le c)

def TaylorEvenAway (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      TaylorEvenAwayData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

open BUFM.PoleProof.Ordinary.LocalFrobenius
theorem TaylorEvenAway.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}} {M : Ground.Rings.{u}}
    (hM : M.base.rings.BaseLaws) (heig : CharacterPair.crystalLines M)
    (X : TaylorEvenAway hF hD M) : TaylorEvenZero hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  let o := BUFM.Singular.Central.Orientation.odd_degree hm ho
  let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) o
  have hc : Chebotarev K := (BUFM.Theorem13.chebotarev K).quotients
  obtain ⟨_,hv,_,_⟩ := Circles.EvenFrame.loops (Y:=Y.reversal) Y.U ht.choose_spec.1 Y.acts
  obtain ⟨hs,c⟩ := BUFM.PoleProof.Fermat.even_assemble (evenOrigin hD m hm ho) Y C₀ o
    hc hr ht hm hpm hv hx

  let O := evenOrigin hD m hm ho
  let T := BettiCovers.levels C₀ o
  have hmaps := BUFM.PoleProof.Fermat.even_geometric O Y C₀ o hr ht hm ho hpm hx c (hu c).1
  obtain ⟨hc₀,hj⟩ := BUFM.PoleProof.Fermat.even_compatible O Y C₀ o hc hr ht hm ho hpm rfl hmaps hs
  have hnat := PencilCheck.compatible.natural O C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id _) hm hc₀
  have hz₀ := hmaps.charts.lift.trace hm ho
  have hz : T.fermatRationalZero (RingHom.id _) (Y.reversal.entire ht.choose_spec.1).a Y.reversal.L.Q.val := by
    obtain ⟨B,hB⟩ := BettiCovers.recover O C₀ (BUFM.Singular.Central.evenLabels m)
      (RingHom.id _) ht.choose_spec.1 o hnat
    refine ⟨B,fun a ha ↦ ?_⟩
    obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,hz₀ a ha⟩
  have hj' : Y.reversal.overBase T := by
    intro a ha
    exact BettiLevel.reversal_formula O (C₀ a ha) o
      (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m)) BUFM.Singular.Central.inverseSlots (hj a ha)
  have hodd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hsd : SphereDuality Y.U Y.reversal.L.Q.val :=
    O.sphere hm ho ((Fintype.card_congr (Circles.Nodal.coordinates m)).symm.trans (Fintype.card_fin _))
  have hpair : Circles.EvenFrame.pairing (Y:=Y.reversal) Y.U :=
    ⟨BUFM.Singular.Cell.Horn.sphere_class _,hsd.intersection⟩
  have hdisc := Circles.EvenFrame.disc (Y:=Y.reversal) Y.U ht.choose_spec.1 Y.acts
    Y.flip ((hpair.disk ho).node hm)
  refine ⟨Y₀,hx,fun c' ↦ ⟨(hu c').1,?_⟩⟩
  apply offTaylorPeriods.extend Y.reversal c' _ (hu c').2
  exact BUFM.PoleProof.Jacobi.Local.at_center hr hm ho O Y o ht hpm Y₀ hx c'
    (hz.counts hodd).test hj' hdisc M (hM.tate p) heig (Fintype.card ι)

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Ground.Radicals
open Tilt.Division.Fontaine Tilt.InertialTensors
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
theorem TaylorEvenAway.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {F : FontaineTheorem} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input (canonicalPeriodRings.{u} F)}
    (X : TaylorEvenAway hF hD (Tilt.full (canonicalPeriodRings F) hs hf h)) :
    TaylorEvenZero hF hD (Tilt.full (canonicalPeriodRings F) hs hf h) := by
  let C := canonicalPeriodRings.{u} F
  let R := Tilt.full C hs hf h
  have hr : Shared.ResidueTests R.family :=
    ⟨Tilt.prime_residues C hs hf h,R.same_period,hf⟩
  have ht := (canonicalSeries.{u} F).tate.envelope
  have ha := inertialComparison F BUFM.Sen.Concrete.criterion
    (finiteRatios F BUFM.Sen.Concrete.criterion (Gauss.finite_extension.{u} (selected F)))
  have hl := Tilt.frobenius_laws C.F (ht.laws ha.fractions_at)
  have hM : R.base.rings.BaseLaws := (common_crystalline_laws hr hs.inertia hl).base
  exact @TaylorEvenAway.restore hF hD R hM (fun _ _ ↦ tilted_lines _ C hs hf h) X

#print axioms TaylorEvenAway.tilt

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end




open Lean HypothesisTransfer
set_option maxHeartbeats 2000000000
set_option maxRecDepth 65000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old ← CMReduction.theoremAt env `BUFM.Theorem13.via_six
  let (xs,q) := expose old.type `source
  unless xs.size == 6 do throwError "expected six premises"
  let g := xs[5]!
  unless g.n == `e && g.d.isAppOf `BUFM.PositiveBG.RealCohomology.IntegralPencil.TaylorEvenZero do
    throwError "unexpected even premise"
  let levels := g.d.getAppFn.constLevels!
  let data := g.d.getAppArgs
  let n := `BUFM.PositiveBG.RealCohomology.IntegralPencil.TaylorEvenAway
  let ys := xs.set! 5 {g with d := mkAppN (mkConst n levels) data}
  let r := data[2]!.getAppArgs
  let args := #[data[0]!,data[1]!,r[0]!.appArg!,r[1]!,r[2]!,r[3]!,g.x]
  let h := mkAppN (mkConst (n ++ `tilt) levels) args
  let call := mkAppN (mkConst old.name (old.levelParams.map Level.param)) ((ys.map (·.x)).set! 5 h)
  register {
    name := `BUFM.Theorem13.via_origins, levelParams := old.levelParams,
    type := HypothesisTransfer.bind ys q, value := HypothesisTransfer.bind ys call true}







