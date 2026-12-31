import UniformHodgeFrame

/-! # Hodge comparison near the origin of the odd pencil -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 420000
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

theorem root_periods {R : Γ →* Matrix W W ℚ_[ℓ]}
    (hR : ∀ g, R (Paths.via a p g) = (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r₀ g))
    (hX : X * Y = 1) (hY : Y * X = 1)
    (hb : columns r₀ (z:=witness e) (under_place e) X n) :
    ∃ E : Spectrum a p R I (witness e), E.X = X ∧ E.weight = n ∧
      constants e a p E.representation E.weight := by
  have hF := factors r₀ hb
  let T : Spectrum a p R I (witness e) := ⟨X,Y,hX,hY,n,fun g i ↦ by rw [hR]; exact hF g i⟩
  obtain ⟨y,u,x,hu,hx,hg⟩ := hb
  refine ⟨T,rfl,rfl,u,x,hu,hx,?_⟩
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

open SinglePlace.Hodge.TateFixed AbovePrime
variable {v₀ : FieldView k H} {q : Path (chosen k m) ht} (hq : q.Over v₀)
    {N : Type u} [Field N] [NumberField N] [Algebra k N] (Q : FieldView k N)
    {ξ : N} (hξ : IsPrimitiveRoot ξ m) {d : P.Γ}

open SinglePlace.Induction Crystalline.Rational Inertial AtCrystal Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open SinglePlace SinglePlace.OrdinaryGrading SinglePlace.Potential Label AbovePrime
variable {I : Type u} [Fintype I] [DecidableEq I] {Z : Type u} (M : Frobenii)
    (A₀ : Z → Matrix W W ℚ_[ℓ]) (s : (N →+* A ℓ) → Z → I → ℚ_[ℓ]) (n : I → ℕ)

variable (c : T.Tower) (r₀ : GK k →* Matrix W W ℤ_[ℓ])
include P in
theorem oriented_from_columns (hr₀ : ∀ g, T.atOrigin g (r₀ g))
    (hs : ∀ j : N →+* A ℓ, ∃ (L : Matrix W I ℚ_[ℓ]) (H : Matrix I W ℚ_[ℓ]),
      L * H = 1 ∧ H * L = 1 ∧
      AtCrystal.columns r₀ (z:=witness (root_view Q j)) (under_place (root_view Q j)) L n ∧
      ∀ z, A₀ z * L = L * Matrix.diagonal (s j z)) :
    oriented_basis P Q A₀ s n (rational P c) := by
  have hv : ∀ g, (rational P c) (Paths.via P.identify P.paths.zero g) =
      (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r₀ g) := by
    intro g
    have he : integral P c (sigma P g) = r₀ g := by
      refine positive_ext fun a ha ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_
      exact (origin P c g a ha _).symm.trans (hr₀ g a ha _)
    exact congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix he
  intro j
  obtain ⟨L,H,hL,hH,hc,hd⟩ := hs j
  obtain ⟨E,hE,hn,hb⟩ := root_periods (a:=P.identify) (p:=P.paths.zero)
    (e:=root_view Q j) (R:=rational P c) r₀ hv hL hH hc
  refine ⟨E,hb,hn,?_⟩
  rw [hE]
  exact hd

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



def marked (Y : Central.Marking N D.m (Equiv.refl (Slots (labels D e)))) :
    symmetry (labels D e) N → Matrix Y.W Y.W ℚ_[p] :=
  Fourier.act ℚ_[p] (family_action Y.projective)

def exponents (e : ι ≃ Index D.r) (t : Characters (Slots (labels D e)) D.m) : ℕ :=
  (Ground.index t).toNat

def characterValues (e : ι ≃ Index D.r) (j : N →+* A p)
    (z : symmetry (labels D e) N) (t : Characters (Slots (labels D e)) D.m) : ℚ_[p] :=
  let f := root_view Q j
  let y := position (localPoint (witness f) (under_place f))
  label_p (cs y.i.e) (y.C.i.comp Q.subfield.toRingHom) hs t z.val

include hr hn d hp h in
theorem oriented_odd (P : PointedLine K D.m) :
    oriented_basis P Q (marked (p:=p) Y) (characterValues Q hs e)
      (exponents e) (TowerAction.rational P c) := by
  apply oriented_from_columns _ _ _ _ _ c _ (origin_entries c)
  intro j₀
  let f := root_view Q j₀
  let z := witness f
  let hp' := under_place f
  let y := position (localPoint z hp')
  let b := cs y.i.e
  let j := y.C.i.comp Q.subfield.toRingHom
  let a := (Section.splitData_exists (b.comp (down p).toRingHom) j hs hz).choose
  obtain ⟨T⟩ := rational_table hz Y.projective b j hs
  let n := fun i : Characters (Slots (labels D e)) D.m => (Ground.index i).toNat
  refine ⟨T.U,T.L,T.ul,T.lu,?_,fun z' ↦ T.eigen z'.val⟩
  choose r ψ hψ hφ hT using odd_lines Q hr hn d hz O Y T₀ o hp h c hs (z:=z) hp' y T
  have hweight := Archimedean.pure_split j b a y.i.e.toRingHom hs
    (slot_count (admissible D e).injective) (n:=n) (a:=r) hφ
  exact Archimedean.from_unramified y hweight (fun i => ⟨ψ i,hψ i,hT i⟩)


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



include hz in
theorem marked_value (j : N →+* A p) (z : symmetry (labels D e) N)
    (t : Characters (Slots (labels D e)) D.m) :
    algebraMap ℚ_[p] (A p) (characterValues Q hs e j z t) = j (tuple N z.val t) := by
  let f := root_view Q j
  let y := position (localPoint (witness f) (under_place f))
  have hh : tuple N z.val t ^ D.m = 1 := by
    change (∏ i, ((z.val i).val.val : N) ^ (t.val i).val) ^ D.m = 1
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    rw [← pow_mul,mul_comm,pow_mul,show (z.val i).val.val ^ D.m = 1 from
      congrArg Units.val (z.val i).property,one_pow]
  have he : y.globalMap (Q.subfield (tuple N z.val t)) = j (tuple N z.val t) := by
    obtain ⟨a,_,ha⟩ := hz.eq_pow_of_pow_eq_one hh
    have h' : y.globalMap (Q.subfield ζ) = f (Q.subfield ζ) :=
      root_matches (e:=f) y hs (hz.map_of_injective Q.subfield.injective)
    rw [← ha,map_pow,map_pow,map_pow,h',show f (Q.subfield ζ) = j ζ from TowerAction.root_on Q j ζ]
  have h₀ := congrArg y.i.e
    (send_label (cs y.i.e) (y.C.i.comp Q.subfield.toRingHom) hs t z.val)
  change y.i.e (y.i.e.symm (algebraMap _ _ _)) = _ at h₀
  rw [RingEquiv.apply_symm_apply] at h₀
  exact h₀.trans he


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



theorem commutes_reconstruct {G W R : Type*} [Fintype W] [DecidableEq W]
    [CommRing R] [CommGroup G] [Fintype G]
    (A : G →* Matrix W W ℤ) (hG : IsUnit (Fintype.card G : R))
    (t : G → ℤ) (z : G) :
    Commute (Fourier.act R A z) (Fourier.reconstruct hG A t) := by
  change _ * _ = _ * _
  rw [Fourier.reconstruct,Fourier.map_recover,Matrix.mul_smul,Matrix.smul_mul]
  apply congrArg (_ • ·)
  rw [Fourier.recover,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (_ • ·) (((Commute.all z g⁻¹).map A).map (Int.castRingHom R).mapMatrix).eq

attribute [local instance] PositiveBG.CharacterPair.atResidue

theorem good_commutes {J : Type u} [Fintype J] {m : ℕ} [NeZero m]
    {ξ : N} (hξ : IsPrimitiveRoot ξ m) (Y' : ProjectiveBetti.Lattice N J m)
    (r : GK N →* Matrix Y'.W Y'.W ℚ_[p])
    (hc : Continuous r) (hg : goodAfter hξ Y' (RingHom.id N) r)
    (z : J → rootsOfUnity m N) (g : GK N) :
    Commute (Fourier.act ℚ_[p] (ProjectiveBetti.pull Y'.action) z) (r g) := by
  let A := Fourier.act ℚ_[p] (ProjectiveBetti.pull Y'.action) z
  suffices (fun x ↦ A * r x) = (fun x ↦ r x * A) from congrFun this g
  apply Continuous.ext_on (Chebotarev.dense_outside (density N) (bad_finite N p m))
    (continuous_const.matrix_mul hc) (hc.matrix_mul continuous_const)
  rintro _ ⟨f,hf,rfl⟩
  have hu : f.v ∉ atPrime N p := fun h => hf (.inl h)
  have hw : f.v ∉ atPrime N m := fun h => hf (.inr h)
  haveI := res_max f.v
  let ρ := (matchRoots (PositiveBG.Orientation.tag_primitive hξ hw)
    (anchor_primitive (hξ.map_of_injective (RingHom.id N).injective))).symm
  let t₀ := fun g => Fermat.middle (Primes.norm f.v) (Fermat.change J ρ g)
  dsimp only
  rw [hg f hu hw]
  exact (commutes_reconstruct (R:=ℚ_[p]) (ProjectiveBetti.pull Y'.action) (unit_card p _) t₀ z).eq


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



theorem sigma_stalk {m : ℕ} [NeZero m] {W : Type u} [Fintype W] [DecidableEq W]
    {X : Compass.Integral m W} {T : Levels β X p} (c : T.Tower)
    (P : PointedLine K m) (g : GK N) :
    TowerAction.integral P c (TowerAction.sigma P (Q.emb g)) =
      c.stalk (startPath Q m) g := by
  refine Based.ResidueColumns.positive_ext fun a ha ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_
  exact (TowerAction.origin P c (Q.emb g) a ha _).symm.trans
    ((origin_action Q _ g _).symm.trans (c.agrees _ g a ha _))

include hr hn d h hp u' hv in
theorem marked_commutes (P : PointedLine K D.m) (g : P.Γ)
    (hg : fixesRoots D.m (P.pr g)) (z : symmetry (labels D e) N) :
    Commute (marked Y z) (TowerAction.rational P c g) := by
  have hc : TowerAction.geometric P c (marked Y z) := by
    apply from_loops P c (Compass.analytic β D.m) (oddDegree D) hv
    exact fun i ↦ (show Commute _ _ from u'.central i z).symm.map (Int.castRingHom ℚ_[p]).mapMatrix
  have hσ : Commute (marked Y z) (TowerAction.rational P c (TowerAction.sigma P (P.pr g))) := by
    obtain ⟨τ,hτ⟩ := lifts_of_fixed Q hr hn d hz (oddDegree D) (P.pr g) hg
    rw [← hτ]
    change Commute _ ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix
      (TowerAction.integral P c (TowerAction.sigma P (Q.emb τ))))
    rw [sigma_stalk]
    have h₀ : goodAfter hz Y.projective (RingHom.id _)
        (rationalize (c.stalk (startPath Q D.m))) := good_at_start Q O Y T₀ o hp h c
    exact good_commutes hz Y.projective _
      (rational_continuous (continuous_matrix (c.continuous (startPath Q D.m)))) h₀ z.val τ
  have he := conjugate_projector P c hc g
  rw [← hσ.eq,Matrix.mul_assoc (marked Y z),← map_mul,← map_mul,mul_inv_cancel,
      map_one,map_one,mul_one] at he
  exact he


end Local
end Jacobi
end BUFM.PoleProof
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
    {F : Type v} [Field F] {C : Type w} [Field C]
    (r : G →* Matrix W W F) (X : Matrix W I F) (Y : Matrix I W F)
    (hX : X * Y = 1) (hY : Y * X = 1) (b : G)

variable {D J : Type u}
    (A : J → Matrix W W F) (s : J → I → F) (R : D → Matrix W W F)
    (f : F →+* C) (δ : D → C →+* C) (χ : D → I → C)


open Module
theorem basis_of_frame (h : has_frame A s R f δ χ) :
    ∃ B : Basis I C (W → C),
      (∀ z i, f.mapMatrix (A z) *ᵥ B i = f (s z i) • B i) ∧
      ∀ g i, f.mapMatrix (R g) *ᵥ (δ g ∘ B i) = χ g i • B i := by
  obtain ⟨B,L,hB,hL,ha,hr⟩ := h
  let e : (I → C) ≃ₗ[C] (W → C) :=
    LinearEquiv.ofLinear (toLin' B) (toLin' L)
      (by rw [← toLin'_mul,hB,toLin'_one]) (by rw [← toLin'_mul,hL,toLin'_one])
  let U := (Pi.basisFun C I).map e
  have he (i : I) : U i = Bᵀ i := by
    rw [show U i = e ((Pi.basisFun C I) i) from Basis.map_apply _ _ _,Pi.basisFun_apply]
    exact Matrix.mulVec_single_one B i
  refine ⟨U,?_,?_⟩
  · intro z i
    rw [he]
    funext j
    change (f.mapMatrix (A z) * B) j i = f (s z i) * B j i
    rw [ha,Matrix.mul_diagonal,Function.comp_apply,mul_comm]
  intro g i
  rw [he]
  funext j
  change (f.mapMatrix (R g) * B.map (δ g)) j i = χ g i * B j i
  rw [hr,Matrix.mul_diagonal,mul_comm]
end Adapted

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



open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open SinglePlace.Hodge.TateFixed.Inertial
variable {F : Type u} [Field F] [NumberField F] [Algebra N F]
    {v₀ : PointAt F p} (y : Position v₀) (C : Cp.{u} p)

theorem map_marked (z : symmetry (labels D e) N) :
    (cpMap C).mapMatrix (marked Y z) =
      (Int.castRingHom C.C).mapMatrix (family_action Y.projective z) := by
  ext i j
  change cpMap C ((Int.castRingHom ℚ_[p]) (_)) = (Int.castRingHom C.C) _
  simp

theorem to_weight_frame (r : GK F →* Matrix Y.W Y.W ℤ_[p])
    (h : fullFrame y C (marked Y) (characterValues Q hs e
       (y.globalMap.comp ((algebraMap F _).comp (algebraMap N F))))
       (fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g)) (exponents e)) :
    weightFrame ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
      r C y.globalMap := by
  let j := y.globalMap.comp ((algebraMap F _).comp (algebraMap N F))
  obtain ⟨B,hA,hG⟩ := Adapted.basis_of_frame _ _ _ _ _ _ h
  refine ⟨B,?_,?_⟩
  · intro z t
    have ha := hA z t
    have hh : cpMap C (characterValues Q hs e j z t) = emb C (j (tuple N z.val t)) :=
      congrArg (emb C) (marked_value Q hz hs j z t)
    rw [map_marked,hh] at ha
    exact ha
  intro a t
  obtain ⟨g,hg,ha⟩ := coordinates_onto y a
  have h₁ : (↑(exponents e t) : ℤ) = Ground.index t :=
    Int.toNat_of_nonneg (index_nonnegative (slot_count (admissible D e).injective) t)
  have he := hG g t
  dsimp only at he
  rw [hg,ha,h₁] at he
  exact he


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



include hr hn d hp h hs u' hv M in
theorem odd_weight_frames :
    ∃ B : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra K H]
      [Field F] [NumberField F] [Algebra K F] [Algebra H F] [Algebra N F]
      [IsScalarTower K H F] [IsScalarTower K N F]
      {t : H} {ht : t^D.m ≠ 1} {v₀ : FieldView K H}, Close p B t →
      ∀ (η : Between v₀ t ht) (Z₀ : FieldView H F), FieldView.Rigidity.Constants Q v₀ Z₀ →
      ∀ (C : Cp.{u} p) (v : PointAt F p),
        weightFrame ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
          ((c.stalk η).comp Z₀.emb) C (position v).globalMap := by
  let P := (generic_gives_all GenericSets.affine_sites).line K D.m
  obtain ⟨B,hB⟩ := frame_uniform_over P Q hz M _ _ _ c
    (marked_commutes Q hr hn d hz O Y T₀ o hp h c u' hv P)
    (oriented_odd Q hr hn d hz O Y T₀ o hp h c hs P)
  refine ⟨B,?_⟩
  intro H F _ _ _ _ _ _ _ _ _ _ t ht w hh η Z₀ hZ C v
  exact to_weight_frame Q hz Y hs (position v) C _ (hB hh η Z₀ hZ C _)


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
include hr hn d hp h hs u' hv M in
theorem odd_hodge_over :
    ∃ B : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra K H]
      [Field F] [NumberField F] [Algebra K F] [Algebra H F] [Algebra N F]
      [IsScalarTower K H F] [IsScalarTower K N F]
      {t : H} {ht : t^D.m ≠ 1} {v₀ : FieldView K H}, Close p B t →
      ∀ (η : Between v₀ t ht) (Z₀ : FieldView H F), FieldView.Rigidity.Constants Q v₀ Z₀ →
      ∀ (C : Cp.{u} p) (V : Relative (labels D e) N),
        V.C = BUFM.PoleProof.family (oddDegree D).le (slot_count (admissible D e).injective) N →
        ∀ j : F →+* A p, ∃ τ : AlgebraicClosure F →+* A p,
          (∀ x : F, τ (algebraMap F _ x) = j x) ∧
          IntegralStalk.pointHodge ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
            ((c.stalk η).comp Z₀.emb) V (nonboundary F ht) C τ := by
  obtain ⟨B,hB⟩ := odd_weight_frames Q hr hn d hz O Y T₀ o hp h c hs u' hv M
  refine ⟨B,?_⟩
  intro H F _ _ _ _ _ _ _ _ _ _ t ht w hh η Z₀ hZ C V hV
  exact all_frame _ _ (nonboundary F ht) C V hV (hB hh η Z₀ hZ C)


end Local
end Jacobi
end BUFM.PoleProof
end



