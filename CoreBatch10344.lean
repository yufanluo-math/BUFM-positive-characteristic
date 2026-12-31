import CoreBatch10272
import CoreBatch10336
import CoreBatch10334
import CoreBatch00105
import CoreBatch10322
import CoreBatch10332
import CoreBatch10278
import CoreBatch10313
import CoreBatch10339
import CoreBatch10306
import CoreBatch10309


-- Positive.TransferBeforeTwist
section





/-! # Removing the global Tate twist and restricting to local decomposition groups -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000


open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open SinglePlace
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 522000

open DefiniteCatalogue BUFM.PositiveBG.PlaceRing.LocalWeil
namespace Transfer
variable {hv : ContainsP V₀ p} (V : Transfer L ρ κ hv j)
omit [IsTopologicalRing F]

def untwisted := V.system.rep 1 1

omit [Fintype T] in
theorem twisted (θ : GK K →* D₀.Dˣ) (g : cmGroup ρ) :
    V.rep θ g = algebraMap D₀.D F (θ g.val).val • V.untwisted g := by
  have he (A : Matrix ι ι F) :
      algebraMap D₀.D F (θ g.val).val • A =
        algebraMap D₀.D F (θ g.val).val • ((1:F) • A) := by rw [one_smul]
  apply he

omit [DecidableEq X.WeightIndex] [Fintype T] in
theorem shift_at (h : DefiniteCatalogue.Ready S₀ τ₀ D₁ κ θ) (B₀ : Ground L p ρ)
    (k : X.t) (x : L.oldGroup k) :
    ((V.rep θ).comp (cmOld B₀ k)) x =
      (D₁ k).shifted F x • (V.untwisted.comp (cmOld B₀ k)) x := by
  rw [MonoidHom.comp_apply,twisted,UnitScalars.shifted,h.shifted]
  rfl

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ReductionOfRealBettiFrame
section


/-! # Comparison of the residue pairing with the Betti cup product -/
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

/-- Comparison on the entire stalk, with one fundamental group and
one Betti action for both primes. -/
structure Loops (C : Betti m K) (π : Γ →* GK K) where
  Δ : Type u
  [group : Group Δ]
  r : Δ →* Matrix C.W C.W ℤ
  j : Δ →* Γ
  geo : ∀ t, π (j t) = 1
attribute [instance] Loops.group

def Loops.realizes {C : Betti m K} (A : Loops C π) (T : Etale C π V) : Prop :=
  ∀ g, T.r (A.j g) = bettiAt V.D A.r g
variable {C : Betti m K} {ω : AlgebraicClosure K} {u : (world V)ˣ}
    {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}
namespace Projected
variable [CharZero V.D] (U : Projected C V hω hu ι)
    (T : Etale C π V) (ht : RootTrace m K)

abbrev reduced := (residue V.D).mapMatrix U.P

def bars : Frame U.reduced ι where
  U := U.basis.U.map (residue V.D)
  L := U.basis.L.map (residue V.D)
  ul := by rw [← Matrix.map_mul,U.basis.ul]; rfl
  lu := by rw [← Matrix.map_mul,U.basis.lu]; exact map_one (residue V.D).mapMatrix

omit [Fact p.Prime] [CharZero V.D] in
theorem base_change (V : Curves.Valuation.{u} p) {I : Type u} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) :
    (residue V.D).mapMatrix ((Int.castRingHom V.D).mapMatrix M) =
      (Int.castRingHom (ResidueField V.D)).mapMatrix M := by
  ext i j
  exact map_intCast (residue V.D) (M i j)

theorem pairing : (U.original T ht).pairing.val =
    U.bars.Uᵀ * (formAt (ResidueField V.D) C.Q).val * U.bars.U := by
  have hc : (residue V.D).mapMatrix (formAt V.D C.Q).val = (formAt (ResidueField V.D) C.Q).val :=
    base_change V C.Q.val
  change (U.basis.Uᵀ * (formAt V.D C.Q).val * U.basis.U).map (residue V.D) = _
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,← hc]
  rfl

theorem on_loops {A : Loops C π} (h : A.realizes T) (g : A.Δ) :
    ((U.original T ht).reduction (A.j g)).val =
      U.bars.L * bettiAt (ResidueField V.D) A.r g * U.bars.U := by
  have hb : (residue V.D).mapMatrix (bettiAt V.D A.r g) = bettiAt (ResidueField V.D) A.r g :=
    base_change V (A.r g)
  change (U.basis.L * T.r (A.j g) * U.basis.U).map (residue V.D) = _
  rw [Matrix.map_mul,Matrix.map_mul,h,← hb]
  rfl

end Projected
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.FullFromBettiMonodromy
section


/-! # One geometric loop for both residue field isometries -/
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
variable {C : Betti m K} {ω : AlgebraicClosure K} {u : (world V)ˣ}
    {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

open Isometries

theorem full [CharZero V.D] {ℓ : ℕ} [Fact ℓ.Prime] {W : Curves.Valuation.{u} ℓ}
    [CharZero W.D] {a : (world W)ˣ} {ha : IsPrimitiveRoot a m}
    (ht : RootTrace m K) (U : Projected C V hω hu ι) (U' : Projected C W hω ha ι)
    {T : Etale C π V} {T' : Etale C π W} {A : Loops C π} (h : A.realizes T) (h' : A.realizes T')
    (s : BettiSurjective C.Q (both U.reduced U'.reduced) A.r) :
    Full π (U.original T ht).reduction (U.original T ht).pairing
      (U'.original T' ht).reduction (U'.original T' ht).pairing := by
  rintro ⟨b,hb⟩ ⟨c,hc⟩
  rw [U.pairing T ht] at hb
  rw [U'.pairing T' ht] at hc
  obtain ⟨t,ht₁,ht₂⟩ := s.separate
    (from_coordinates U.bars _ _ hb) (from_coordinates U'.bars _ _ hc)
  refine ⟨A.j t,A.geo t,Units.ext ?_,Units.ext ?_⟩
  · rw [U.on_loops T ht h]
    exact back_to_coordinates U.bars ht₁
  · rw [U'.on_loops T' ht h']
    exact back_to_coordinates U'.bars ht₂

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RealFrobeniusBeforeProjection
section


/-! # Smooth proper base change on the common Betti model before cutting -/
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
variable {C : Betti m K} {ω : AlgebraicClosure K} {u : (world V)ˣ}
    {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
variable [NumberField K] [CharZero V.D] (T : Etale C π V) (Z : LinePaths π m)

def Etale.specialize (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        (∀ w, Above w z.v → ∀ g, InertiaAt w g → T.r (Z.path Y x hx g) = 1) ∧
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Fibre m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (T.action (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ (C.stalk (world V)).act (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective))
              hω g)))



theorem Etale.all (ht : RootTrace m K) (U : Projected C V hω hu ι) (h : T.specialize Z hω) :
    (U.component T ht).allDegrees Z := by
  intro L _ _ _ Y hr x hx
  obtain ⟨S,hS,hs⟩ := h Y hr x hx
  refine ⟨S,hS,fun z hz ↦ ⟨?_,(hs z hz).2⟩⟩
  intro w hw g hg
  change (toWorld V).mapMatrix (T.r (Z.path Y x hx g)) = 1
  rw [(hs z hz).1 w hw g hg,map_one]

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.IntegralRealPencilAtOnePrime
section



/-! # The full integral action of the real pencil at a single rational prime -/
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

/-- A single integral realization on the chosen Betti basis, with the
cyclotomic power on the untwisted cup product. -/
structure PrimeAction (G : Loops C π) (p : ℕ) [Fact p.Prime] where
  s : Γ →* Matrix C.W C.W ℤ_[p]
  continuous : ∀ i j, Continuous fun g ↦ s g i j
  commutes : ∀ g, s g * (Int.castRingHom ℤ_[p]).mapMatrix C.J =
    (Int.castRingHom ℤ_[p]).mapMatrix C.J * s g
  natural : ∀ g d b, Coordinates (π g) d b →
    s g * (Int.castRingHom ℤ_[p]).mapMatrix (C.a d) =
      (Int.castRingHom ℤ_[p]).mapMatrix (C.a b) * s g
  sim : ∀ g, (s g)ᵀ * (Int.castRingHom ℤ_[p]).mapMatrix C.Q.val * s g =
    ((epsilon K p (π g)) ^ ((2:ℤ)-m)).val • (Int.castRingHom ℤ_[p]).mapMatrix C.Q.val
  pull : ∀ t, s (G.j t) = (Int.castRingHom ℤ_[p]).mapMatrix (G.r t)

namespace PrimeAction
open CharacterPair.IntegralStalk
variable (T : PrimeAction G p)

def extend (V : Curves.Valuation.{u} p) (κ : ℤ_[p] →+* V.D) : Etale C π V where
  κ := κ
  r := κ.mapMatrix.toMonoidHom.comp T.s
  commutes g := by
    have h := congrArg κ.mapMatrix (T.commutes g)
    rw [map_mul,map_mul,integral_matrix] at h
    exact h
  natural g d b he := by
    have h := congrArg κ.mapMatrix (T.natural g d b he)
    rw [map_mul,map_mul,integral_matrix,integral_matrix] at h
    exact h
  sim g := by
    have h := congrArg κ.mapMatrix (T.sim g)
    rw [map_mul,map_mul,scale_matrix,integral_matrix,extended_multiplier] at h
    exact h
  continuous := finite_precision κ T.s T.continuous

theorem realizes (κ : ℤ_[p] →+* V.D) : G.realizes (T.extend V κ) := by
  intro g
  change κ.mapMatrix (T.s (G.j g)) = _
  rw [T.pull,integral_matrix]
  rfl

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RationalFrobeniusInTheBettiBasis
section



/-! # Rational matrices in the original integral basis and their extensions -/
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

namespace Betti

def symmetryMatrix (C : Betti m K) (g : Bool × diagonals m (AlgebraicClosure K)) :=
  if g.1 then C.a g.2 else C.J * C.a g.2

theorem symmetry_image (C : Betti m K) {E : Type u} [Field E] (i : ℚ_[p] →+* E)
    (g : Bool × diagonals m (AlgebraicClosure K)) :
    i.mapMatrix ((Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix g)) =
      (C.stalk E).act g := by
  have hi (M : Matrix C.W C.W ℤ) :
      i.mapMatrix ((Int.castRingHom ℚ_[p]).mapMatrix M) = (Int.castRingHom E).mapMatrix M :=
    Matrix.ext fun j k ↦ map_intCast i (M j k)
  rw [hi,symmetryMatrix,Mirror.Stalk.act]
  split
  · rfl
  rw [map_mul]
  rfl
end Betti

namespace PrimeAction
variable (T : PrimeAction G p) [CharZero V.D] (κ : ℤ_[p] →+* V.D)

def rational (g : Γ) := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (T.s g)

def intoClosure : ℚ_[p] →+* world V := (base V).comp (rationalScalar κ)

theorem scalar_apply (x : ℤ_[p]) :
    intoClosure κ (algebraMap ℤ_[p] ℚ_[p] x) = toWorld V (κ x) :=
  congrArg (base V) (IsFractionRing.lift_algebraMap
    (g := (algebraMap V.D (FractionRing V.D)).comp κ)
    ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x)

theorem rational_image (g : Γ) :
    (intoClosure κ).mapMatrix (T.rational g) = (T.extend V κ).action g :=
  Matrix.ext fun i j ↦ scalar_apply κ (T.s g i j)

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.TwoPrimesOnOneBettiStalk
section


/-! # Two realizations of the real pencil and their common geometric monodromy -/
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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive IntegralSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π) (T : Etale C π V) (T' : Etale C π W)
    (c : G.realizes T) (c' : G.realizes T')
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (U : Projected C V hω ha ι) (U' : Projected C W hω hb ι)
    (s : BettiSurjective C.Q (both U.reduced U'.reduced) G.r)
    (h₁ : T.specialize Z hω) (h₂ : T'.specialize Z hω)
    (hl : (U'.original T' ht).placeLaws Z B A)

def IntegralFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → ∀ ht : RootTrace m K, IntegralSystems B A p ℓ m K ι ht

theorem IntegralFamilies.local_systems (e : IntegralFamilies B A) : LocalFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases e hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ C G T T' c c' hω hu hv U U' s h₁ h₂ hlocal =>
    exact .sheaves V W hV π hπ Z hZ (U.original T hz) (U'.original T' hz)
      (full hz U U' c c' s) hω hu hv (U.component T hz) (U'.component T' hz)
      (T.all Z hz U h₁) (T'.all Z hz U' h₂) hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.GoodFibresOverTheRationalField
section



/-! # From smooth proper cohomology over the rational p-adic field to the chosen local realization -/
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

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField

namespace PrimeAction
variable (T : PrimeAction G p) (Z : LinePaths π m)

/-- The graded fixed point comparison is over the rational p-adic field.
No choice of a residual field or of an embedding into the coefficient closure is used. -/
def at_good (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        (∀ w, Above w z.v → ∀ g, InertiaAt w g → T.s (Z.path Y x hx g) = 1) ∧
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.RationalFibre m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (T.rational (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem good [CharZero V.D] (κ : ℤ_[p] →+* V.D) {hω : IsPrimitiveRoot ω m}
    (h : T.at_good Z hω) : (T.extend V κ).specialize Z hω := by
  intro L _ _ _ Y hr x hx
  obtain ⟨S,hS,hs⟩ := h Y hr x hx
  refine ⟨S,hS,fun z hz ↦ ⟨?_,?_⟩⟩
  · intro w hw g hg
    change κ.mapMatrix (T.s (Z.path Y x hx g)) = 1
    rw [(hs z hz).1 w hw g hg,map_one]
  intro t
  obtain ⟨R⟩ := (hs z hz).2 t
  have he := R.push (intoClosure κ)
  simp only [T.rational_image,Betti.symmetry_image] at he
  exact ⟨he⟩

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.IntegralLineSections
section


/-! # Sections of the pencil with the boundary diagram stated independently of cohomology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}



open Coefficient Crystalline
variable {B : Rings.{u}}
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def IntegralSections (B : Rings.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    {A : Generators pr} (M : IntegralModel (quadraticSign Q d) pr) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.moving J ht' (algebraMap H K t) ∧ R.moving J ht' (algebraMap H K t) ∧
        R.HodgeComparison J (algebraMap N K ζ) ∧
        R.smoothAt J B (algebraMap H K t) ∧
        M.charts A D.m ℓ ha J (algebraMap H K t)

omit [NumberField N] in
theorem IntegralSections.equivariant {A : Generators pr} {X : Middle.Descent A R}
    {M : IntegralModel (quadraticSign Q d) pr} {ha : A.w (A.a^D.m) = 1}
    (a : IntegralSections B hn P e hz T R M ha) (Y : M.Lisse R) :
    EquivariantSections B hn P e hz T R X := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hK hs t ht
  obtain ⟨a₁,a₂,b,c,f⟩ := a w z Q' hr hK hs t ht
  exact ⟨a₁,a₂,b,c,Y.boundary X ha f⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.PencilOverIntegralBase
section


/-! # Integral models for the auxiliary realization of the pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive IntegralActions (B : Rings.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (C : Betti A e hz) (types : C.LocalTypes)
    (T : EtaleStalk C (quadraticSign Q d) k 2)
    (R : EtaleStalk C (quadraticSign Q d) k₁ ℓ)
    (ot : T.middle.atOrigin Q P hz) (oh : R.middle.atOrigin Q P hz)
    (M : IntegralModel (quadraticSign Q d) pr) (Y : M.Lisse R.middle)
    (ha : A.w (A.a^D.m) = 1)
    (points : IntegralSections B hn P e hz T.middle R.middle M ha)

def IntegralFamilies (B : Rings.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        IntegralActions B Q hn d hz e k ℓ hd k₁

theorem IntegralActions.pencil (h : IntegralActions B Q hn d hz e k ℓ hd k₁) :
    EquivariantActions B Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A C types T R ot oh M Y ha points =>
    exact .sheaves pr cont P classify A C types T R ot oh (points.equivariant Y)

theorem IntegralFamilies.pencil (h : IntegralFamilies B) : EquivariantFamilies B := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).pencil⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.JointMatrices
section



/-! # The finite-image implications with matrix-level hypotheses -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

def OddMatrices (A₀ : Spectra.{u}) (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), MatrixObligation A₀ E L Y

def DyadicMatrices (A₀ : Spectra.{u}) (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        MatrixObligation A₀ E L Y


variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (G : OddMatrices A₀ E L) (H : DyadicMatrices A₀ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (D₀ : SymplecticConstruction A₀) (D₁ : DyadicFamilies Λ A₀)
    (M : Specialization.Approximation.{u})


include L T C A S T₀ D₀ D₁ M G H

theorem torsion_from_matrices : Torsion.{u,u} := by
  apply torsion_of_construction E L T A₀ C _ _ Λ A S T₀ D₀ D₁ M
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact MatrixObligation.jacquet A₀ E L (G p n hp hn F hF hf φ c hc U V P Y)
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact MatrixObligation.jacquet A₀ E L (H p n hp hn F hF hf φ c hc U V P Z hi hr Y)

theorem away_from_matrices : Unramified.{u,u} :=
  away (torsion_from_matrices E L T A₀ C G H Λ A S T₀ D₀ D₁ M)

end BUFM.PositiveBG

end
end


-- Positive.TransportWeightZeroFlag
section


/-! # Transport of the ordinary flag to a conjugate representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {r s : GK K →* GL ι E} {j₁ : ℤ_[ℓ] →+* E}

omit [NumberField K] [CharZero E] [IsAlgClosed E] in
theorem change_basis (h : OrdinaryAtZero j₁ s) (P : GL ι E)
    (hp : ∀ g, P * r g * P⁻¹ = s g) : OrdinaryAtZero j₁ r := by
  intro v
  obtain ⟨X,a,hx,hy⟩ := h v
  have he (g : GK K) : (P⁻¹ * X).inv * (r g).val * (P⁻¹ * X).val =
      X.inv * (s g).val * X.val := by
    rw [← hp]
    change (X.inv * P.val) * (r g).val * (P.inv * X.val) =
      X.inv * (P.val * (r g).val * P.inv) * X.val
    simp only [Matrix.mul_assoc]
  refine ⟨P⁻¹ * X,a,fun g i j h ↦ ?_,fun g hg i ↦ ?_⟩
  · rw [he]
    exact hx g i j h
  rw [he]
  exact hy g hg i

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.UnramifiedOrdinaryCompanion
section




/-! # An ordinary Galois realization at level prime to the auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

/-- A semisimple automorphic realization and an integral stable lattice
    in it. The ordinary filtration is on the automorphic realization.
    The automorphic level is prime to the coefficient characteristic. -/
structure Companion (S : Space B) (α : ℤ_[ℓ] →+* V₁.D) (t : GK K →* GL ι ℤ_[ℓ]) where
  P : ParameterData K ι B.C
  π : B.real P
  level : S.level ℓ P
  e : Closure V₁.D ≃+* B.C
  c : Coefficient.Comparison V₁.D
  r : GK K →* GL ι (Closure V₁.D)
  associated : letI := Valued.mk' c.A.valuation
               AutomorphicAt P ℓ e.toRingHom r
  ordinary : OrdinaryExponents (fieldInc α) r
  X : GL ι (Closure V₁.D)
  equal : ∀ g, X * r g * X⁻¹ = extended α t g

theorem companion (C : Chebotarev K) (hd : S.Top D) (hm : S.Multiplicity) (hg : RealComparison B A)
    (h : D.OrdinaryWitness t) (hr : RealBase K) (hl : 2 < ℓ) (α : ℤ_[ℓ] →+* V₁.D) :
    Nonempty (Companion S α t) := by
  obtain ⟨c⟩ := comparison_exists V₁.D
  let e := c.j.symm.trans B.complex.symm
  obtain ⟨P,hP,hU,hc⟩ := cusp S hd hm h hr hl α e
  letI := Valued.mk' c.A.valuation
  have he : AlgebraicComparison (fieldInc α) e.toRingHom := .localField V₁ α c e
  obtain ⟨r,hb,_⟩ := hg hr he hP
  obtain ⟨X,hX⟩ := identify C h c hc hb
  have ht : OrdinaryAtZero (fieldInc α) (extended α t) := ordinary_split h.localType _
  exact ⟨P,hP,hU,e,c,r,hb,ordinary_order.mp (change_basis ht X hX),X,hX⟩

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end
