import CoreBatch00561
import Packed743.B0069
import CoreBatch10433


-- Extended755.E338
section



/-! # Galois covariance of a family of symmetries on a finite fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

namespace FibreAtZero
variable (Z : FibreAtZero P p a W)

variable {I : Type*} {H : Type u}


theorem eval_determines {g : GK L} {x y : W → ZMod (p^a)}
    (h : ∀ b, actOn g (Z.eval b x) = Z.eval b y) :
    Z.perm g x = y :=
  Z.separated fun b ↦ (Z.eval_smul g x b).symm.trans (h b)

theorem family_iff [Finite H] {c : I → H → AlgebraicClosure L} {A : H → Matrix W W ℤ} :
    Z.family c A ↔ ∀ (g : GK L) (v w : H), (∀ i, actOn g (c i v) = c i w) →
      ∀ x : W → ZMod (p^a), Z.perm g ((Int.castRingHom _).mapMatrix (A v) *ᵥ x) =
        (Int.castRingHom _).mapMatrix (A w) *ᵥ Z.perm g x := by
  constructor
  · exact fun d g _ _ h ↦ Z.natural d g h
  intro h b
  apply FibrePolynomial.adjoin_iff.mpr
  rintro ⟨v,x⟩ ⟨w,y⟩ σ hσ
  let g : GK L := σ
  have hx : Z.perm g x = y := Z.eval_determines fun b ↦ hσ _ (Or.inr ⟨b,rfl⟩)
  have hv : ∀ i, actOn g (c i v) = c i w := fun i ↦ hσ _ (Or.inl ⟨i,rfl⟩)
  change actOn g (Z.eval b ((Int.castRingHom _).mapMatrix (A v) *ᵥ x)) =
    Z.eval b ((Int.castRingHom _).mapMatrix (A w) *ᵥ y)
  rw [Z.eval_smul,h g v w hv,hx]
end FibreAtZero
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E339
section



/-! # Regularity on the whole Tate torsor from the cup product multiplier -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

namespace FibreAtZero
variable (Z : FibreAtZero P p a W)

variable {I : Type*} {H : Type u}


theorem generator_determines {ζ : AlgebraicClosure L} (hζ : IsPrimitiveRoot ζ (p^a))
    {g : GK L} {u v : (ZMod (p^a))ˣ} (h : actOn g (ζ ^ u.val.val) = ζ ^ v.val.val) :
    cycloAt p a g * u = v := by
  have hg : actOn g ζ = ζ ^ (cycloAt p a g).val.val :=
    CyclotomicCharacter.spec p (actOn g).toRingEquiv ζ hζ.pow_eq_one
  apply Units.ext
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [Units.val_mul,ZMod.val_mul,← h]
  rw [map_pow,hg,← pow_mul]
  exact (congrArg (fun d ↦ ζ ^ ((cycloAt p a g).val.val * u.val.val % d))
    hζ.eq_orderOf).trans (pow_mod_orderOf _ _)
end FibreAtZero
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

namespace FibreAtZero
variable (Z : FibreAtZero P p a W)

variable {I : Type*} {H : Type u}


theorem algebraicCup_iff (ha : 0 < a) {s : ℤ} {J : Matrix W W ℤ} :
    Z.algebraicCup s J ↔ ∀ (g : GK L) (x y : W → ZMod (p^a)),
      cupValue J (Z.perm g x) (Z.perm g y) =
        PadicInt.toZModPow a ((epsilon L p g) ^ s).val * cupValue J x y := by
  constructor
  · exact Z.multiplier ha
  intro h
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure L) (p^a)
  refine ⟨ζ,hζ,FibrePolynomial.adjoin_iff.mpr ?_⟩
  rintro ⟨u,x,y⟩ ⟨v,z,t⟩ σ hσ
  let g : GK L := σ
  have hu : cycloAt p a g * u = v :=
    generator_determines hζ (hσ _ (Or.inl (Set.mem_singleton _)))
  have hx : Z.perm g x = z := Z.eval_determines fun b ↦ hσ _ (Or.inr (Or.inl ⟨b,rfl⟩))
  have hy : Z.perm g y = t := Z.eval_determines fun b ↦ hσ _ (Or.inr (Or.inr ⟨b,rfl⟩))
  have hχ : PadicInt.toZModPow a ((epsilon L p g) ^ s).val = (cycloAt p a g ^ s).val :=
    congrArg Units.val (map_zpow (Units.map (PadicInt.toZModPow a).toMonoidHom)
      (epsilon L p g) s)
  subst v z t
  simp only [normalizedCup,map_natCast,h g,hχ,mul_zpow,_root_.mul_inv_rev,Units.val_mul]
  rw [mul_assoc,← mul_assoc (↑((cycloAt p a g ^ s)⁻¹) : ZMod (p^a)),Units.inv_mul,one_mul]
end FibreAtZero
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E342
section




/-! # The symmetry on each finite level from rational covariance -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

namespace AdditiveTower
variable (Z : AdditiveTower P p W)

variable {I : Type*} {H : Type u}


def covariance (c : I → H → AlgebraicClosure L) (A : H → Matrix W W ℤ) : Prop :=
  ∀ (g : GK L) (v w : H), (∀ i, actOn g (c i v) = c i w) →
    Z.tower.fermat.rationalAction g * (Int.castRingHom _).mapMatrix (A v) =
      (Int.castRingHom _).mapMatrix (A w) * Z.tower.fermat.rationalAction g

theorem perm_at (g : GK L) (ha : 0 < a) (x : W → ZMod (p^a)) :
    (Z.tower.atLevel a ha).perm g x = Z.tower.fermat.r a g *ᵥ x := by
  change _ = Z.tower.matrices a g *ᵥ x
  rw [Z.tower.positive ha]
  exact FibreAtZero.apply _ _ _

theorem action_iff [Finite H] {c : I → H → AlgebraicClosure L} {A : H → Matrix W W ℤ} :
    Z.action c A ↔ Z.covariance c A := by
  constructor
  · intro d g v w h
    exact (Z.tower.fermat.rational_intertwining g _ _).mpr
      (Z.tower.commutes (Z.respects d g h))
  intro d n hn
  apply (Z.tower.atLevel n hn).family_iff.mpr
  intro g v w h x
  have e := (Z.tower.fermat.rational_intertwining g _ _).mp (d g v w h) n
  rw [Z.perm_at,Z.perm_at,mulVec_mulVec,mulVec_mulVec,e]
end AdditiveTower
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E343
section



/-! # The Tate torsor at all precisions from the rational similitude -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

namespace AdditiveTower
variable (Z : AdditiveTower P p W)

variable {I : Type*} {H : Type u}


/-- The multiplier on rational cohomology of the fibre at zero. -/
def cupCovariance (J : Matrix W W ℤ) : Prop :=
  ∀ g : GK L,
    (Z.tower.fermat.rationalAction g)ᵀ * (Int.castRingHom _).mapMatrix J *
       Z.tower.fermat.rationalAction g =
      (algebraMap ℤ_[p] ℚ_[p] ((epsilon L p g) ^ ((2:ℤ)-m)).val) •
        (Int.castRingHom ℚ_[p]).mapMatrix J

theorem tate_iff {J : Matrix W W ℤ} : Z.tate J ↔ Z.cupCovariance J := by
  constructor
  · intro d g
    exact (Z.tower.fermat.rational_pairing g J _).mpr
      (Z.tower.cup (Z.pairing d) g)
  intro d n hn
  apply ((Z.tower.atLevel n hn).algebraicCup_iff hn).mpr
  intro g x y
  rw [Z.perm_at,Z.perm_at]
  exact (Z.tower.fermat.rational_pairing g J _).mp (d g) n x y
end AdditiveTower
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E344
section



/-! # The same odd covers from rational covariance at zero -/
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
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

structure OddCovariant (C : PointedLine L D.m) (S : RootLoops C.pr D.m)
    (O : Operators e hz) (Q : FieldView L N) (p : ℕ) [Fact p.Prime]
    extends AdditiveTower C p O.W where
  integral : toAdditiveTower.tower.overGround
  circles : toAdditiveTower.tower.actsOnCircles S.circles O.circleMatrix
  diagonal : toAdditiveTower.covariance
    (fun i (z : Slots (labels D e) → rootsOfUnity D.m N) ↦ Q.subfield (z i).val.val) O.a
  cup : toAdditiveTower.cupCovariance O.J.val

def OddCovariant.regular (Z : OddCovariant C S O Q p) : OddCovers C S O Q p where
  toAdditiveTower := Z.toAdditiveTower
  integral := Z.integral
  circles := Z.circles
  diagonal := Z.action_iff.mpr Z.diagonal
  cup := Z.tate_iff.mpr Z.cup

def OddCovers.covariant (Z : OddCovers C S O Q p) : OddCovariant C S O Q p where
  toAdditiveTower := Z.toAdditiveTower
  integral := Z.integral
  circles := Z.circles
  diagonal := Z.action_iff.mp Z.diagonal
  cup := Z.tate_iff.mp Z.cup
end CharacterPair
end BUFM.PositiveBG
end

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
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine


def OddCovariant.full (Z : OddCovariant C S O Q p) : OddTower C S O Q p :=
  Z.regular.full

def OddCovariant.equiv : OddCovariant C S O Q p ≃ OddCovers C S O Q p where
  toFun := OddCovariant.regular
  invFun := OddCovers.covariant
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField N] in
theorem OddCovariant.same_tower (Z : OddCovers C S O Q p) :
    Z.covariant.full = Z.full := rfl

omit [NumberField N] in
theorem OddCovariant.exists_iff (f : OddTower C S O Q p → Prop) :
    (∃ Z : OddCovariant C S O Q p, f Z.full) ↔ (∃ Z : OddCovers C S O Q p, f Z.full) := by
  exact ⟨fun ⟨Z,h⟩ ↦ ⟨Z.regular,h⟩,fun ⟨Z,h⟩ ↦ ⟨Z.covariant,h⟩⟩
end CharacterPair
end BUFM.PositiveBG
end
end
