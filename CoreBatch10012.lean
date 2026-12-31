import CoreBatch10005
import CoreBatch00331
import BUFM.UnramifiedLayers
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.ClopenNhdofOne


-- Positive.RootsOfUnityInTheGeometricGenericField
section


/-! # All roots of unity in the geometric generic field come from the constants -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

abbrev constants := (algebraMap F (AlgebraicClosure F)).comp j₀

theorem fixed_constant (g : GK F) (x : AlgebraicClosure K) :
    actOn g (constants j₀ x) = constants j₀ x := (actOn g).commutes _

theorem roots_from_constants [CharZero K] (i : Level w) (h : r ^ i.degree = 1) :
    ∃ b : rootsOfUnity i.degree (AInt K), constants j₀ b.val.val.val = r := by
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) i.degree
  obtain ⟨m,_,hm⟩ := (hξ.map_of_injective (constants j₀).injective).eq_pow_of_pow_eq_one h
  have h₁ : (ξ^m)^i.degree = 1 := by rw [pow_right_comm,hξ.pow_eq_one,one_pow]
  have hi : IsIntegral ℤ (ξ^m) := IsIntegral.of_pow (NeZero.pos i.degree)
    (h₁.symm ▸ isIntegral_one)
  let b : AInt K := ⟨_,hi⟩
  refine ⟨rootsOfUnity.mkOfPowEq b (Subtype.ext h₁),?_⟩
  change constants j₀ (ξ^m) = r
  rw [map_pow,hm]

theorem parameter_root_ne (ha : a ≠ 0) (i : Level w)
    (h : r ^ i.degree = algebraMap F _ a) : r ≠ 0 := by
  intro e
  rw [e,zero_pow (NeZero.ne _)] at h
  exact ha ((algebraMap F (AlgebraicClosure F)).injective (h.symm.trans (map_zero _).symm))

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.RotationOfEveryRootByTheSameRootOfUnity
section


/-! # The same multiplier acts on every point of a radical fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

variable [CharZero K]

theorem differ_by_constant (ha : a ≠ 0) (i : Level w)
    (hr : r^i.degree = algebraMap F _ a) (hy : y^i.degree = algebraMap F _ a) :
    ∃ b : rootsOfUnity i.degree (AInt K), y = r * constants j₀ b.val.val.val := by
  have h : (y/r)^i.degree = 1 := by
    rw [div_pow,hy,← hr,div_self (pow_ne_zero _ (parameter_root_ne ha i hr))]
  obtain ⟨b,hb⟩ := roots_from_constants j₀ i h
  exact ⟨b,by rw [hb,mul_div_cancel₀ _ (parameter_root_ne ha i hr)]⟩

theorem all_rotated (ha : a ≠ 0) (i : Level w) (g : GK F)
    (hr : r^i.degree = algebraMap F _ a) (hy : y^i.degree = algebraMap F _ a)
    (b : rootsOfUnity i.degree (AInt K))
    (h : actOn g r = r * constants j₀ b.val.val.val) :
    actOn g y = y * constants j₀ b.val.val.val := by
  obtain ⟨c,rfl⟩ := differ_by_constant j₀ ha i hr hy
  rw [map_mul,fixed_constant,h,mul_right_comm]

theorem exists_rotation (ha : a ≠ 0) (i : Level w) (g : GK F) :
    ∃ b : rootsOfUnity i.degree (AInt K),
      ∀ r : AlgebraicClosure F, r^i.degree = algebraMap F _ a →
        actOn g r = r * constants j₀ b.val.val.val := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
    (NeZero.pos i.degree)
  have hg : (actOn g r)^i.degree = algebraMap F _ a := by
    rw [← map_pow,hr,AlgEquiv.commutes]
  obtain ⟨b,hb⟩ := differ_by_constant j₀ ha i hr hg
  exact ⟨b,fun _ hy ↦ all_rotated j₀ ha i g hr hy b hb⟩

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.KummerCharactersOfTheGeometricParameter
section


/-! # The Kummer characters of a single geometric parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

variable [CharZero K] (ha : a ≠ 0)

def multiplier (i : Level w) (g : GK F) :=
  (exists_rotation j₀ ha i g).choose

theorem acts (i : Level w) (g : GK F) (hr : r^i.degree = algebraMap F _ a) :
    actOn g r = r * constants j₀ (multiplier j₀ ha i g).val.val.val :=
  (exists_rotation j₀ ha i g).choose_spec r hr

omit [CharZero K] in
include ha in
theorem cancel_root (i : Level w) (hr : r^i.degree = algebraMap F _ a)
    {b c : rootsOfUnity i.degree (AInt K)}
    (h : r * constants j₀ b.val.val.val = r * constants j₀ c.val.val.val) : b = c :=
  rootsOfUnity.coe_injective (Subtype.ext
    ((constants j₀).injective (mul_left_cancel₀ (parameter_root_ne ha i hr) h)))

def kummer (i : Level w) : GK F →* rootsOfUnity i.degree (AInt K) where
  toFun := multiplier j₀ ha i
  map_one' := by
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
      (NeZero.pos i.degree)
    apply cancel_root j₀ ha i hr
    rw [← acts j₀ ha i 1 hr]
    change r = r * constants j₀ 1
    rw [map_one,mul_one]
  map_mul' := by
    intro g h
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
      (NeZero.pos i.degree)
    apply cancel_root j₀ ha i hr
    rw [← acts j₀ ha i (g*h) hr]
    change actOn g (actOn h r) = r * constants j₀
      ((multiplier j₀ ha i g).val.val.val * (multiplier j₀ ha i h).val.val.val)
    rw [acts j₀ ha i h hr,map_mul,fixed_constant,acts j₀ ha i g hr,map_mul,mul_assoc]

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.CompatibilityOfTheGenericKummerCharacters
section



/-! # Compatibility and continuity of all the generic Kummer characters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

variable [CharZero K] (ha : a ≠ 0)

theorem evaluate (i : Level w) (g : GK F) (hr : r^i.degree = algebraMap F _ a) :
    actOn g r = r * constants j₀ (kummer j₀ ha i g).val.val.val := acts j₀ ha i g hr

theorem power (i j : Level w) (n : ℕ) (h : j.degree = n*i.degree) (g : GK F) :
    (kummer j₀ ha i g).val.val.val = (kummer j₀ ha j g).val.val.val ^ n := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
    (NeZero.pos j.degree)
  have hs : (r^n)^i.degree = algebraMap F _ a := by rw [← pow_mul,← h,hr]
  apply (constants j₀).injective
  apply mul_left_cancel₀ (parameter_root_ne ha i hs)
  rw [← evaluate j₀ ha i g hs,map_pow,map_pow,evaluate j₀ ha j g hr,mul_pow]

theorem locally_constant (i : Level w) : IsLocallyConstant (kummer j₀ ha i) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
    (NeZero.pos i.degree)
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro b
  have h : (kummer j₀ ha i) ⁻¹' {b} = (fun g : GK F ↦ actOn g r) ⁻¹'
      {r * constants j₀ b.val.val.val} := by
    ext g
    change kummer j₀ ha i g = b ↔ actOn g r = _
    rw [evaluate j₀ ha i g hr]
    exact ⟨fun e ↦ by rw [e],fun e ↦ cancel_root j₀ ha i hr e⟩
  rw [h]
  exact NormSymbol.radical_lc r _

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.SurjectiveKummerCharactersOfAUniformizer
section


/-! # Each Kummer character of a uniformizer is surjective -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

variable [CharZero K] (ha : a ≠ 0)

omit [CharZero K] in
theorem unit_power (i : Level w) (b : rootsOfUnity i.degree (AInt K)) :
    (constants j₀ b.val.val.val) ^ i.degree = 1 := by
  rw [← map_pow]
  have h : b.val.val ^ i.degree = 1 := by
    rw [← Units.val_pow_eq_pow_val,show b.val^i.degree = 1 from b.property]
    rfl
  rw [show b.val.val.val^i.degree = 1 from congrArg Subtype.val h,map_one]

theorem kummer_surjective {ha : a ≠ 0} (hz : Irreducible z) (he : a = algebraMap R F z)
    (i : Level w) : Function.Surjective (kummer j₀ ha i) := by
  intro b
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
    (NeZero.pos i.degree)
  have hy : (r * constants j₀ b.val.val.val)^i.degree = algebraMap F _ a := by
    rw [mul_pow,hr,unit_power,mul_one]
  obtain ⟨g,hg⟩ := transitive_parameter hz (NeZero.ne i.degree) r
    (r * constants j₀ b.val.val.val) (hr.trans (congrArg _ he)) (hy.trans (congrArg _ he))
  exact ⟨g,cancel_root j₀ ha i hr ((evaluate j₀ ha i g hr).symm.trans hg)⟩

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.TheCompactQuotientCutOutByTheRadicalCovers
section



/-! # The compact quotient cut out by the radical covers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

variable [CharZero K] (ha : a ≠ 0)

def family (w : RootIdeal K) :
    GK F →* (∀ i : Level w, rootsOfUnity i.degree (AInt K)) :=
  Pi.monoidHom (kummer j₀ ha)

abbrev GroupAt (w : RootIdeal K) := GK F ⧸ (family j₀ ha w).ker

def proj (w : RootIdeal K) := QuotientGroup.mk' (family j₀ ha w).ker

theorem proj_surj (w : RootIdeal K) : Function.Surjective (proj j₀ ha w) :=
  QuotientGroup.mk'_surjective _

theorem compact [CharZero F] (w : RootIdeal K) : CompactSpace (GroupAt j₀ ha w) := by
  haveI := compact_galois (K:=F)
  infer_instance

def coord (i : Level w) : GroupAt j₀ ha w →* rootsOfUnity i.degree (AInt K) :=
  (Pi.evalMonoidHom (fun j : Level w ↦ rootsOfUnity j.degree (AInt K)) i).comp
    (QuotientGroup.kerLift (family j₀ ha w))

theorem coord_proj (i : Level w) (g : GK F) :
    coord j₀ ha i (proj j₀ ha w g) = kummer j₀ ha i g := rfl

theorem coord_inj {b c : GroupAt j₀ ha w} (h : ∀ i, coord j₀ ha i b = coord j₀ ha i c) :
    b = c :=
  QuotientGroup.kerLift_injective _ (funext h)

theorem coord_lc (i : Level w) : IsLocallyConstant (coord j₀ ha i) := by
  intro s
  apply (QuotientGroup.isQuotientMap_mk (family j₀ ha w).ker).isOpen_preimage.mp
  exact locally_constant j₀ ha i s

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.TheNaturalPermutationActionOnEachKummerFibre
section


/-! # Permutation of the specialized roots by geometric rotations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

theorem rotate_one (x : Fibre t i) : rotate x 1 = x :=
  Subtype.ext (mul_one x.val)

theorem rotate_twice (x : Fibre t i) (b c : rootsOfUnity i.degree (AInt K)) :
    rotate (rotate x b) c = rotate x (b*c) :=
  Subtype.ext (mul_assoc x.val b.val.val.val c.val.val.val)

def rotations (t : K) (i : Level w) : rootsOfUnity i.degree (AInt K) →* Equiv.Perm (Fibre t i) where
  toFun b :=
    { toFun := fun x ↦ rotate x b
      invFun := fun x ↦ rotate x b⁻¹
      left_inv := fun x ↦ by simp only [rotate_twice,mul_inv_cancel,rotate_one]
      right_inv := fun x ↦ by simp only [rotate_twice,inv_mul_cancel,rotate_one] }
  map_one' := Equiv.Perm.ext rotate_one
  map_mul' := fun b c ↦ Equiv.Perm.ext fun x ↦ (mul_comm c b ▸ rotate_twice x c b).symm

theorem rotate_lower (h : j.degree = n*i.degree) (x : Fibre t j)
    {b : rootsOfUnity i.degree (AInt K)} {c : rootsOfUnity j.degree (AInt K)}
    (he : b.val.val.val = c.val.val.val ^ n) :
    rotate (restrict x h) b = restrict (rotate x c) h := by
  apply Subtype.ext
  change x.val ^ n * b.val.val.val = (x.val*c.val.val.val)^n
  rw [mul_pow,he]

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.TheSystemOfRadicalCoversFromAGenericUniformizer
section


/-! # The full system of radical covers from the generic uniformizer -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

variable [CharZero K] (ha : a ≠ 0)

def covers (w : RootIdeal K) (hz : Irreducible z) (he : a = algebraMap R F z) (ht : t ≠ 0) :
    Covers (GroupAt j₀ ha w) w t where
  perm i := (rotations t i).comp (coord j₀ ha i)
  continuous i x := (coord_lc j₀ ha i).comp (rotate x)
  connected := by
    intro i x y
    obtain ⟨b,hb⟩ := transitive ht x y
    obtain ⟨g,hg⟩ := kummer_surjective j₀ (ha:=ha) hz he i b
    exact ⟨proj j₀ ha w g,(congrArg (rotate x) hg).trans hb⟩
  deck := by
    intro i g x b
    exact Subtype.ext (mul_right_comm x.val b.val.val.val (coord j₀ ha i g).val.val.val)
  power := by
    intro i j n h g x
    obtain ⟨σ,rfl⟩ := proj_surj j₀ ha w g
    exact rotate_lower h x (b:=kummer j₀ ha i σ) (c:=kummer j₀ ha j σ) (power j₀ ha i j n h σ)
  detects := by
    intro g h heq
    exact coord_inj j₀ ha (fun i ↦ Covers.rotate_free ht (point t i) (heq i _))

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.TwoPullbacksOfTheKummerTorsorsAtTheBoundary
section


/-! # The two pullbacks of the prime-to-residue-characteristic torsors -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    (j₀ : AlgebraicClosure K →+* F)

/-- The punctured base, with one point of each Kummer torsor at
each of the two geometric fibres. Neither a choice compatible in the
degree nor the comparison of the two inertia characters is given. -/
structure Pullbacks (j₀ : AlgebraicClosure K →+* F) (a : F)
    (w : RootIdeal K) (t : K) (sectionMap : GK K →* B₀) (loop : B₀) where
  B : Type u
  [group : Group B]
  generic : GK F →* B
  special : inertia w →* B
  toBase : B →* B₀
  section_eq : ∀ x, toBase (special x) = sectionMap x.val
  χ : ∀ i : Level w, B →* rootsOfUnity i.degree (AInt K)
  separates : ∀ b c, (∀ i, χ i b = χ i c) → b = c
  parameter : ∀ i : Level w, ∃ y : AlgebraicClosure F,
    y ^ i.degree = algebraMap F _ a ∧
    ∀ g : GK F, actOn g y = y * constants j₀ (χ i (generic g)).val.val.val
  inverse : ∀ i : Level w, ∃ r : Fibre t⁻¹ i,
    ∀ x : inertia w, actOn x.val r.val = r.val * (χ i (special x)).val.val.val
  path : B₀
  liftLoop : GK F
  compare : path * toBase (generic liftLoop) = loop * path

attribute [instance] Pullbacks.group

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.FactoringTheGenericMapThroughTheRadicalQuotient
section


/-! # Factorization of the generic map through the prime-to-residue quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    {j₀ : AlgebraicClosure K →+* F}

variable [CharZero K] (ha : a ≠ 0)

namespace Pullbacks
variable (P : Pullbacks j₀ a w t sectionMap loop)

theorem generic_value (i : Level w) (g : GK F) :
    P.χ i (P.generic g) = kummer j₀ ha i g := by
  obtain ⟨r,hr,he⟩ := P.parameter i
  exact cancel_root j₀ ha i hr ((he g).symm.trans (evaluate j₀ ha i g hr))

theorem kernel : (family j₀ ha w).ker ≤ P.generic.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply P.separates
  intro i
  rw [P.generic_value ha,map_one]
  exact congrFun (MonoidHom.mem_ker.mp hg) i

def descend : GroupAt j₀ ha w →* P.B :=
  QuotientGroup.lift (family j₀ ha w).ker P.generic (P.kernel ha)

theorem descend_proj (g : GK F) :
    P.descend ha (proj j₀ ha w g) = P.generic g := rfl

theorem descend_value (b : GroupAt j₀ ha w) (i : Level w) :
    P.χ i (P.descend ha b) = coord j₀ ha i b := by
  obtain ⟨g,rfl⟩ := proj_surj j₀ ha w b
  exact P.generic_value ha i g

end Pullbacks
end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.TheSpecializedInertiaArrowFromOnePointOfEachCover
section


/-! # The arrow from specialized inertia detected on one point of each torsor -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    {j₀ : AlgebraicClosure K →+* F}

variable [CharZero K] (ha : a ≠ 0)

namespace Pullbacks
variable (P : Pullbacks j₀ a w t sectionMap loop)

theorem specializes (x : inertia w) (b : GroupAt j₀ ha w) (ht : t ≠ 0)
    (hb : ∀ (i : Level w) (r : Fibre t⁻¹ i),
      (rotate r (coord j₀ ha i b)).val = actOn x.val r.val) :
    P.descend ha b = P.special x := by
  apply P.separates
  intro i
  obtain ⟨r,hr⟩ := P.inverse i
  rw [P.descend_value]
  exact Covers.rotate_free (inv_ne_zero ht) r (Subtype.ext ((hb i r).trans (hr x)))

variable [CharZero F] [NumberField K]

theorem inertia_arrow (hw : Above w v) (ht : Small v 1 t)
    (hz : Irreducible z) (he : a = algebraMap R F z) :
    ∃ f : inertia w →* GroupAt j₀ ha w,
      (∀ x, P.descend ha (f x) = P.special x) ∧
      ∀ (i : Level w) (x : inertia w) (r : Fibre t⁻¹ i),
        (rotate r (coord j₀ ha i (f x))).val = actOn x.val r.val := by
  haveI := compact j₀ ha w
  let C := covers j₀ ha w hz he (inv_ne_zero ht.1)
  let E := C.deckEquiv (inv_ne_zero ht.1) hw.1
  obtain ⟨τ,d,_,_,hτ⟩ := description hw ht
  let f := E.symm.toMonoidHom.comp ((powMonoidHom d).comp τ)
  have hf (x : inertia w) (i : Level w) (r : Fibre t⁻¹ i) :
      (rotate r (coord j₀ ha i (f x))).val = actOn x.val r.val := by
    have heq : C.deckMap (inv_ne_zero ht.1) (f x) = τ x ^ d :=
      E.apply_symm_apply (τ x ^ d)
    change (C.perm i (f x) r).val = _
    rw [C.on_fibre (inv_ne_zero ht.1)]
    change r.val * ((C.deckMap (inv_ne_zero ht.1) (f x)).val i).val.val.val = _
    rw [heq]
    exact (hτ x i r.val r.prop).symm
  exact ⟨f,fun x ↦ P.specializes ha x (f x) ht.1 (hf x),fun i x ↦ hf x i⟩

end Pullbacks
end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.FromTheTwoKummerPullbacksToTheCommonPuncturedBase
section


/-! # Construction of the section diagram over the common punctured base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

variable {a : F} {r y : AlgebraicClosure F}
    {j₀ : AlgebraicClosure K →+* F}

variable [CharZero K] (ha : a ≠ 0)

namespace Pullbacks
variable (P : Pullbacks j₀ a w t sectionMap loop)

variable [CharZero F] [NumberField K]

include P in
theorem diagram (hw : Above w v) (ht : Small v 1 t)
    (hz : Irreducible z) (he : a = algebraMap R F z) :
    Nonempty (Diagram w t sectionMap loop) := by
  have hn : a ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hz.ne_zero
  obtain ⟨f,hf,hr⟩ := P.inertia_arrow hn hw ht hz he
  exact ⟨{
    B := GroupAt j₀ hn w
    compact := compact j₀ hn w
    C := covers j₀ hn w hz he (inv_ne_zero ht.1)
    toBase := P.toBase.comp (P.descend hn)
    fromInertia := f
    section_eq := fun x ↦ (congrArg P.toBase (hf x)).trans (P.section_eq x)
    fibre := hr
    path := P.path
    liftLoop := proj j₀ hn w P.liftLoop
    compare := P.compare }⟩

end Pullbacks
end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.TheGeometricGenericPointOfTheFormalDisc
section



/-! # The geometric local field and the generic two-fibre comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

abbrev punctured (L : Type u) [Field L] := FractionRing (PowerSeries L)

abbrev localParameter (L : Type u) [Field L] : punctured L :=
  algebraMap (PowerSeries L) _ PowerSeries.X

abbrev localConstants {L : Type u} [Field L] (f : AlgebraicClosure K →+* L) :=
  (algebraMap (PowerSeries L) (punctured L)).comp ((PowerSeries.C L).comp f)

/-- Use the formal parameter on the geometric characteristic zero
disc, with coefficients in an algebraic closure of the fraction field
of the Witt vectors in the geometric comparison. -/
def AtDisc (w : RootIdeal K) (t : K) (sectionMap : GK K →* B₀) (loop : B₀) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (f : AlgebraicClosure K →+* L),
    Nonempty (Pullbacks (localConstants f) (localParameter L) w t sectionMap loop)

theorem AtDisc.diagram [NumberField K] (h : AtDisc w t sectionMap loop)
    (hw : Above w v) (ht : Small v 1 t) : Nonempty (Diagram w t sectionMap loop) := by
  obtain ⟨L,_,_,_,f,⟨P⟩⟩ := h
  haveI : CharZero (PowerSeries L) := (PowerSeries.constantCoeff L).charZero
  haveI : CharZero (punctured L) := IsFractionRing.charZero _
  exact P.diagram hw ht (z:=PowerSeries.X (R:=L)) PowerSeries.X_irreducible rfl

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.DetectingEqualitiesOnFiniteNormalCovers
section



/-! # Detection on the finite normal covers of the integral base -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

abbrev projAt (U : OpenNormalSubgroup H) : H →* H ⧸ U.toSubgroup :=
  QuotientGroup.mk' U.toSubgroup

theorem eq_of_covers {b c : H} (h : ∀ U : OpenNormalSubgroup H, projAt U b = projAt U c) :
    b = c := by
  by_contra hne
  have h₀ : (1 : H) ∈ ({b⁻¹*c} : Set H)ᶜ := by
    intro h₁
    have he : (1 : H) = b⁻¹*c := h₁
    exact hne (inv_mul_eq_one.mp he.symm)
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    isOpen_compl_singleton h₀
  have hmem : b⁻¹*c ∈ U.toSubgroup := QuotientGroup.eq.mp (h U)
  exact (hu hmem) (Set.mem_singleton _)

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.OneGeometricInertiaLiftAndOnePathFromAllFiniteCovers
section


/-! # A single lift and one conjugating path from finite covers -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

def localPermutations (f : G →* H) (a : H) : Prop :=
  ∀ U : OpenNormalSubgroup H, ∃ u : H ⧸ U.toSubgroup, ∃ g : G,
    u * projAt U (f g) = projAt U a * u

theorem localPermutations.path [CompactSpace G] {f : G →* H} {a : H}
    (h : localPermutations f a) (hf : Continuous f) :
    ∃ u : H, ∃ g : G, u * f g = a * u := by
  let d : H × G → H := fun z ↦ (z.1 * f z.2)⁻¹ * (a * z.1)
  have hd : Continuous d :=
    (continuous_fst.mul (hf.comp continuous_snd)).inv.mul
      (continuous_const.mul continuous_fst)
  let S (U : OpenNormalSubgroup H) := d ⁻¹' (U.toOpenSubgroup : Set H)
  have hc (U) : IsClosed (S U) := U.toOpenSubgroup.isClosed.preimage hd
  have hn (U) : (S U).Nonempty := by
    obtain ⟨u,g,hu⟩ := h U
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup u
    refine ⟨(x,g),?_⟩
    change (x * f g)⁻¹ * (a * x) ∈ U.toSubgroup
    apply QuotientGroup.eq.mp
    change projAt U (x * f g) = projAt U (a * x)
    rw [map_mul,map_mul]
    exact hu
  have hs : Directed (· ⊇ ·) S :=
    fun U V ↦ ⟨U ⊓ V,fun _ h₀ ↦ h₀.1,fun _ h₀ ↦ h₀.2⟩
  obtain ⟨U,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    isOpen_univ (Set.mem_univ (1:H))
  haveI : Nonempty (OpenNormalSubgroup H) := ⟨U⟩
  obtain ⟨⟨x,g⟩,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hs hn (fun U ↦ (hc U).isCompact) hc
  exact ⟨x,g,eq_of_covers (fun V ↦ QuotientGroup.eq.mpr (Set.mem_iInter.mp hx V))⟩

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.KummerCoordinatesForOneFiniteCoverAtATime
section


/-! # The two fibres of one finite normal cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 180000

/-- Over a punctured disc a finite normal cover is trivialized by
a single prime-to-residue-characteristic root of the parameter.
The order, the action and the two points may depend on the cover. -/
def FiniteFibres (j₀ : AlgebraicClosure K →+* F) (a : F) (w : RootIdeal K) (t : K)
    (gen : GK F →* H) (sectionMap : GK K →* H) : Prop :=
  ∀ U : OpenNormalSubgroup H, ∃ (i : Level w)
    (θ : rootsOfUnity i.degree (AInt K) →* H ⧸ U.toSubgroup)
    (y : AlgebraicClosure F) (r : Fibre t⁻¹ i),
    y ^ i.degree = algebraMap F _ a ∧
    (∀ g : GK F, ∃ b : rootsOfUnity i.degree (AInt K),
      actOn g y = y * constants j₀ b.val.val.val ∧ projAt U (gen g) = θ b) ∧
    (∀ x : inertia w, ∃ b : rootsOfUnity i.degree (AInt K),
      actOn x.val r.val = r.val * b.val.val.val ∧ projAt U (sectionMap x.val) = θ b)

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
