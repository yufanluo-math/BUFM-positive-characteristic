import CoreBatch10285
import CoreBatch10359
import CoreBatch00295
import CoreBatch00388
import CoreBatch10326
import CoreBatch10293
import CoreBatch10317
import BUFM.FieldView
import CoreBatch10347
import CoreBatch10350
import CoreBatch10352
import CoreBatch10356
import CoreBatch00738


-- Positive.RestrictionToRealCharacter
section




/-! # Equality of restricted Fermat characters and translation of tuples -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

variable {F : Type u} [Field F] {ζ : F}

abbrev restricted (b : Fin m → ZMod m) : diagonals m F →* Fˣ :=
  (rootsOfUnity m F).subtype.comp (tuple b)

omit [NeZero m] in
theorem evaluation (b : Fin m → ZMod m) (z : diagonals m F) :
    (restricted b z).val = tupleChar (eigenvalue (RingHom.id F)) b z.val := by
  change (∏ i, z.val i ^ (b i).val : rootsOfUnity m F).val.val = _
  rw [← Units.coeHom_apply]
  change (Units.coeHom F) ((rootsOfUnity m F).subtype _) = _
  rw [map_prod,map_prod]
  rfl

theorem real_character (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    restricted (exponents n) =
      Mirror.character n hζ (IsPrimitiveRoot.coe_units_iff.mp hζ :
        IsPrimitiveRoot (Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))) m) := by
  apply MonoidHom.ext
  intro z
  apply Units.ext
  change (tuple (exponents n) z).val.val =
    ζ ^ Orientation.index hζ (Mirror.weight n z)
  rw [weights,Orientation.eval]

theorem translates (hζ : IsPrimitiveRoot ζ m) {a b : Fin m → ZMod m} :
    (restricted (F:=F) a = restricted b) ↔ ∃ c, ∀ i, a i = b i + c := by
  let u := Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))
  have hu : IsPrimitiveRoot u m := IsPrimitiveRoot.coe_units_iff.mp hζ
  rw [← translation_iff (X:=eigenvalue (RingHom.id F))
    (separates (RingHom.id F).injective hu) (eval_add _)]
  constructor
  · intro h z hz
    exact (evaluation a ⟨z,hz⟩).symm.trans (by rw [h];exact evaluation b _)
  intro h
  refine MonoidHom.ext fun z ↦ Units.ext ?_
  rw [evaluation,evaluation]
  exact h z.val z.property

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.NumberOfRealFermatLines
section


/-! # Exact multiplicity within the whole Fermat character list -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

variable {F : Type u} [Field F] {ζ : F}

abbrev Lines (m : ℕ) [NeZero m] := ULift.{u} (Characters (Fin m) m)

variable (ho : Odd m) (he : Even n) (hd : n + 2 < m)

def line (ho : Odd m) (he : Even n) (hd : n + 2 < m) (i : Fin n) : Lines.{u} m :=
  ⟨⟨fun j ↦ exponents n j + shift m i,
    (interval_iff ho he hd _).mpr ⟨i,rfl⟩,total _ _⟩⟩

theorem line_inj : Function.Injective (line.{u} ho he hd) := by
  intro i j h
  have e := congrArg (fun x : Lines.{u} m ↦ x.down.val (Mirror.center m)) h
  have hh : shift m i = shift m j := add_left_cancel e
  have eq := congrArg ZMod.val hh
  rw [shift_val ho he hd,shift_val ho he hd] at eq
  exact Fin.ext (Nat.add_left_cancel eq)

abbrev act (F : Type u) [Field F] (t : Lines.{u} m) := restricted (F:=F) t.down.val

include ho he hd in
theorem card (hζ : IsPrimitiveRoot ζ m) :
    (univ.filter fun t : Lines.{u} m ↦ act F t = restricted (exponents n)).card = n := by
  have h : (univ.filter fun t : Lines.{u} m ↦ act F t = restricted (exponents n)) =
      univ.image (line ho he hd) := by
    ext t
    rw [mem_filter,mem_image]
    simp only [mem_univ,true_and,act,translates hζ]
    constructor
    · rintro ⟨b,hb⟩
      have hs : ∀ i, exponents n i + b ≠ 0 := fun i ↦ by rw [← hb];exact t.down.prop.1 i
      obtain ⟨j,rfl⟩ := (interval_iff ho he hd b).mp hs
      exact ⟨j,ULift.ext _ _ (Characters.ext (funext fun i ↦ (hb i).symm))⟩
    rintro ⟨i,rfl⟩
    exact ⟨shift m i,fun _ ↦ rfl⟩
  rw [h,card_image_of_injective _ (line_inj ho he hd),card_univ,Fintype.card_fin]

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.FullDiagonalAtFermatPoint
section


/-! # The Fermat decomposition before restriction to product-one symmetries -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

open Middle Control.Adeles.Pieces
variable {K : Type u} [Field K] {C : Betti m K}
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)

/-- Primitive middle cohomology of the Fermat fibre, of odd dimension
m − 2. The hyperplane classes do not occur in this degree. -/
structure FermatBasis (C : Betti m K) where
  a : (Fin m → rootsOfUnity m (AlgebraicClosure K)) →* Matrix C.W C.W ℤ
  restrict : ∀ d : diagonals m (AlgebraicClosure K), a d.val = C.a d
  U : Matrix C.W (Lines.{u} m) (AlgebraicClosure K)
  L : Matrix (Lines.{u} m) C.W (AlgebraicClosure K)
  ul : U * L = 1
  lu : L * U = 1
  eigen : ∀ d, bettiAt (AlgebraicClosure K) a d * U =
    U * diagonal fun t ↦ tupleChar (eigenvalue (RingHom.id _)) t.down.val d

theorem characters (X : FermatBasis C) (d : diagonals m (AlgebraicClosure K)) :
    ((C.stalk (AlgebraicClosure K)).ρ d).trace =
      ∑ t : Lines.{u} m, (act (AlgebraicClosure K) t d).val := by
  change (bettiAt (AlgebraicClosure K) C.a d).trace = _
  have he : bettiAt (AlgebraicClosure K) C.a d = bettiAt (AlgebraicClosure K) X.a d.val :=
    congrArg (Int.castRingHom (AlgebraicClosure K)).mapMatrix (X.restrict d).symm
  rw [he]
  conv_lhs =>
    enter [1]
    rw [← Matrix.mul_one (bettiAt _ X.a _),← X.ul,← Matrix.mul_assoc,X.eigen]
  rw [trace_mul_comm,← Matrix.mul_assoc,X.lu,Matrix.one_mul,trace_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ (evaluation _ d).symm

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.RealRankFromFermatLines
section


/-! # Dimension of the real diagonal eigenspace from the Fermat decomposition -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

open Middle Control.Adeles.Pieces
variable {K : Type u} [Field K] {C : Betti m K}
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)

theorem dimension {E W H : Type u} [Field E] [CharZero E] [Fintype W] [DecidableEq W]
    [CommGroup H] [Fintype H] (ρ : H →* Matrix W W E) (χ : H →* Eˣ) :
    (Middle.cut ρ χ).trace = (finrank E (Diamond.weight (linear ρ) χ) : E) := by
  have hp : LinearMap.IsProj (Diamond.weight (linear ρ) χ) (Middle.cut ρ χ).toLin' :=
    ⟨fun x ↦ cut_image _ _ x,fun _ h ↦ cut_fixed h⟩
  have ht := hp.trace
  rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E W)] at ht
  change (LinearMap.toMatrix' (Middle.cut ρ χ).toLin').trace = _ at ht
  simpa only [LinearMap.toMatrix'_toLin'] using ht

theorem FermatBasis.count [CharZero K] (X : FermatBasis C)
    (ho : Odd m) (he : Even n) (hd : n+2 < m) : C.multiplicity hω n := by
  let F := AlgebraicClosure K
  let ρ := (C.stalk F).ρ
  let χ := restricted (F:=F) (exponents (m:=m) n)
  have hn : (Fintype.card (diagonals m F) : F) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht := trace_of_weights (act (m:=m) F) ρ χ (inv_mul_cancel₀ hn) (characters X)
  rw [← Reversal.cut_part,dimension,card ho he hd hω] at ht
  have hh : χ = Mirror.character n hω (Betti.chosen_primitive hω) := real_character hω n
  rw [hh] at ht
  exact Nat.cast_injective ht

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.ComplexAtTheRealPencil
section



/-! # The ordinary complex decomposition suffices in the real pencil -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

open Middle Control.Adeles.Pieces
variable {K : Type u} [Field K] {C : Betti m K}
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)

/-- Primitive middle cohomology of the Fermat fibre, of odd dimension
m − 2. The hyperplane classes do not occur in this degree. -/
structure ComplexFermat (C : Betti m K) where
  a : (Fin m → rootsOfUnity m (AlgebraicClosure K)) →* Matrix C.W C.W ℤ
  restrict : ∀ d : diagonals m (AlgebraicClosure K), a d.val = C.a d
  j : AlgebraicClosure K →+* ℂ
  basis : Descent.ComplexBasis (bettiAt (AlgebraicClosure K) a)
    (fun d (t : Lines.{u} m) ↦ Descent.tuple _ d t.down) j

def ComplexFermat.betti {w : AlgebraicClosure K} (hw : IsPrimitiveRoot w m) (X : ComplexFermat C) : FermatBasis C :=
  Classical.choice (show Nonempty (FermatBasis C) from by
    obtain ⟨U,L,hu,hl,he⟩ := X.basis.descend (fun i k h ↦
      ULift.ext _ _ (Descent.distinct (Betti.chosen_primitive hw) h))
    exact ⟨⟨X.a,X.restrict,U,L,hu,hl,he⟩⟩)

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.TopologicalAbelianEquiv
section



/-! # Continuous equivalences on Hausdorff abelianizations -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart

section
variable {M N : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N]

theorem continuous_mapAb (f : M →* N) (hf : Continuous f) :
    Continuous (mapAb f hf) :=
  (QuotientGroup.isQuotientMap_mk (commutator M).topologicalClosure).continuous_iff.mpr
    ((show Continuous (NormSymbol.projection N) from QuotientGroup.continuous_mk).comp hf)

def abEquiv (e : M ≃ₜ* N) : TopologicalAbelianization M ≃ₜ* TopologicalAbelianization N where
  toFun := mapAb e.toMulEquiv.toMonoidHom e.continuous
  invFun := mapAb e.symm.toMulEquiv.toMonoidHom e.symm.continuous
  left_inv x := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator M).topologicalClosure x
    exact congrArg (NormSymbol.projection M) (e.symm_apply_apply a)
  right_inv x := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator N).topologicalClosure x
    exact congrArg (NormSymbol.projection N) (e.apply_symm_apply a)
  map_mul' := (mapAb e.toMulEquiv.toMonoidHom e.continuous).map_mul
  continuous_toFun := continuous_mapAb _ _
  continuous_invFun := continuous_mapAb _ _

theorem ab_value (e : M ≃ₜ* N) (g : M) :
    abEquiv e (NormSymbol.projection _ g) = NormSymbol.projection _ (e g) := rfl

end
end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.ReciprocityOfACompleteField
section


/-! # Local reciprocity formulated on a complete discrete valuation field -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart

open AlgebraicUnits

abbrev unitsInto (R : Type u) [CommRing R] [IsDomain R] : Rˣ →* (FractionRing R)ˣ :=
  Units.map (into R).toMonoidHom

abbrev parameterUnit {R : Type u} [CommRing R] [IsDomain R] (π : R) (h : Irreducible π) :
    (FractionRing R)ˣ := Units.mk0 (into R π) ((map_ne_zero_iff _ into_inj).mpr h.ne_zero)

theorem unitsInto_place (v : Place K) : unitsInto (O v) = toField v := by
  apply MonoidHom.ext
  intro a
  exact Units.ext rfl

theorem uniformizer_place (v : Place K) :
    parameterUnit (π v) (π_irreducible v) = (panel v).uniformizer :=
  Units.ext rfl

/-- Local reciprocity with geometric normalization, on the absolute local group. -/
structure CompleteSymbol (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] where
  art : (FractionRing R)ˣ →* TopologicalAbelianization (LocalGroup R)
  units_continuous : Continuous (art.comp (unitsInto R))
  image : ∀ y, y ∈ (art.comp (unitsInto R)).range ↔
    ∃ α : LocalGroup R, ResiduePower R α 1 ∧ NormSymbol.projection _ α = y
  normalized : ∀ (z : R) (hz : Irreducible z) (α : LocalGroup R),
    ResiduePower R α (Nat.card (ResidueField R)) →
    art (parameterUnit z hz) * NormSymbol.projection _ α ∈ (art.comp (unitsInto R)).range
  complete : ∀ {H : Type u} [CommGroup H] [Finite H] (χ : (FractionRing R)ˣ →* H),
    IsLocallyConstant (χ.comp (unitsInto R)) →
      ∃ f : TopologicalAbelianization (LocalGroup R) →* H, IsLocallyConstant f ∧ f.comp art = χ

structure LocalSymbols.{a} where
  localMap : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R], CompleteSymbol R

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.ImageOfAnAbelianSubgroup
section


/-! # Transporting a specified subgroup image in the Hausdorff abelianization -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart
section
variable {X Y M N J : Type u} [Group X] [Group Y] [Group J]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (e : M ≃ₜ* N) (a : X →* TopologicalAbelianization M) (u : Y →* X) (ι : J →* N) (P : M → Prop)

theorem range_after_transport
    (h : ∀ z, z ∈ (a.comp u).range ↔ ∃ m, P m ∧ NormSymbol.projection M m = z)
    (hf : ∀ m, P m → ∃ j, ι j = e m) (hb : ∀ j, P (e.symm (ι j))) :
    (((abEquiv e).toMulEquiv.toMonoidHom.comp a).comp u).range =
      ((NormSymbol.projection N).comp ι).range := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨m,hm,he⟩ := (h _).mp (show a (u y) ∈ (a.comp u).range from ⟨y,rfl⟩)
    obtain ⟨j,hj⟩ := hf m hm
    refine ⟨j,?_⟩
    change NormSymbol.projection N (ι j) = abEquiv e (a (u y))
    rw [hj,← ab_value,he]
  rintro _ ⟨j,rfl⟩
  obtain ⟨y,hy⟩ := (h _).mpr ⟨_,hb j,rfl⟩
  refine ⟨y,?_⟩
  have he := congrArg (abEquiv e) hy
  rw [ab_value,e.apply_symm_apply] at he
  exact he

end

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.NormalizationUnderEquivalence
section


/-! # The uniformizer relation after transport on topological abelianizations -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart

variable {X Y M N : Type u} [Group X] [Group Y]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N]

theorem normalized_after_transport (e : M ≃ₜ* N) (a : X →* TopologicalAbelianization M)
    (u : Y →* X) (x : X) (g : N)
    (h : a x * NormSymbol.projection _ (e.symm g) ∈ (a.comp u).range) :
    abEquiv e (a x) * NormSymbol.projection N g ∈
      (((abEquiv e).toMulEquiv.toMonoidHom.comp a).comp u).range := by
  obtain ⟨y,hy⟩ := h
  refine ⟨y,?_⟩
  have he := congrArg (abEquiv e) hy
  rw [map_mul,ab_value,e.apply_symm_apply] at he
  exact he

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.TransportOfArtinOnUnits
section



/-! # The image of local units at a specified global prolongation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart

namespace CompleteSymbol
variable (A : CompleteSymbol (O v)) (C : Chart v w) (hw : Above w v)

def atPrime : (panel v).Fˣ →* ab w :=
  (abEquiv (C.onto hw)).toMulEquiv.toMonoidHom.comp A.art

theorem at_value (x : (panel v).Fˣ) :
    A.atPrime C hw x = abEquiv (C.onto hw) (A.art x) := rfl

theorem continuous_at : Continuous ((A.atPrime C hw).comp (toField v)) := by
  have ht := A.units_continuous
  rw [unitsInto_place] at ht
  exact (abEquiv (C.onto hw)).continuous.comp ht

theorem at_units :
    ((A.atPrime C hw).comp (toField v)).range = (onInertia w).range := by
  have h := A.image
  rw [unitsInto_place] at h
  refine range_after_transport (C.onto hw) A.art (toField v) (AtCoefficient.incl w)
    (fun α ↦ PowerAt v α 1) h ?_ ?_
  · exact fun α hα ↦ ⟨⟨(C.onto hw α).val,(C.inertia_iff hw α).mp hα⟩,rfl⟩
  exact fun j ↦ (C.inertia_back hw (AtCoefficient.incl w j)).mpr j.property
end CompleteSymbol
end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.GeometricArtinAtAProlongation
section




/-! # Geometric reciprocity and finite abelian characters at a specified prolongation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart

namespace CompleteSymbol
variable (A : CompleteSymbol (O v)) (C : Chart v w) (hw : Above w v)

theorem at_parameter (g : decomp w) (hg : IsFrobenius w v g.val) :
    A.atPrime C hw (panel v).uniformizer * proj w g ∈ (onInertia w).range := by
  let α := (C.onto hw).symm g
  have hp : ResiduePower (O v) α (Nat.card (ResidueField (O v))) := by
    rw [show Nat.card (ResidueField (O v)) = Primes.norm v from Nat.card_congr (residue_at v).toEquiv]
    exact (C.frobenius_back hw g).mpr hg
  exact (A.at_units C hw).le (normalized_after_transport (C.onto hw) A.art
    (unitsInto (O v)) (parameterUnit (π v) (π_irreducible v)) g
    (A.normalized (π v) (π_irreducible v) α hp))

theorem at_finite (χ : (panel v).Fˣ →* G) (hc : IsLocallyConstant (χ.comp (toField v))) :
    ∃ f : ab w →* G, IsLocallyConstant f ∧ f.comp (A.atPrime C hw) = χ := by
  obtain ⟨f,hf,he⟩ := A.complete χ hc
  let e := abEquiv (C.onto hw)
  refine ⟨f.comp e.symm.toMulEquiv.toMonoidHom,hf.comp_continuous e.symm.continuous,?_⟩
  apply MonoidHom.ext
  intro x
  change f (e.symm (e (A.art x))) = _
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun he x

def symbol : Symbol v w :=
  ⟨A.atPrime C hw,A.continuous_at C hw,A.at_units C hw,A.at_parameter C hw,
    fun {_} _ _ χ hc ↦ A.at_finite C hw χ hc⟩
end CompleteSymbol

def LocalSymbols.family (P : LocalSymbols.{u}) : Family.{u} where
  atPlace v _ h := (P.localMap (O v)).symbol (chart_exists h).some h

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.AbelianizationAndSubgroupIndex
section



/-! # Naturality of topological abelianization and invariance of the image index -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.Tower
open IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 980000

open Reduction Primes

theorem absolute_index {F F' : Type u} [Field F] [Field F'] [CharZero F] [Algebra F F']
    (J : FieldView F F') : J.emb.range.index = Module.finrank F F' := by
  rw [J.range_eq,← IntermediateField.finrank_eq_fixingSubgroup_index]
  let e : F' ≃ₐ[F] J.subfield.fieldRange :=
    AlgEquiv.ofInjective J.subfield J.subfield.injective
  exact e.toLinearEquiv.finrank_eq.symm

variable {M N U V : Type u} [Group M] [Group N] [Group U] [Group V]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace U] [TopologicalSpace V]
    (f : M →* N) (g : U →* V) (e : M ≃ₜ* U) (d : N ≃ₜ* V)
    (h : ∀ x, d (f x) = g (e x))

include h in
theorem index_in_square : f.range.index = g.range.index := by
  have eq : f.range = g.range.comap d.toMulEquiv.toMonoidHom := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨e x,(h x).symm⟩
    intro y hy
    obtain ⟨u,hu⟩ := hy
    obtain ⟨x,rfl⟩ := e.surjective u
    exact ⟨x,d.injective ((h x).trans hu)⟩
  rw [eq]
  exact g.range.index_comap_of_surjective d.surjective

variable [IsTopologicalGroup M] [IsTopologicalGroup N]
    [IsTopologicalGroup U] [IsTopologicalGroup V]

include h in
theorem ab_in_square (hf : Continuous f) (hg : Continuous g) (x : TopologicalAbelianization M) :
    mapAb g hg (abEquiv e x) = abEquiv d (mapAb f hf x) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator M).topologicalClosure x
  exact congrArg (NormSymbol.projection V) (h a).symm

include h in
theorem powers_in_square (hf : Continuous f) (hg : Continuous g)
    (x : TopologicalAbelianization N) (y : TopologicalAbelianization M)
    (he : mapAb f hf y = x ^ f.range.index) :
    mapAb g hg (abEquiv e y) = abEquiv d x ^ g.range.index := by
  rw [ab_in_square f g e d h hf hg,he,map_pow,index_in_square f g e d h]

end BUFM.PositiveBG.PlaceRing.DirectArtin.Tower

end
end


-- Positive.LocalNormOnCompleteFields
section



/-! # Norm functoriality on complete fields in degree form -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L} {w : RootIdeal K}

local instance local_top (F : Type u) [Field F] : IsTopologicalGroup (GK F) := top_group

/-- Norm functoriality on a base element, whose norm is its local degree power.
All fields and Galois groups here are local. -/
def LocalSymbols.NormLaw (P : LocalSymbols.{u}) : Prop :=
  ∀ {R S : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) (x : (FractionRing R)ˣ),
      mapAb J.emb J.continuous ((P.localMap S).art (Units.map f.toMonoidHom x)) =
        (P.localMap R).art x ^ Module.finrank (FractionRing R) (FractionRing S)

end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.TheDualGeometricallyNormalizedCharacterOfALocalField
section


/-! # The inverse character of a uniformizer on the absolute local group -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart

structure LocalUnit (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] (A : CompleteSymbol R)
    (a : R) (ha : Irreducible a) where
  χ : TopologicalAbelianization (LocalGroup R) →* Rˣ
  continuous : Continuous χ
  units : ∀ u, χ (A.art (unitsInto R u)) = u
  uniformizer : χ (A.art (parameterUnit a ha)) = 1

def LocalUnit.dual {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] {A : CompleteSymbol R}
    {a : R} {ha : Irreducible a} (X : LocalUnit R A a ha) :
    LocalGroup R →* (FractionRing R)ˣ :=
  ((unitsInto R).comp (X.χ.comp (NormSymbol.projection _)))⁻¹
end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.OneClassAttachment
section






/-! # The Galois attachment on the underlying cuspidal class at all weights -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

namespace Intrinsic
variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}

/-- BLGGT, Theorem 2.1.1 on one complex Weil table. -/
structure Attachments (Y : Intrinsic.{u}) (P : Y.data.WeilTable) : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.classes N (Fintype.card ι)).Rep),
    RealBase N → (Y.classes N _).weightZero π → π = (Y.classes N _).dual π →
    AwayFromCoefficient (ι:=ι) (P.values π)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep) (a : (N →ₐ[ℚ] Y.C) → ι → ℤ),
    CM Q → Y.polar π → Y.labels π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D) (κ : ℤ_[p] →+* V.D),
      ∃ t : GK N →* GL ι (Closure V.D), Realization (P.values π) c t ∧
        Hodge.graded (Seed.fieldInc κ) (c.j.symm.trans Y.complex.symm).toRingHom t a
  periods : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep), CM Q →
    (Y.classes N _).weightZero π → Y.data.ConjugateSelfDual π →
    PeriodAtOnePrime (ι:=ι) ((Y.classes N _).parameter π)


theorem Attachments.comparisons (h : Y.Attachments P) (hB : Y.data.Twisting) :
    Y.data.Comparisons P where
  real := h.real
  periods := h.periods
  cm Q π hQ hπ hp := by
    obtain ⟨a,ha,_⟩ := hB.labels π hπ
    intro p _ V _ c
    obtain ⟨t,ht,_⟩ := h.cm Q π a hQ hp ha V c (Coefficient.canonical p V.D).exists.choose
    exact ⟨t,ht⟩

end Intrinsic

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.CSDClassAttachment
section


/-! # Galois attachment for a polarized or conjugate self-dual regular CM class -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

namespace Intrinsic
variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}

/-- For a conjugate self-dual class the polarizing character on the real
field is the rank-th power of the quadratic character. -/
structure AllWeights (Y : Intrinsic.{u}) (P : Y.data.WeilTable) : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.classes N (Fintype.card ι)).Rep),
    RealBase N → (Y.classes N _).weightZero π → π = (Y.classes N _).dual π →
    AwayFromCoefficient (ι:=ι) (P.values π)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep) (a : (N →ₐ[ℚ] Y.C) → ι → ℤ),
    CM Q → (Y.polar π ∨ Y.data.ConjugateSelfDual π) → Y.labels π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D) (κ : ℤ_[p] →+* V.D),
      ∃ t : GK N →* GL ι (Closure V.D), Realization (P.values π) c t ∧
        Hodge.graded (Seed.fieldInc κ) (c.j.symm.trans Y.complex.symm).toRingHom t a
  periods : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep), CM Q →
    (Y.classes N _).weightZero π → Y.data.ConjugateSelfDual π →
    PeriodAtOnePrime (ι:=ι) ((Y.classes N _).parameter π)


theorem AllWeights.attachments (h : Y.AllWeights P) : Y.Attachments P where
  real := h.real
  periods := h.periods
  cm Q π a hr hp ha := h.cm Q π a hr (.inl hp) ha


end Intrinsic

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end
