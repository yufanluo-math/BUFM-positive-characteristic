import CoreBatch10442
import CoreBatch10366
import CoreBatch00331
import CoreBatch00197
import CoreBatch10444
import CoreBatch10446


-- Positive.TheTensorComparisonFromTheActualCrystalWithCoefficients
section


/-! # Recovering the tensor comparison from the ordinary projected filtration -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable (a : Y.S → ℕ) [Algebra ℚ_[p] E]
    {W : Type u} [Fintype W] [DecidableEq W]

variable [IsAlgClosed E] 

theorem concrete.tensor (h : Y.basedOver) (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E) (r : G → Matrix W W E) (ε : G →* Eˣ)
    (hc : Y.concrete a h Z u r ε) : Y.tensorComparison a Z u r ε := by
  intro c l hp ha
  dsimp only
  intro k B hB hG hc₁ hl hu hv hΦ
  obtain ⟨M,hq,fil,hf,hM⟩ := hc c l hp ha k B hc₁ hl hu hv hΦ
  exact ⟨M.crystal ha (Y.rational_unit h) (Y.rational_combo h c l) fil hf,hq,hM⟩


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.RecoveringTheComparisonFromTheActualStalkAtASection
section


/-! # The comparison for all labelled summands from the restricted étale action -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

theorem withStalk.onExtension (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (ε : G →* Eˣ) (hε : ∀ g, algebraMap ℚ_[p] E (χ g).val = (ε g).val)
    (ht : U.withStalk Z u V χ hv) :
    U.onExtension Z u (fun g ↦ (algebraMap ℚ_[p] E).mapMatrix (V g)) ε := by
  obtain ⟨ι₀,ht⟩ := ht
  intro c l hp ha
  dsimp only
  intro k B hB hG he hm hc hl hu hY
  let M := U.fields he (combination_entries Y.filtered.action hc hl hY)
  exact CoefficientFields.onAction.overCoefficients M ha (Y.rational_combo U.based c l)
    _ k Z ι₀ (combination u c l) V χ (commute_combination hv c l) (fun g ↦ (ε g).val) hε
      (ht c l hp ha k B he hm hc hl hu hY)

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheNaturalActionOnThePrimeTorsionOfSerresCurve
section



/-! # The natural action on the prime torsion of the curve -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

theorem point_lc (x : Points F) : IsLocallyConstant (fun g : GK F ↦ move g x) := by
  cases x with
  | zero => exact IsLocallyConstant.const _
  | @some a b h =>
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [((IsLocallyConstant.iff_eventually_eq _).mp (NormSymbol.radical_lc a) g),
      ((IsLocallyConstant.iff_eventually_eq _).mp (NormSymbol.radical_lc b) g)] with f ha hb
    rw [move,move,Affine.Point.map_some,Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨ha,hb⟩

def act (p : ℕ) (g : GK F) : Torsion F p →+ Torsion F p :=
  ((move g).comp (Torsion F p).subtype).codRestrict (Torsion F p) fun x ↦ by
    change p • move g x.val = 0
    rw [← map_nsmul,show p • x.val = 0 from x.property,map_zero]

omit [Fact p.Prime] in
theorem act_one (x : Torsion F p) : act p 1 x = x :=
  Subtype.ext (move_one _)

omit [Fact p.Prime] in
theorem act_mul (g h : GK F) (x : Torsion F p) : act p (g*h) x = act p g (act p h x) :=
  Subtype.ext (move_mul _ _ _)

omit [Fact p.Prime] in
theorem act_lc (x : Torsion F p) : IsLocallyConstant (fun g : GK F ↦ act p g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (point_lc x.val) g] with f h
  exact Subtype.ext h

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.TheLinearMatricesOfTheGeometricTorsionAction
section


/-! # The matrices of the action in a basis of prime torsion -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

abbrev Vec.{a} (p : ℕ) := Fin 2 → PrimeField.{a} p

theorem nat_rep (x : PrimeField.{u} p) : ∃ n : ℕ, (n : PrimeField.{u} p) = x := by
  refine ⟨x.down.val,?_⟩
  apply ULift.ringEquiv.injective
  rw [map_natCast]
  exact ZMod.natCast_zmod_val _

def linearize {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module (PrimeField.{u} p) M] [Module (PrimeField.{u} p) N]
    (f : M →+ N) : M →ₗ[PrimeField.{u} p] N :=
  { f with
    map_smul' := fun a x ↦ by
      change f (a • x) = a • f x
      obtain ⟨n,rfl⟩ := nat_rep a
      simp only [RingHom.id_apply,Nat.cast_smul_eq_nsmul,map_nsmul] }

variable (b : Vec.{u} p ≃+ Torsion F p)

def linear (g : GK F) : Vec.{u} p →ₗ[PrimeField.{u} p] Vec.{u} p :=
  linearize (b.symm.toAddMonoidHom.comp ((act p g).comp b.toAddMonoidHom))

def matrix (g : GK F) : Two (PrimeField.{u} p) := LinearMap.toMatrix' (linear b g)

theorem value (g : GK F) (x : Vec.{u} p) :
    b (matrix b g *ᵥ x) = act p g (b x) := by
  change b (toLin' (toLin'.symm (linear b g)) x) = _
  rw [LinearEquiv.apply_symm_apply]
  exact b.apply_symm_apply _

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.TheContinuousRepresentationInATorsionBasis
section


/-! # The continuous representation attached to a basis of torsion -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

variable (b : Vec.{u} p ≃+ Torsion F p)

def representation : GK F →* (Two (PrimeField.{u} p))ˣ :=
  MonoidHom.toHomUnits (M := Two (PrimeField.{u} p))
  { toFun := matrix b
    map_one' := by
      apply Matrix.ext_of_mulVec_single
      intro i
      apply b.injective
      rw [value,act_one,one_mulVec]
    map_mul' := by
      intro g h
      apply Matrix.ext_of_mulVec_single
      intro i
      apply b.injective
      rw [value,act_mul,← mulVec_mulVec,value,value] }

theorem applied (g : GK F) (x : Vec.{u} p) :
    b ((representation b g).val *ᵥ x) = act p g (b x) := value b g x

theorem constant : IsLocallyConstant (representation b) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h := fun i : Fin 2 ↦ (IsLocallyConstant.iff_eventually_eq _).mp
    (act_lc (b (Pi.single i 1))) g
  filter_upwards [Filter.eventually_all.mpr h] with σ hσ
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  apply b.injective
  rw [applied,applied,hσ]

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.SurjectivityFromTheAutomorphismsOfTheGeometricTorsion
section


/-! # Surjectivity from the action on the geometric torsion group -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

variable (b : Vec.{u} p ≃+ Torsion F p)

def Full (F : Type u) [Field F] (p : ℕ) : Prop :=
  ∀ f : Torsion F p ≃+ Torsion F p, ∃ g : GK F, ∀ x, act p g x = f x

def vectorChange (M : (Two (PrimeField.{u} p))ˣ) : Vec.{u} p ≃+ Vec.{u} p where
  toFun x := M.val *ᵥ x
  invFun x := M.inv *ᵥ x
  left_inv x := by simp only [mulVec_mulVec,M.inv_val,one_mulVec]
  right_inv x := by simp only [mulVec_mulVec,M.val_inv,one_mulVec]
  map_add' := mulVec_add _

theorem surjective (hf : Full F p) : Function.Surjective (representation b) := by
  intro M
  obtain ⟨g,hg⟩ := hf ((b.symm.trans (vectorChange M)).trans b)
  refine ⟨g,Units.ext (Matrix.ext_of_mulVec_single fun i ↦ b.injective ?_)⟩
  rw [applied,hg,AddEquiv.trans_apply,AddEquiv.trans_apply,b.symm_apply_apply]
  rfl

theorem bound (hf : Full F p) : (representation b).range.index ≤ 1 := by
  rw [MonoidHom.range_eq_top.mpr (surjective b hf),Subgroup.index_top]

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.TheWeilPairingOnTheActualPrimeTorsion
section



/-! # The Weil pairing with values in the actual roots of unity -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

variable (b : Vec.{u} p ≃+ Torsion F p)

/-- The alternating pairing on geometric torsion with its natural
target, prior to choosing a primitive root or a basis. -/
structure Weil (F : Type u) [Field F] (p : ℕ) where
  map : Torsion F p →+ Torsion F p →+ Mu F p 1
  alt : ∀ x, map x x = 0
  perfect : ∀ x, (∀ y, map x y = 0) → x = 0
  natural : ∀ (g : GK F) x y, actOn g (NormSymbol.valMu (map x y)) =
    NormSymbol.valMu (map (act p g x) (act p g y))

variable (z : PrimeField.{u} p ≃+ Mu F p 1)

theorem roots [CharZero F] : Nonempty (PrimeField.{u} p ≃+ Mu F p 1) := by
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (p^1)
  exact ⟨(identify p).symm.toAddEquiv.trans (NormSymbol.identify hξ)⟩

def root : Multiplicative (PrimeField.{u} p) →* (AlgebraicClosure F)ˣ where
  toFun x := (z x.toAdd).val.toMul
  map_one' := by
    change (z 0).val.toMul = _
    rw [map_zero]
    rfl
  map_mul' x y := by
    change (z (x.toAdd+y.toAdd)).val.toMul = _
    rw [map_add]
    rfl

theorem inject : Function.Injective (root z) := by
  intro x y h
  exact Multiplicative.toAdd.injective (z.injective (Subtype.ext (Additive.toMul.injective h)))

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.TheAlternatingFormInCoordinatesOnThePrimeTorsion
section


/-! # The alternating form obtained from the geometric Weil pairing -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

variable (b : Vec.{u} p ≃+ Torsion F p)

variable (z : PrimeField.{u} p ≃+ Mu F p 1) (w : Weil F p)

def row (x : Vec.{u} p) : Vec.{u} p →ₗ[PrimeField.{u} p] PrimeField.{u} p :=
  linearize (z.symm.toAddMonoidHom.comp ((w.map (b x)).comp b.toAddMonoidHom))

def form : LinearMap.BilinForm (PrimeField.{u} p) (Vec.{u} p) :=
  linearize (p:=p) (AddMonoidHom.mk' (row b z w) fun x y ↦ by
    apply LinearMap.ext
    intro a
    change z.symm (w.map (b (x+y)) (b a)) =
      z.symm (w.map (b x) (b a)) + z.symm (w.map (b y) (b a))
    rw [map_add,map_add,AddMonoidHom.add_apply,map_add])

theorem form_apply (x y : Vec.{u} p) :
    z (form b z w x y) = w.map (b x) (b y) :=
  z.apply_symm_apply _

theorem alternating : (form b z w).IsAlt := by
  intro x
  apply z.injective
  rw [form_apply,w.alt,map_zero]

theorem perfect : (form b z w).Nondegenerate := by
  intro x hx
  apply b.injective
  rw [map_zero]
  apply w.perfect
  intro y
  obtain ⟨t,rfl⟩ := b.surjective y
  rw [← form_apply b z,hx,map_zero]

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.TheWeilPairingAndTheImageBoundOnTheGivenCurve
section


/-! # The pairing and the bound derived from the curve of discriminant 37 -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

variable (b : Vec.{u} p ≃+ Torsion F p)

def geometric (z : PrimeField.{u} p ≃+ Mu F p 1) (w : Weil F p) : Pairing (representation b) where
  B := form b z w
  alt := alternating b z w
  perfect := perfect b z w
  root := root z
  inject := inject z
  natural g x y := by
    change actOn g (NormSymbol.valMu (z (form b z w x y))) =
      NormSymbol.valMu (z (form b z w ((representation b g).val *ᵥ x)
        ((representation b g).val *ᵥ y)))
    rw [form_apply,form_apply,applied,applied,w.natural]

/-- Serre 1972, p. 310 and the exterior square on p. 273, applied
to the displayed equation. All objects are prior to coordinatization. -/
def Image (F : Type u) [Field F] : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Vec.{u} p ≃+ Torsion F p) ∧
    Full F p ∧ Nonempty (Weil F p)

theorem Image.rep [CharZero F] (h : Image F) (p : ℕ) [Fact p.Prime] :
    ∃ U : GK F →* (Two (PrimeField.{u} p))ˣ,
      IsLocallyConstant U ∧ U.range.index ≤ 1 ∧ Nonempty (Pairing U) := by
  obtain ⟨⟨c⟩,hf,⟨w⟩⟩ := h p
  obtain ⟨z⟩ := roots (F:=F) (p:=p)
  exact ⟨representation c,constant c,bound c hf,⟨geometric c z w⟩⟩

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.TransportOfTheTorsionPairingOverADegreeOneField
section



/-! # Transport of the image and its pairing over a degree-one field -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

variable {K : Type u} [Field K] [Algebra K F] (V : FieldView K F)
    {ρ : GK K →* (Two (PrimeField.{u} p))ˣ}

def transport (P : Pairing ρ) : Pairing (ρ.comp V.emb) where
  B := P.B
  alt := P.alt
  perfect := P.perfect
  root := (Units.map V.e.toAlgHom.toMonoidHom).comp P.root
  inject := by
    intro x y h
    exact P.inject (Units.ext (V.e.injective (congrArg Units.val h)))
  natural g x y := (V.compat g _).symm.trans (congrArg V.e (P.natural (V.emb g) x y))

theorem onto [NumberField K] [NumberField F] (hF : finrank ℚ F = 1) :
    Function.Surjective V.emb := by
  intro g
  apply (V.mem_range g).mpr
  intro x
  obtain ⟨a,rfl⟩ := Primes.Rational.all_rat hF x
  change (actOn g).toAlgHom.toRingHom (V.subfield.toRingHom (algebraMap ℚ F a)) =
    V.subfield.toRingHom (algebraMap ℚ F a)
  rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]

theorem range [NumberField K] [NumberField F] (hF : finrank ℚ F = 1) (ρ : GK K →* (Two (PrimeField.{u} p))ˣ) :
    (ρ.comp V.emb).range = ρ.range := by
  ext x
  exact ⟨fun ⟨g,h⟩ ↦ ⟨V.emb g,h⟩,fun ⟨g,h⟩ ↦ by
    obtain ⟨s,rfl⟩ := onto V hF g
    exact ⟨s,h⟩⟩

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.TheIndexBoundFromTheSingleRationalCurve
section


/-! # An index bound from one curve over the rational field -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

/-- A single copy of the rational field in the universe of the number fields. -/
abbrev Serre.{a} : Prop := Image (ULift.{a} ℚ)

theorem Serre.bounded (S : Serre.{u}) : BoundedIndex.{u} := by
  intro F _ _ hF
  letI : NumberField (ULift.{u} ℚ) := NumberField.of_module_finite ℚ _
  letI : Algebra (ULift.{u} ℚ) F :=
    ((algebraMap ℚ F).comp ULift.ringEquiv.toRingHom).toAlgebra
  let V := FieldView.choose (ULift.{u} ℚ) F
  refine ⟨1,fun p _ ↦ ?_⟩
  obtain ⟨U,hc,hi,⟨P⟩⟩ := Image.rep (F:=ULift.{u} ℚ) S p
  exact ⟨U.comp V.emb,hc.comp_continuous V.continuous,by rw [range V hF]; exact hi,
    ⟨transport V P⟩⟩

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end


-- Positive.SemilinearPreservationOfTheProjectedSubspaces
section


/-! # The action on coefficients preserves every specialized degree -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle
namespace Family
variable (Y : Family s N)

omit [DecidableEq ι]

variable (ρ : N →+* K) {t : K} (ht : t^m ≠ 1) (τ : K →+* E)

variable (a : E ≃+* E) (ha : ∀ x, a (τ x) = τ x)

include ha in
theorem part_fixed (j : ℤ) :
    a.toRingHom.mapMatrix (Y.part ρ ht τ j) = Y.part ρ ht τ j := by
  ext i k
  exact ha _

theorem apply_to_vector (M : Matrix Y.W Y.W E) (v : Y.W → E) :
    a ∘ (M *ᵥ v) = a.toRingHom.mapMatrix M *ᵥ (a ∘ v) :=
  funext fun i ↦ RingHom.map_mulVec a.toRingHom M v i

include ha in
theorem stable (j : ℤ) {v : Y.W → E} (hv : Y.part ρ ht τ j *ᵥ v = v) :
    Y.part ρ ht τ j *ᵥ (a ∘ v) = a ∘ v := by
  rw [← Y.part_fixed ρ ht τ a ha j,← Y.apply_to_vector a _,hv]

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.InvarianceAndCompositionForTheTwistedSemilinearAction
section


/-! # The law for composing semilinear operators on the graded family -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle
namespace Family
variable (Y : Family s N)

omit [DecidableEq ι]

variable (ρ : N →+* K) {t : K} (ht : t^m ≠ 1) (τ : K →+* E)

variable (a : E ≃+* E) (ha : ∀ x, a (τ x) = τ x) (u v : ℤ → E) (hv : ∀ i, a (v i) = v i)

include ha hv in
theorem twist_fixed : a.toRingHom.mapMatrix (Y.twist ρ ht τ v) = Y.twist ρ ht τ v := by
  unfold twist
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RingHom.mapMatrix_apply,Matrix.map_smul a.toRingHom (v i)]
  · exact congrArg (fun M ↦ v i • M) (Y.part_fixed ρ ht τ a ha i)
  · intro z
    change a (v i * z) = v i * a z
    rw [map_mul,hv]

include ha hv in
theorem twist_comp (x : Y.W → E) :
    Y.twist ρ ht τ u *ᵥ (a ∘ (Y.twist ρ ht τ v *ᵥ x)) =
      Y.twist ρ ht τ (fun j ↦ u j * v j) *ᵥ (a ∘ x) := by
  rw [Y.apply_to_vector,Y.twist_fixed ρ ht τ a ha v hv,mulVec_mulVec,Y.twist_mul]

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.IdentificationOfBothWordsGivingTheRequiredProjectiveMaps
section


/-! # The two orders on points with values in every algebra -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Geometric

def normalized (outer : Bool) (w : G → Twist I F) : Prop :=
  ∀ g i, (if outer then (w g).pre i else (w g).post i) = 1

theorem evaluation {outer : Bool} (h : normalized outer w) (g : G)
    (q d : ℕ) {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B) :
    applyWord w q φ y (twists outer d g) = (w g).extend (q^d) φ y := by
  funext i
  cases outer
  · have hp : (w g).post i = 1 := h g i
    rw [twists,if_neg Bool.false_ne_true,front]
    simp only [applyWord,Twist.extend,hp,map_one,one_mul,pow_one]
  have hp : (w g).pre i = 1 := h g i
  have he := front w q φ y [] d ((w g).index i)
  rw [List.append_nil,applyWord] at he
  simp only [twists,if_true,applyWord,Twist.extend,hp,map_one,one_mul,pow_one,he]

end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheFrobeniusEigenvalueAndSymmetriesOnEveryNonmiddleLine
section


/-! # Pullback on every power of the hyperplane class -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Geometric

namespace Pullbacks
variable (C : Pullbacks n q R a)

omit [DecidableEq V] in
theorem on_power (j : ℕ) (hj : j ≤ n) (b : Option G) :
    C.pull (2*j) [b] (C.power j) =
      (if b.isSome then (1:E) else q)^j • C.power j := by
  induction j with
  | zero => rw [pow_zero,one_smul]; exact C.unit _
  | succ j ih =>
    have h : j < n := hj
    rw [← C.step j h,C.degree j h,ih h.le,map_smul,smul_smul,pow_succ']

def groups : Groups n q R a where
  H := C.H
  f i := C.pull i [none]
  h i g := C.pull i [some g]
  beta := C.beta
  frobenius := C.frobenius
  symmetry := C.symmetry
  odd := C.odd
  hyperplane j hj := by
    refine ⟨C.power j,(C.spans j hj).1,(C.spans j hj).2,C.on_power j hj none,?_⟩
    intro g
    simpa using C.on_power j hj (some g)

end Pullbacks

end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.ContravarianceDeterminesTheOrderOfTheTwoLefschetzOperators
section



/-! # Order of the pullbacks before taking the alternating trace -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Geometric

namespace Pullbacks
variable (C : Pullbacks n q R a)

omit [DecidableEq V] in
theorem iterate (i d : ℕ) :
    C.pull i (List.replicate d none) = C.pull i [none] ^ d := by
  induction d with
  | zero => exact (C.identity i).trans (pow_zero _).symm
  | succ d ih =>
    rw [List.replicate_succ,← List.singleton_append,C.comp,ih,pow_succ]

omit [DecidableEq V] in
theorem order (i : ℕ) (outer : Bool) (d : ℕ) (g : G) :
    C.pull i (twists outer d g) = C.groups.pullback outer d g i := by
  cases outer
  · rw [twists,if_neg Bool.false_ne_true,C.comp,C.iterate]; rfl
  rw [twists,if_pos rfl,← List.singleton_append,C.comp,C.iterate]; rfl

def alternating (l : List (Option G)) : E :=
  ∑ i ∈ range (2*n+1), (-1:E)^i * LinearMap.trace E (C.H i) (C.pull i l)

omit [DecidableEq V] in
theorem alternating_twist (outer : Bool) (d : ℕ) (g : G) :
    C.alternating (twists outer d g) = C.groups.lefschetz outer d g := by
  unfold alternating Groups.lefschetz
  apply Finset.sum_congr rfl
  intro i _
  rw [C.order]
  rfl

end Pullbacks

end Geometric
end BUFM.PositiveBG.Hypersurface

end
end
