import Packed743.B0043
import CoreBatch00202
import CoreBatch10382
import CoreBatch00209
import CoreBatch10362
import CoreBatch10741
import Packed743.B0010


-- Extended755.E251
section



/-! # Matching a given character on the torsion of the global unit group -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

/-- Every character of a finite cyclic subgroup of the complex units
is an integral power of its tautological character. -/
theorem power_on_cyclic {G : Type u} [CommGroup G] [Finite G] [IsCyclic G]
    (f g : G →* ℂˣ) (h : Function.Injective f) :
    ∃ j : ℕ, ∀ x, f x ^ j = g x := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α:=G)
  letI : NeZero (orderOf x) := ⟨(orderOf_pos x).ne'⟩
  have hp : IsPrimitiveRoot (f x) (orderOf x) := by
    rw [← orderOf_injective f h x]
    exact IsPrimitiveRoot.orderOf _
  have hq : g x ∈ rootsOfUnity (orderOf x) ℂ := by
    rw [mem_rootsOfUnity,← map_pow,pow_orderOf_eq_one,map_one]
  obtain ⟨j,_,hj⟩ := hp.eq_pow_of_mem_rootsOfUnity hq
  refine ⟨j,fun y ↦ ?_⟩
  obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hx y)
  rw [map_zpow,map_zpow,← hj,← zpow_natCast,← zpow_natCast,
    ← zpow_mul,← zpow_mul,mul_comm]

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

/-- Evaluation of the archimedean diagonal, as a homomorphism. -/
def archDiagonal (K : Type u) [Field K] [NumberField K] : Kˣ →* components K where
  toFun := diagonalPart
  map_one' := Subtype.ext (funext fun s ↦ map_one (Units.map s.toRingHom.toMonoidHom))
  map_mul' x y := Subtype.ext (funext fun s ↦ map_mul (Units.map s.toRingHom.toMonoidHom) x y)

def archUnits (K : Type u) [Field K] [NumberField K] : (𝓞 K)ˣ →* components K :=
  (archDiagonal K).comp (asUnit K)

def coordinate (s : Emb K) : components K →* ℂˣ where
  toFun x := x.val s
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_coordinate (s : Emb K) : Continuous (coordinate s) :=
  (continuous_apply s).comp continuous_subtype_val

theorem injective_coordinate (s : Emb K) :
    Function.Injective ((coordinate s).comp (archUnits K)) := by
  have h : Function.Injective (asUnit K) := Units.map_injective (f:=(algebraMap (𝓞 K) K).toMonoidHom)
    (by intro x y h; exact Subtype.ext h)
  exact (Units.map_injective (f:=s.toRingHom.toMonoidHom) s.injective).comp h

theorem match_torsion (f : (𝓞 K)ˣ →* ℂˣ) :
    ∃ a : components K →* ℂˣ, Continuous a ∧
      ∀ x : NumberField.Units.torsion K, a (archUnits K x.val) = f x.val := by
  let s : Emb K := (w₀ (K:=K)).embedding.toRatAlgHom
  let t := (NumberField.Units.torsion K).subtype
  obtain ⟨j,hj⟩ := power_on_cyclic (((coordinate s).comp (archUnits K)).comp t)
    (f.comp t) ((injective_coordinate s).comp Subtype.val_injective)
  exact ⟨coordinate s ^ j,(continuous_coordinate s).pow j,hj⟩

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end
end


-- Extended755.E252
section


/-! # Continuous extension of arbitrary unit characters at infinity by Dirichlet's theorem -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

/-- We discard one place in the logarithmic map, as in Dirichlet's theorem. -/
def archLog (x : components K) : logSpace K := fun w ↦
  w.val.mult * Real.log ‖(x.val w.val.embedding.toRatAlgHom).val‖

theorem archLog_one : archLog (1 : components K) = 0 := by
  ext w
  change (w.val.mult : ℝ) * Real.log ‖(1 : ℂ)‖ = 0
  simp

theorem archLog_mul (x y : components K) : archLog (x*y) = archLog x + archLog y := by
  ext w
  let s := w.val.embedding.toRatAlgHom
  change (w.val.mult : ℝ) * Real.log ‖(x.val s).val * (y.val s).val‖ = _ + _
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (x.val s).ne_zero)
    (norm_ne_zero_iff.mpr (y.val s).ne_zero),mul_add]
  rfl

theorem continuous_archLog : Continuous (archLog (K:=K)) := by
  apply continuous_pi
  intro w
  let s : Emb K := w.val.embedding.toRatAlgHom
  exact continuous_const.mul ((Units.continuous_val.comp (continuous_coordinate s)).norm.log
    fun x ↦ norm_ne_zero_iff.mpr (x.val s).ne_zero)

theorem archLog_unit (x : (𝓞 K)ˣ) :
    archLog (archUnits K x) = NumberField.Units.logEmbedding K (Additive.ofMul x) := by
  ext w
  rw [logEmbedding_component]
  change (w.val.mult : ℝ) * Real.log ‖w.val.embedding ((asUnit K x).val)‖ = _
  rw [InfinitePlace.norm_embedding_eq]
  rfl

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

def interpolate (f : (𝓞 K)ˣ →* ℂˣ) : logSpace K →ₗ[ℝ] ℂ :=
  ((NumberField.Units.basisUnitLattice K).ofZLatticeBasis ℝ (NumberField.Units.unitLattice K)).constr
    ℝ (fun i ↦ Complex.log (f (NumberField.Units.fundSystem K i)).val)

theorem interpolate_basis (f : (𝓞 K)ˣ →* ℂˣ) (i : Fin (NumberField.Units.rank K)) :
    interpolate f (archLog (archUnits K (NumberField.Units.fundSystem K i))) =
      Complex.log (f (NumberField.Units.fundSystem K i)).val := by
  rw [archLog_unit,NumberField.Units.logEmbedding_fundSystem,
    ← Basis.ofZLatticeBasis_apply ℝ _ (NumberField.Units.basisUnitLattice K),
    interpolate,Basis.constr_basis]

def exponentiate (L : logSpace K →ₗ[ℝ] ℂ) : components K →* ℂˣ where
  toFun x := Units.mk0 _ (Complex.exp_ne_zero (L (archLog x)))
  map_one' := Units.ext (by change Complex.exp (L (archLog 1)) = 1
                            rw [archLog_one,map_zero,Complex.exp_zero])
  map_mul' x y := Units.ext (by
    change Complex.exp (L (archLog (x*y))) = Complex.exp (L (archLog x)) * Complex.exp (L (archLog y))
    rw [archLog_mul,map_add,Complex.exp_add])

theorem continuous_exponentiate (L : logSpace K →ₗ[ℝ] ℂ) :
    Continuous (exponentiate L) := by
  have h := Complex.continuous_exp.comp (L.continuous_of_finiteDimensional.comp continuous_archLog)
  apply Units.continuous_iff.mpr
  exact ⟨h,h.inv₀ fun x ↦ Complex.exp_ne_zero _⟩

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

theorem on_free_part (f : (𝓞 K)ˣ →* ℂˣ)
    (hf : ∀ x : NumberField.Units.torsion K, f x.val = 1) (x : (𝓞 K)ˣ) :
    exponentiate (interpolate f) (archUnits K x) = f x := by
  let a := (exponentiate (interpolate f)).comp (archUnits K)
  have ha (y : NumberField.Units.torsion K) : a y.val = 1 := by
    apply Units.ext
    change Complex.exp (interpolate f (archLog (archUnits K y.val))) = 1
    rw [archLog_unit,logEmbedding_eq_zero_iff.mpr y.prop,map_zero,Complex.exp_zero]
  have hb (i : Fin (NumberField.Units.rank K)) :
      a (NumberField.Units.fundSystem K i) = f (NumberField.Units.fundSystem K i) := by
    apply Units.ext
    change Complex.exp (interpolate f (archLog (archUnits K (NumberField.Units.fundSystem K i)))) = _
    rw [interpolate_basis,Complex.exp_log (Units.ne_zero _)]
  change a x = f x
  obtain ⟨⟨ζ,e⟩,hx,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  rw [hx,map_mul,map_mul,ha,hf,map_prod,map_prod]
  simp only [map_zpow,hb]

/-- Every character of the global units extends continuously to the full
archimedean group. No algebraicity is imposed at infinity. -/
theorem extend_units (f : (𝓞 K)ˣ →* ℂˣ) :
    ∃ a : components K →* ℂˣ, Continuous a ∧ ∀ x, a (archUnits K x) = f x := by
  obtain ⟨a,ha,hu⟩ := match_torsion f
  let g := f / a.comp (archUnits K)
  have hg (x : NumberField.Units.torsion K) : g x.val = 1 := by
    change f x.val / a (archUnits K x.val) = 1
    rw [hu,div_self']
  refine ⟨exponentiate (interpolate g) * a,(continuous_exponentiate _).mul ha,fun x ↦ ?_⟩
  rw [MonoidHom.mul_apply,on_free_part g hg]
  exact div_mul_cancel _ _

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end
end


-- Extended755.E253
section




/-! # Correction by a character of the group of fractional ideals -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

open scoped SinglePlace.Induction.QuadraticData

/-- Modifying the finite extension by a character trivial on the whole
integral unit group enforces the product formula. -/
theorem correct_diagonal (b : Ideles K →* ℂˣ) :
    ∃ (c : Ideles K →* ℂˣ) (a : components K →* ℂˣ), Continuous a ∧
      (∀ t, c (integralUnits K t) = b (integralUnits K t)) ∧
      ∀ x : Kˣ, c (Induction.diagonal K x) * a (diagonalPart x) = 1 := by
  let d := Induction.diagonal K
  let q := QuotientGroup.mk' (integralUnits K).range
  let i := q.comp d
  obtain ⟨a,ha,hu⟩ := extend_units ((b.comp (d.comp (asUnit K)))⁻¹)
  let φ := b.comp d * a.comp (archDiagonal K)
  have hk : i.ker ≤ φ.ker := by
    intro x hx
    obtain ⟨w,rfl⟩ := IdeleOrder.integral_unit (x:=x)
      ((QuotientGroup.eq_one_iff (N:=(integralUnits K).range) (d x)).mp hx)
    change b (d (asUnit K w)) * a (archUnits K w) = 1
    rw [hu]
    exact mul_inv_cancel _
  obtain ⟨g,hg⟩ := Dwork.Hecke.principal_extension i φ hk
  refine ⟨b / g.comp q,a,ha,fun t ↦ ?_,fun x ↦ ?_⟩
  · have he : q (integralUnits K t) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩
    rw [MonoidHom.div_apply,MonoidHom.comp_apply,he,map_one,div_one]
  change b (d x) / g (i x) * a (diagonalPart x) = 1
  rw [hg,div_mul_eq_mul_div]
  exact div_self' _

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

open scoped SinglePlace.Induction.QuadraticData

theorem prescribe_integral_units
    (f : (∀ v : Place K, (integers v)ˣ) →* ℂˣ) (hf : Continuous f) :
    ∃ C : ClassChar K, ∀ x, C.fin (integralUnits K x) = f x := by
  obtain ⟨b,hb⟩ := Dwork.Hecke.extend_algebraic (integralUnits K)
    (integralUnits_open K).injective f
  obtain ⟨c,a,ha,hc,hp⟩ := correct_diagonal b
  have h (x) : c (integralUnits K x) = f x := (hc x).trans (hb x)
  haveI := top_ideles K
  have ht : Continuous c := by
    apply continuous_of_continuousAt_one c
    rw [← map_one (integralUnits K),← (integralUnits_open K).continuousAt_iff,
      show c ∘ integralUnits K = f from funext h]
    exact hf.continuousAt
  exact ⟨⟨c,a,ht,ha,hp⟩,h⟩

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end
end


-- Extended755.E254
section



/-! # Globalizing a continuous local unit character without auxiliary finite ramification -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
open Dwork.Hecke SinglePlace.Induction FiniteUnits NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 650000
variable {K : Type u} [Field K] [NumberField K]

open scoped SinglePlace.Induction.QuadraticData

open OrdinaryGrading Completions PlaceRing

theorem units_back (v : Place K) : Continuous (onUnits v).symm := by
  apply Units.continuous_iff.mpr
  exact ⟨(FiniteUnits.symm_continuous v).comp Units.continuous_val,
    (FiniteUnits.symm_continuous v).comp Units.continuous_coe_inv⟩

/-- Globalize a single local unit character. The finite part of the
resulting Hecke character is unramified at all other finite places. -/
theorem prescribe_one (v : Place K) (f : (O v)ˣ →* ℂˣ) (hf : Continuous f) :
    ∃ C : ClassChar K, (∀ x, C.fin (single v (onUnits v x)) = f x) ∧
      ∀ (w : Place K), w ≠ v → ∀ y, C.fin (single w y) = 1 := by
  let g : (∀ w : Place K, (integers w)ˣ) →* ℂˣ :=
    { toFun := fun y ↦ f ((onUnits v).symm (y v))
      map_one' := (congrArg f (map_one (onUnits v).symm)).trans (map_one f)
      map_mul' := fun x y ↦ (congrArg f (map_mul (onUnits v).symm (x v) (y v))).trans
        (map_mul f _ _) }
  have h : Continuous g := hf.comp ((units_back v).comp (continuous_apply v))
  obtain ⟨C,hC⟩ := prescribe_integral_units g h
  refine ⟨C,fun x ↦ ?_,fun w hw y ↦ ?_⟩
  · refine (hC (Pi.mulSingle (f:=fun z : Place K ↦ (integers z)ˣ) v (onUnits v x))).trans ?_
    change f ((onUnits v).symm (Pi.mulSingle (f:=fun z : Place K ↦ (integers z)ˣ) v (onUnits v x) v)) = f x
    rw [Pi.mulSingle_eq_same,MulEquiv.symm_apply_apply]
  refine (hC (Pi.mulSingle (f:=fun z : Place K ↦ (integers z)ˣ) w y)).trans ?_
  change f ((onUnits v).symm (Pi.mulSingle (f:=fun z : Place K ↦ (integers z)ˣ) w y v)) = 1
  rw [Pi.mulSingle_eq_of_ne hw.symm,map_one,map_one]

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.UnitExtension
end
end


-- Extended755.E258
section




/-! # A global twist removing inertia from a single full block -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open DirectArtin
open scoped Classical
universe u v
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 520000
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {z : Frobenius K}

open Infinity SinglePlace.Induction FiniteUnits OrdinaryGrading

/-- On inertia the given parameter is exactly the twist by the local
component of a continuous Hecke character of the same number field. -/
theorem global_character (P : DirectArtin.Family.{u}) (E : ArtinInputs.{u})
    (D : Parameter z n) (hn : 0 < n) (hm : D.N ^ (n-1) ≠ 0) :
    ∃ C : ClassChar K, (∀ i, (D.r (LocalWeil.incl z i)).val =
      (pull P.weilSystem C.fin z (LocalWeil.incl z i)).val • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ (w : Place K), w ≠ z.v → ∀ y, C.fin (single w y) = 1 := by
  obtain ⟨f,hf,h⟩ := local_character P E D hn hm
  obtain ⟨C,hC,ho⟩ := UnitExtension.prescribe_one z.v f hf
  refine ⟨C,fun i ↦ ?_,ho⟩
  rw [pull,MonoidHom.comp_apply,MonoidHom.comp_apply,
    (P.weilSystem.atFrob z).restriction,slot_unit,hC]
  exact h i

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end
