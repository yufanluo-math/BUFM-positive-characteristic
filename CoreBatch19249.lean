import DPeriodMarkerAt
import CoreBatch18211
import CoreBatch10564
import CoreBatch19225
import CoreBatch16198
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import CoreBatch10622
import ICombine
import CoreBatch10623
import CoreBatch19191
import CoreBatch10687


-- DPeriodProductAt
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

attribute [local instance] wint aint
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

open scoped TensorProduct
variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {ι : Type v} [Fintype ι] {π : V}

set_option linter.unusedSectionVars false
attribute [local instance] Unram.alg perfect_residue
variable [IsDomain V] [IsDiscreteValuationRing V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r" => RingHom.comp (ResidueField.map j) (residue V)
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p

variable [CharZero V] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [IsAdicComplete (maximalIdeal V) V] [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]

theorem product_at (A : Marker p f r) (b : Basis ι ℤ_[p] V)
    (hπ : Irreducible π) (ha : j π ≠ 0)
    (hz : z 0 = 0) (hne : z 1 ≠ 0) (h : ∀ n, step (j π) (p^f) (z (n+1)) = z n)
    (J : IT →+* (standardCp p).C)
    (hW : ∀ w, J (IL (input p w)) = theta p w)
    (hV : ∀ x : V, J (IR x) = emb (standardCp p) (j x).val)
    (hG : ∀ g x, autoA g (frobA p x) = frobA p (autoA g x)) :
    ∃ x : IT, J x = 0 ∧ Algebra.norm (Acris p) x ≠ 0 ∧
      Ext.op V (frobA p) x = patch (Ext.op V (constA p) A.d) (IR π)*x ∧
      Ext.orbit (frobA p) x f = IR π * x ∧
      ∀ g : G p, (∀ v, onIntegral g (j v) = j v) →
        (Ext.op V (autoA g) x = x ↔ ∀ n, onIntegral g (z n) = z n) := by
  obtain ⟨hp,e,he,hp'⟩ := parameter_data p hπ
  have h₁ : j π ∣ (p:Inertial.O p) := by simpa only [map_natCast] using map_dvd j hp
  have h₂ : (p:Inertial.O p) ∣ (j π)^e := by simpa only [map_natCast,map_pow] using map_dvd j hp'.dvd
  obtain ⟨t⟩ := digit A.pos h₁ h₂ h
  obtain ⟨v,n,y,hv,hψ,hφ,hn,hy,hc⟩ := t.eigen b A.pos he hz hne h h₁ h₂ hp hp'.dvd
  have hJ := t.evaluation A.pos hz h h₁ h₂ (j:=j) rfl ha hv hψ hy J hW hV
  let a₀ := Ext.op V (constA p) A.d
  obtain ⟨hb,hm,h₀,hP,_⟩ := digit_orbit r A.mean A.orbit A.fixed
  simp only [op_const] at hP
  have hP' : Partition (Ext.orbit (frobA p) a₀) f := hP
  have hf : Ext.orbit (frobA p) a₀ f = a₀ := by rw [Ext.orbit,op_const_frob,A.fixed]
  have hy₀ : Ext.orbit (frobA p) y f = IR π*y := hφ
  have hπ₀ : algebraMap ℤ_[p] (Acris p) (Algebra.norm ℤ_[p] π) ≠ 0 := by
    have he' := (parameter_norm hπ hp' he A.card).map (algebraMap ℤ_[p] (Acris p))
    rw [map_pow,map_natCast] at he'
    exact he'.ne_zero_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  refine ⟨Ext.product (frobA p) a₀ y f,?_,Ext.product_norm b hP' hy₀ hπ₀ hn,
    Ext.product_step hP' A.pos hf hy₀,Ext.product_shift hP' hf hy₀,?_⟩
  · have h₁' : J a₀ = 1 := marker_one A J hW hV
    have h₂' := congrArg J (Ext.product_corner (y:=y) hP' A.pos)
    rwa [map_mul,map_mul,h₁',one_mul,one_mul,hJ] at h₂'
  intro g hg
  refine (Ext.product_unit hP' A.pos _ (hG g) (marker_fix A hg)).trans ?_
  have hz' : digitLabel r (Ext.right ℤ_[p] (Witt p) V π) = 0 := by
    rw [label_right,RingHom.comp_apply,(kernel_uniformizer hπ _).mpr (dvd_refl _),map_zero,map_zero]
  have ht := t.stabilizer A.pos h h₁ h₂ hp hc (digitLabel r) (label_left r) hz' hb h₀ hm g (hg π)
  rw [op_const] at ht
  exact ht



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- DPeriodLineAt
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p
namespace At
variable (T : At P W)
local notation "Q" => extension T V M
local notation "X" => window T M

variable [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)

theorem line_at (A : Marker p f r₀) (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] M)
    (hbc : ∀ l, algebraMap V M (b l) = c l)
    (hj : ∀ x : V, i (algebraMap V M x) = (j x).val) (m : Mˣ)
    (hm : algebraMap V M π = m.val) (hπ : Irreducible π)
    (z : ℕ → Inertial.O p) (hz : z 0 = 0) (hne : z 1 ≠ 0)
    (h : ∀ n, step (j π) (p^f) (z (n+1)) = z n) :
    ∃ x : Abs, (X).Line i ((Q).apply (Ext.op V (constA p) A.d)) x m f ∧
      ∀ g : G p, (∀ v, onIntegral g (j v) = j v) →
        (Ext.op M (B.σ g).toAlgHom x = x ↔ ∀ n, onIntegral g (z n) = z n) := by
  have ha : j π ≠ 0 := by
    intro h₀
    have he := hj π
    rw [hm,h₀] at he
    exact (m.isUnit.map i).ne_zero he
  obtain ⟨x,hx,hn,h₁,h₂,hg⟩ := product_at A b hπ ha hz hne h
    (T.reduction (V:=V) i) T.reduction_left (T.reduction_right hj) T.action_comm
  refine ⟨(Q).apply x,?_,?_⟩
  · obtain ⟨u,hu,v,hv,he⟩ := T.norm_twist A.pos A.card hπ
    exact (X).from_integral Q T.integral b c hbc T.inj
      (t:=⟨W.t,W.positive⟩) T.tate.symm (T.divides _ hx) A.pos (marker_idem A)
      hm T.frobenius h₁ h₂ hn u hu v hv he
  intro g hgj
  rw [(Q).op_apply (autoA g) (B.σ g).toAlgHom (T.action g),
    ((Q).injective b c hbc T.inj).eq_iff]
  exact hg g hgj

theorem with_character (A : Marker p f r₀) (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] M)
    (hbc : ∀ l, algebraMap V M (b l) = c l)
    (hj : ∀ x : V, i (algebraMap V M x) = (j x).val)
    (hr : ∀ s, ∃ e : Fin f, residueIndex i s e.val)
    (hg : ∀ g x, d g (i x) = i x) (m : Mˣ)
    (hm : algebraMap V M π = m.val) (hπ : Irreducible π)
    (z : ℕ → Inertial.O p) (hz : z 0 = 0) (hne : z 1 ≠ 0)
    (h : ∀ n, step (j π) (p^f) (z (n+1)) = z n) :
    ∃ (χ : H →* Mˣ) (x : Abs),
      relativeUnit W i d χ m f ∧ (∀ g, χ g=1 ↔ ∀ n, onIntegral (d g) (z n) = z n) ∧
      (X).Line i ((Q).apply (Ext.op V (constA p) A.d)) x m f ∧
      ∀ g, Ext.op M (B.σ (d g)).toAlgHom x = R₁ (χ g).val*x := by
  have hf (g : H) (v : V) : onIntegral (d g) (j v) = j v := by
    apply Subtype.ext
    change d g (j v).val = (j v).val
    rw [←hj,hg]
  obtain ⟨x,hx,hs⟩ := T.line_at A b c hbc hj m hm hπ z hz hne h
  have ha (g : H) : Ext.op M (B.σ (d g)).toAlgHom ((Q).apply (Ext.op V (constA p) A.d)) =
      (Q).apply (Ext.op V (constA p) A.d) := by
    rw [(Q).op_apply (autoA (d g)) _ (T.action _),marker_fix A (hf g)]
  obtain ⟨χ,hχ,hU⟩ := character_from_line W i d m f x _ T.t (prime p) T.eigen' T.tate hr hg
    (fun g ↦ T.commute (d g)) ha hx
  exact ⟨χ,x,hU,fun g ↦ (hx.stab (hχ g)).trans (hs (d g) (hf g)),hx,hχ⟩


end At

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodFieldAt
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 9500
set_option maxHeartbeats 7600000
variable [IsDomain B.R]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "G₀" => LocalGroup V
local notation "K₀" => FractionRing V
local notation "A₀" => Coefficient.Closure V
variable [Algebra ℚ_[p] (FractionRing V)] [IsScalarTower ℤ_[p] ℚ_[p] (FractionRing V)]
    [FiniteDimensional ℚ_[p] (FractionRing V)]
    {ι₀ : FractionRing V →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {δ : LocalGroup V →* G p} {s : Coefficient.Closure V ≃+* SinglePlace.Hodge.TateFixed.A p}
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)
local notation "Full" => B.R ⊗[ℚ_[p]] K₀
local notation "R₂" => Ext.right ℚ_[p] B.R K₀
namespace At
variable (T : At P W)
local notation "Q" => extension T V K₀
local notation "X" => window T K₀

theorem over_field (A : Marker p f r₀) (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] K₀)
    (hbc : ∀ l, algebraMap V K₀ (b l) = c l)
    (hj : ∀ x : V, ι₀ (algebraMap V K₀ x) = (j x).val)
    (hr : ∀ τ, ∃ e : Fin f, residueIndex ι₀ τ e.val)
    (hi : ∀ x, s (algebraMap K₀ A₀ x) = ι₀ x) (hd : ∀ g x, δ g (s x) = s (g x))
    (hπ : Irreducible π) :
    ∃ (Y : Chain (algebraMap V A₀ π) (p^f)) (χ : G₀ →* K₀ˣ) (x : Full),
      relativeUnit W ι₀ δ χ (parameterUnit π hπ) f ∧
      (∀ g, χ g=1 ↔ ∀ n, g (Y.x n) = Y.x n) ∧
      (X).Line ι₀ ((Q).apply (Ext.op V (constA p) A.d)) x (parameterUnit π hπ) f ∧
      ∀ g, Ext.op K₀ (B.σ (δ g)).toAlgHom x = R₂ (χ g).val*x := by
  obtain ⟨Y⟩ := Chain.exists (algebraMap V A₀ π) (Nat.one_lt_pow A.pos.ne' (Fact.out : p.Prime).one_lt)
  have hπ' : j π ≠ 0 := by
    intro h₀
    have he := hj π
    rw [h₀] at he
    exact ((parameterUnit π hπ).isUnit.map ι₀).ne_zero he
  have he : s (algebraMap V A₀ π) = (j π).val := by
    rw [IsScalarTower.algebraMap_apply V K₀ A₀,hi,hj]
  obtain ⟨z,hz,hne,h,hz'⟩ := transport_chain j hπ' s he Y
  have hg (g : G₀) (x : K₀) : δ g (ι₀ x) = ι₀ x := by rw [←hi,hd,AlgEquiv.commutes]
  obtain ⟨χ,x,hU,hs,hx,hχ⟩ := T.with_character A b c hbc hj hr hg (parameterUnit π hπ)
    rfl hπ z hz hne h
  refine ⟨Y,χ,x,hU,?_,hx,hχ⟩
  intro g
  rw [hs]
  apply forall_congr'
  intro n
  rw [Subtype.ext_iff]
  change δ g (z n).val = (z n).val ↔ _
  rw [hz',hd,s.injective.eq_iff]


end At

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodFiniteAt
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 9500
set_option maxHeartbeats 7600000
variable [IsDomain B.R]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "G₀" => LocalGroup V
local notation "K₀" => FractionRing V
local notation "A₀" => Coefficient.Closure V
variable [Algebra ℚ_[p] (FractionRing V)] [IsScalarTower ℤ_[p] ℚ_[p] (FractionRing V)]
    [FiniteDimensional ℚ_[p] (FractionRing V)]
    {ι₀ : FractionRing V →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {δ : LocalGroup V →* G p} {s : Coefficient.Closure V ≃+* SinglePlace.Hodge.TateFixed.A p}
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)
local notation "Full" => B.R ⊗[ℚ_[p]] K₀
local notation "R₂" => Ext.right ℚ_[p] B.R K₀
namespace At
variable (T : At P W)
local notation "Q" => extension T V K₀
local notation "X" => window T K₀

variable [TopologicalSpace V] [CompactSpace V] [T2Space V] [IsTopologicalRing V]
include T

theorem finite_at (F : FiniteReciprocity.{u}) (A : Marker p f r₀)
    (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] K₀)
    (hbc : ∀ l, algebraMap V K₀ (b l) = c l)
    (hj : ∀ x : V, ι₀ (algebraMap V K₀ x) = (j x).val)
    (hr : ∀ τ, ∃ e : Fin f, residueIndex ι₀ τ e.val)
    (hi : ∀ x, s (algebraMap K₀ A₀ x) = ι₀ x) (hd : ∀ g x, δ g (s x) = s (g x))
    (hπ : Irreducible π) :
    ∃ ξ : G₀ →* Vˣ, LubinAtFiniteLevels hπ ξ ∧
      relativeUnit W ι₀ δ ((unitsInto V).comp ξ) (parameterUnit π hπ) f := by
  obtain ⟨Y,χ,x,hU,hs,hx,hχ⟩ := T.over_field A b c hbc hj hr hi hd hπ
  have hp (u : Vˣ) : ∃ (Z : Chain (algebraMap V A₀ (π*u.val)) (p^f)) (κ : G₀ →* K₀ˣ),
      (∀ g, κ g=1 ↔ ∀ n, g (Z.x n) = Z.x n) ∧
      ∀ g : G₀, ResiduePower V g (Nat.card (ResidueField V)) → κ g = χ g * unitsInto V u := by
    have hπ' : Irreducible (π*u.val) := (irreducible_mul_units u).mpr hπ
    obtain ⟨Z,κ,y,_,hs',hy,hκ⟩ := T.over_field A b c hbc hj hr hi hd hπ'
    refine ⟨Z,κ,hs',?_⟩
    intro g hg
    rw [A.card] at hg
    have hf := transport_frob s δ hd hg
    obtain ⟨w,hw,hb,hw',hg'⟩ := T.one_generator A hf
    obtain ⟨v,hv,hφ,hv',hg''⟩ := T.one_twist (M:=K₀) A b hπ u hf
    have he : parameterUnit (π*u.val) hπ' = parameterUnit π hπ * unitsInto V u :=
      Units.ext (map_mul (algebraMap V K₀) π u.val)
    rw [he] at hy
    exact hx.change_parameter A.pos hy w hw hb hw' v hv hφ hv' (B.σ (δ g)).toAlgHom
      hg' hg'' (hχ g) (hκ g)
  obtain ⟨ξ,hξ,he⟩ := ProPresentation.Division.match_symbol F hπ χ Y hs hp
  rw [he] at hU
  exact ⟨ξ,hξ,hU⟩



end At

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodSymbols
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Constants Fundamental
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
attribute [local instance] perAlg wint aint Unram.alg perfect_residue crystallineAlg
set_option maxRecDepth 9500
set_option maxHeartbeats 8500000

theorem symbol_family (F : FiniteReciprocity.{u}) {Φ : Rational.PeriodRings}
    [IsDomain (Φ.cris p).R] {P : ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData}
    (T : At P W) : overFiniteSymbols Φ P W := by
  intro V _ _ _ _ _ κ
  letI := (rationalScalar κ).toAlgebra
  intro _ i s d hi hd π hπ
  letI := κ.toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] (FractionRing V.D) :=
    IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=FractionRing V.D) fun x ↦
      (IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
        ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x).symm
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map κ
  haveI : IsIntegralClosure V.D ℤ_[p] (FractionRing V.D) :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  haveI : NoZeroSMulDivisors ℤ_[p] V.D := by
    refine ⟨?_⟩
    intro c x h
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with hc|hx
    · exact Or.inl ((Coefficient.injective κ) (hc.trans (map_zero κ).symm))
    · exact Or.inr hx
  haveI : Module.Free ℤ_[p] V.D := Module.free_of_finite_type_torsion_free'
  haveI : IsLocalization (Algebra.algebraMapSubmonoid V.D (nonZeroDivisors ℤ_[p])) (FractionRing V.D) :=
    IsIntegralClosure.isLocalization ℤ_[p] ℚ_[p] (FractionRing V.D) V.D
  let b := Module.Free.chooseBasis ℤ_[p] V.D
  let c := Basis.localizationLocalization ℚ_[p] (nonZeroDivisors ℤ_[p]) (FractionRing V.D) b
  have hbc : ∀ l, algebraMap V.D (FractionRing V.D) (b l) = c l :=
    fun l ↦ (Basis.localizationLocalization_apply ℚ_[p] (nonZeroDivisors ℤ_[p])
      (FractionRing V.D) b l).symm
  let j := integralLabel V.D (i.restrictScalars ℤ_[p])
  haveI : IsLocalHom j := integralLabel.local_map _
  obtain ⟨A⟩ := marker_at b (ResidueField.map j) hπ rfl
  have hj : ∀ x : V.D, i (algebraMap V.D (FractionRing V.D) x) = (j x).val := fun _ ↦ rfl
  exact T.finite_at F A b c hbc hj (exists_residueIndex V κ i) hi hd hπ

theorem actual_symbols (F : FiniteReciprocity.{u})
    (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z)) (p : ℕ) [Fact p.Prime] :
    overFiniteSymbols (actual.{u} Z hs hf h).family.base.rings.periods
      (actualP.{u} Z hs hs' hf h p) (actualW.{u} Z hs hs' hf h p) := by
  haveI : IsDomain ((actual.{u} Z hs hf h).family.base.rings.periods.cris p).R :=
    inferInstanceAs (IsDomain (Bcris p))
  exact symbol_family F (actualData.{u} Z hs hs' hf h p)




end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodCF
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
set_option maxHeartbeats 8000000
set_option maxRecDepth 9300

variable (F : FiniteReciprocity.{u})
    (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))
include F

/-- Remove the entire Lubin--Tate clause from the canonical input. -/
theorem actual_periods (H : ∀ (p : ℕ) [Fact p.Prime],
    Shared.UnramifiedCriterion ((actual.{u} Z hs hf h).family.field p)
      ((actual.{u} Z hs hf h).family.order p)) :
    FiniteSymbolPeriods hs' hf (actual.{u} Z hs hf h) where
  criterion := H
  lubinTate := actual_symbols F Z hs hs' hf h

/-- Same export via the existing Colmez--Fontaine comparison input in JrGeoSubobject. -/
theorem from_CF (H : ∀ (p : ℕ) [Fact p.Prime],
    Shared.ColmezFontaineCriterion ((actual.{u} Z hs hf h).family.field p)
      ((actual.{u} Z hs hf h).family.order p)) :
    FiniteSymbolPeriods hs' hf (actual.{u} Z hs hf h) :=
  actual_periods F Z hs hs' hf h
    (fun p _ ↦ Shared.ColmezFontaineCriterion.unramified _ _ (H p))




end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFNumeric
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open scoped TensorProduct
attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional ℚ_[p] M₀] [IsDomain B.R]
set_option maxHeartbeats 6500000

section
variable {k : Type v} {K R Y L : Type u} [Field k] [Field K] [CommRing R] [Algebra K R]
    [Algebra k R] [Algebra k K] [Field Y] [Field L] [Algebra K L] [Algebra K Y]
    {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

def lowerTest (h : FilteredTest.Operators.Compatible δ φ σ) (p : ℕ) (i : R →ₐ[K] Y)
    (l : L →ₐ[K] Y) (Λ : ℤ → Set Y) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V →
    ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Bijective ψ → (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    IsNilpotent (A : Module.End K V) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    let S := space h ψ A i l Λ f
    FiniteDimensional k S → inequalities v ψ A f ∧
      (∀ u : preserved ψ (⊤ : Submodule K V),
        hodge f ⊤ = Trivialization.newton v ψ ⊤ u → finrank K V ≤ finrank k S)

end

theorem numerical_iff
    (T : At P W) (hr : basicRatios P) (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (b : M →ₐ[ℚ_[p]] RootA) (e : M₀ →ₐ[ℚ_[p]] M) (σ : M₀ ≃ₐ[ℚ_[p]] M₀)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R)
    (hσ : ∀ x, copyOp (Change.frobenius D) (C (j x)) = C (j (σ x))) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y),
      (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      (descentTest (Shared.compatibility j σ hσ) p i l (steps W.t W.O.toSubring)
        (AtCoefficient.PrimitiveDescent.degree p) ↔
       lowerTest (Shared.compatibility j σ hσ) p i l (steps W.t W.O.toSubring)
        (AtCoefficient.PrimitiveDescent.degree p)) := by
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  constructor
  · intro H V _ _ _ hv ψ A f hp hq hn hf ha hd S hfin
    obtain ⟨hne,_,hrk⟩ := H V hv ψ A f hp hq hn hf ha hd
    exact ⟨hne hfin,fun u h ↦ ((hrk hfin u).mp h).ge⟩
  intro H V _ _ _ hv ψ A f hp hq hn hf ha hd
  have hm := H V hv ψ A f hp hq hn hf ha hd
  have hc := descent_from_inequalities T hr ht b e σ he j hσ i l hi hl ψ A f hn hf ha hd
  refine ⟨fun h ↦ (hm h).1,fun h ↦ (hc h).2.1,?_⟩
  intro hfin u
  obtain ⟨hw,heq⟩ := hm hfin
  obtain ⟨_,_,⟨U,_,_,_,he',_⟩,hrk⟩ := hc hw
  exact ⟨fun h ↦ le_antisymm (he'.le.trans U.finrank_le) (heq u h),fun h ↦ hrk h u⟩


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFUnder
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open scoped TensorProduct
attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional ℚ_[p] M₀] [IsDomain B.R]
set_option maxHeartbeats 6500000

theorem lower_from_cover
    (T : At P W) (hr : basicRatios P) (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (b : M →ₐ[ℚ_[p]] RootA) (e : M₀ →ₐ[ℚ_[p]] M) (σ : M₀ ≃ₐ[ℚ_[p]] M₀)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R)
    (hσ : ∀ x, copyOp (Change.frobenius D) (C (j x)) = C (j (σ x))) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y),
      (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      (∀ {V : Type u} [AddCommGroup V] [Module M₀ V] [FiniteDimensional M₀ V],
        0 < finrank M₀ V → ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[M₀] V),
        Function.Bijective ψ → (∀ x, A (ψ x) = (p:M₀) • ψ (A x)) →
        IsNilpotent (A : Module.End M₀ V) →
        Covers (Shared.compatibility j σ hσ) ψ A i l W.t W.O.toSubring
          (AtCoefficient.PrimitiveDescent.degree p)) →
      lowerTest (Shared.compatibility j σ hσ) p i l (steps W.t W.O.toSubring)
        (AtCoefficient.PrimitiveDescent.degree p) := by
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl H V _ _ _ hv ψ A f hp hq hn hf ha hd S hfin
  haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
  haveI : CharZero M₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] M₀).injective
  have hi' : Function.Injective i := by
    intro x y h
    apply P.inclusion
    rwa [←hi,←hi]
  have hl' (a) : l a ∈ W.O := by rw [hl];exact algebraic_integral W _
  have hk (a : M₀) : algebraMap M₀ P.Y a ∈ W.O := by rw [←l.commutes];exact hl' _
  have hr' := fixed_ratio (b:=b) hr (show ∀ y, b y ∈ maximalUnramified p ↔
    ∃ x, algebraMap M₀ M x = y from he) i l hi hl
  have hg := twists T ht i l b hi hl
  have hs := T.lines hσ i hi hk
  have hf' : Good f := ⟨hf,ha,hd⟩
  have hc := H hv ψ A hp hq hn
  have h₀ : AtCoefficient.PrimitiveDescent.degree p (1:M₀) = 0 := by
    rw [AtCoefficient.PrimitiveDescent.degree,map_one,Padic.valuation_one,Int.cast_zero,zero_div]
  have hval := unramified_degree (b.comp e) (fun x ↦ (he _).mpr ⟨x,rfl⟩)
  have hg' (c : ℚ_[p]) : i (algebraMap ℚ_[p] (rawRing.{u} B) c) =
      P.ι (algebraMap ℚ_[p] RootA c) := by
    rw [hi,P.ι.commutes]
    rfl
  have hw := hc.necessary h₀ hval hf' hfin W.nz W.positive (At.nonunit W)
    hl' (algebraic_integral W) hg' (unbounded_degree p)
  obtain ⟨w,hw',hφ⟩ := period_eigen T i hi
  have hne : (p:M₀) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hne' : (p:M₀) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  exact ⟨hw,fun u h ↦ (hc.rank hg hi' W.nz W.positive (At.nonunit W) hw' hl' hr' hf'
    hφ hne hne' hs At.leibniz hn hw u h).ge⟩


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- IAtLine
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p
namespace At
variable (T : At P W)
local notation "Q" => extension T V M
local notation "X" => window T M

variable [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)

attribute [local instance] closed_residue

theorem all_chain (a : Inertial.O p) (ha : a ≠ 0) (hq : 2 ≤ p ^ f) :
    ∃ z : ℕ → Inertial.O p, z 0 = 0 ∧ z 1 ≠ 0 ∧
      ∀ n, step a (p^f) (z (n+1)) = z n := by
  obtain ⟨C⟩ := Chain.exists (algebraMap (Inertial.O p) RootA a) hq
  let z : ℕ → Inertial.O p := fun n ↦ ⟨C.x n,isIntegral_trans _ (C.integral n)⟩
  refine ⟨z,Subtype.ext C.base,?_,?_⟩
  · intro hh
    exact C.nonzero_of (fun h₀ ↦ ha (Subtype.ext h₀)) 0 (congrArg Subtype.val hh)
  intro n
  apply Subtype.ext
  exact (step.map (Inertial.O p).val.toRingHom _ _ _).trans (C.recur n)

variable [IsFractionRing V M] [IsIntegralClosure V ℤ_[p] M]

theorem all_lines (i : M →ₐ[ℚ_[p]] RootA) (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] M)
    (hbc : ∀ l, algebraMap V M (b l) = c l) (hπ : Irreducible π) :
    ∃ g : ℕ, 0 < g ∧ Nat.card (ResidueField V) = p^g ∧ ∃ m : Mˣ, algebraMap V M π = m.val ∧
      ∃ x b : Abs, (X).Line i b x m g := by
  let j := integralLabel V (i.restrictScalars ℤ_[p])
  haveI : IsLocalHom j := integralLabel.local_map _
  obtain ⟨A⟩ := marker_at b (ResidueField.map j) hπ rfl
  let g := Nat.log p (Nat.card (ResidueField V))
  let m := Units.mk0 (algebraMap V M π)
    ((map_ne_zero_iff _ (IsFractionRing.injective V M)).mpr hπ.ne_zero)
  have hj : ∀ x : V, i (algebraMap V M x) = (j x).val := fun _ ↦ rfl
  have ha : j π ≠ 0 := by
    intro h₀
    have he := hj π
    rw [h₀] at he
    exact (m.isUnit.map i).ne_zero he
  obtain ⟨z,hz,hne,h⟩ := all_chain (f:=g) (j π) ha
    (Nat.one_lt_pow A.pos.ne' (Fact.out : p.Prime).one_lt)
  obtain ⟨x,hx,_⟩ := T.line_at A b c hbc hj m rfl hπ z hz hne h
  exact ⟨g,A.pos,A.card,m,rfl,x,_,hx⟩


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- JActualRay
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent BUFM.Periods.Specializations
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
set_option maxHeartbeats 6200000
variable [IsDomain B.R]

def algebraic (p : ℕ) [Fact p.Prime] : A p →ₐ[ℚ_[p]] (standardCp p).C :=
  {emb (standardCp p) with commutes' := fun _ ↦ rfl}

theorem continuous_p (p : ℕ) [Fact p.Prime] : ContinuousSMul ℚ_[p] (standardCp p).C := by
  letI : NormedSpace ℚ_[p] (standardCp p).C := { 
    norm_smul_le q z := by
      have e : ‖algebraMap ℚ_[p] (standardCp p).C q‖=‖q‖ := base_norm q
      rw [Algebra.smul_def,norm_mul,e] }
  infer_instance

namespace At
variable (T : At P W)

include T in
theorem regular {x : W.O} (z : B.R) (hz : D.φ z=(p:B.R)*z)
    (he : inField P z=x.val) (hx : W.θ x=0) :
    ∃ c, x=(⟨W.t,W.positive⟩ : W.O)*algebraMap ℚ_[p] W.O c := by
  obtain ⟨a,ha⟩ := T.divides _ hx
  have he' : inField P z = W.t*a.val :=
    he.trans (congrArg Subtype.val ha)
  let y := z*T.t⁻¹.val
  have hy : y*T.t.val=z := by unfold y;rw [mul_assoc,Units.inv_mul,mul_one]
  have hi : inField P y=a.val := by
    apply mul_right_cancel₀ W.nz
    rw [←T.tate,←map_mul,hy,he',T.tate,mul_comm]
  have hp : (p:B.R) ≠ 0 := by
    rw [←map_natCast (algebraMap ℚ_[p] B.R)]
    exact (map_ne_zero_iff _ (algebraMap ℚ_[p] B.R).injective).mpr
      (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have hφ : D.φ y=y := by
    apply mul_right_cancel₀ (mul_ne_zero hp T.t.ne_zero)
    rw [←T.eigen,←map_mul,hy,hz,T.eigen,mul_left_comm y,hy]
  obtain ⟨c,hc⟩ := fixed_raw W y (hi.symm ▸ a.property) hφ
  rw [hc,raw_scalar] at hi
  exact ⟨c,ha.trans (congrArg _ (show a = algebraMap ℚ_[p] W.O c from Subtype.ext hi.symm))⟩

def ray : BUFM.Periods.Specializations.Ray ℚ_[p] (standardCp p).C W.O where
  θ := W.θ.toRingHom
  s := algebraMap ℚ_[p] W.O
  commute := W.θ.commutes
  t := ⟨W.t,W.positive⟩
  nz e := W.nz (congrArg Subtype.val e)
  kill := W.zero
  E x := ∃ z : B.R, D.φ z = (p:B.R)*z ∧ inField P z=x.val
  zero := ⟨0,by rw [map_zero,mul_zero],map_zero _⟩
  sub := by
    rintro x y ⟨z,hz,hx⟩ ⟨w,hw,hy⟩
    exact ⟨z-w,by rw [map_sub,hz,hw,mul_sub],by rw [map_sub,hx,hy];rfl⟩
  smul := by
    rintro c x ⟨z,hz,hx⟩
    exact ⟨algebraMap ℚ_[p] B.R c*z,
      by rw [map_mul,hz,D.φ.commutes,mul_left_comm],by rw [map_mul,hx,raw_scalar];rfl⟩
  regular := by
    rintro x ⟨z,hz,hx⟩
    exact T.regular z hz hx


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- IFibre
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p
namespace At
variable (T : At P W)
local notation "Q" => extension T V M
local notation "X" => window T M

variable [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)

attribute [local instance] closed_residue

variable [IsFractionRing V M] [IsIntegralClosure V ℤ_[p] M]

include T in
theorem scalar_from_integral (i : M →ₐ[ℚ_[p]] RootA)
    (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] M) (hbc : ∀ l, algebraMap V M (b l) = c l)
    (hπ : Irreducible π) (a : Mˣ) (hf : 0 < f) (d : ℤ)
    (ha : (Algebra.norm ℚ_[p] a.val).valuation = f * d) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : Abs, IsUnit x ∧ Ext.orbit D.φ x (f*n) * R₁ (a.val^n) = x ∧
      ∀ j s, Clean W.O.toSubring (weight i W.t s ^ d * read P s (Ext.orbit D.φ x j)) := by
  obtain ⟨g,hg,hq,m,hm,y,w,h⟩ := T.all_lines i b c hbc hπ
  obtain ⟨u,hu⟩ := ratio_unit b c hbc hg hπ hq m a hm d ha
  have hn : 0 < p^g-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hg.ne' (Fact.out : p.Prime).one_lt)
  obtain ⟨z,hz,he,hc⟩ := T.principal_at (M:=M) b (Nat.mul_pos hf (Nat.mul_pos hg hn)) hπ hq u
  rw [hu] at he
  obtain ⟨x,hx,hx',h'⟩ := h.combine a f (p^g-1) d hz he hc
  refine ⟨g*(p^g-1),Nat.mul_pos hg hn,x,hx,hx',?_⟩
  intro j s
  rw [←T.tate]
  exact h' j s


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFActual
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open Kummer
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 9000000
set_option maxRecDepth 9500

def lowerCriterion (P : PeriodField.{u} D) (W : P.Parameter) : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] RootA) (e : M₀ →ₐ[ℚ_[p]] M) (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    ∀ he : (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y),
    Shared.LocalScalars.arithmetic p σ →
    let j := Shared.LocalScalars.natural B b e he
    ∀ hσ : (∀ x, copyOp (Change.frobenius D) (C (j x)) = C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y),
      (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      lowerTest (Shared.compatibility j σ hσ) p i l (Shared.step P W)
        (AtCoefficient.PrimitiveDescent.degree p)

theorem criterion_iff [IsDomain B.R] (P : PeriodField.{u} D) (W : P.Parameter)
    (hs : senRational) (hf : completedFixed p)
    (T : At (W.asPeriods hs hf) (W.asValuation hs hf)) (hr : basicRatios (W.asPeriods hs hf))
    (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g) :
    Shared.UnramifiedCriterion P W ↔ lowerCriterion P W := by
  constructor <;> intro H M M₀ _ _ _ _ _ _ b e σ he hσ j hφ
  · letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    intro a i l hi hl
    letI : Algebra M₀ (W.asPeriods hs hf).Y := a
    exact (numerical_iff T hr ht b e σ he j hφ i l hi hl).mp (H b e σ he hσ hφ i l hi hl)
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro a i l hi hl
  letI : Algebra M₀ (W.asPeriods hs hf).Y := a
  exact (numerical_iff T hr ht b e σ he j hφ i l hi hl).mpr (H b e σ he hσ hφ i l hi hl)

theorem log_eigen (B : CrystallineRings) (hp : B.φ p (B.t p).val = (p : (B.cris p).R) * (B.t p).val)
    (g : G p) : (B.periods.log p).φ ((B.periods.log p).c g) =
      (p : (B.periods.cris p).R) * (B.periods.log p).c g := by
  let x := (Kummer.chosen p).coordinate g
  change B.φ p (B.inclusion p x * (B.t p).val) = (p : (B.cris p).R) * (B.inclusion p x * (B.t p).val)
  have hx : B.φ p (B.inclusion p x) = B.inclusion p x := (B.φ p).commutes _
  rw [map_mul,hx,hp,mul_left_comm]

variable (F : FiniteReciprocity.{u})
    (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))
include F

theorem finite_periods_iff :
    FiniteSymbolPeriods hs' hf (actual.{u} Z hs hf h) ↔
    ∀ (p : ℕ) [Fact p.Prime], lowerCriterion ((actual.{u} Z hs hf h).family.field p)
      ((actual.{u} Z hs hf h).family.order p) := by
  let R := actual.{u} Z hs hf h
  let A := R.family.base.rings
  have he (p : ℕ) [Fact p.Prime] : Shared.UnramifiedCriterion (R.family.field p) (R.family.order p)
      ↔ lowerCriterion (R.family.field p) (R.family.order p) := by
    haveI : IsDomain (A.periods.cris p).R := inferInstanceAs (IsDomain (Bcris p))
    let T := actualData.{u} Z hs hs' hf h p
    exact criterion_iff _ _ hs' (hf p) T (actual_ratios Z hs hs' hf h p) (log_eigen A T.eigen)
  exact ⟨fun E p _ ↦ (he p).mp (E.criterion p),
    fun E ↦ actual_periods F Z hs hs' hf h fun p _ ↦ (he p).mpr (E p)⟩


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFReady
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open scoped TensorProduct
attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional ℚ_[p] M₀] [IsDomain B.R]
set_option maxHeartbeats 6500000

open AtCoefficient.PrimitiveDescent
theorem ready
    (diff : ∀ x : B.R, ∃ y, D.φ y-y=x)
    (T : At P W) (hr : basicRatios P) (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (b : M →ₐ[ℚ_[p]] RootA) (e : M₀ →ₐ[ℚ_[p]] M) (σ : M₀ ≃ₐ[ℚ_[p]] M₀)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R)
    (hσ : ∀ x, copyOp (Change.frobenius D) (C (j x)) = C (j (σ x))) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y),
      (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      Stage (Shared.compatibility j σ hσ) i l W.t W.O.toSubring
        (AtCoefficient.PrimitiveDescent.degree p) (p:M₀) := by
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
  haveI : CharZero M₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] M₀).injective
  have hi' : Function.Injective i := by
    intro x y h
    apply P.inclusion
    rwa [←hi,←hi]
  have hl' (a) : l a ∈ W.O := by rw [hl];exact algebraic_integral W _
  have hk (a : M₀) : algebraMap M₀ P.Y a ∈ W.O := by rw [←l.commutes];exact hl' _
  have hr' := fixed_ratio (b:=b) hr (show ∀ y, b y ∈ maximalUnramified p ↔
    ∃ x, algebraMap M₀ M x = y from he) i l hi hl
  have hg := twists T ht i l b hi hl
  have hs := T.lines hσ i hi hk
  have hval := unramified_degree (b.comp e) (fun x ↦ (he _).mpr ⟨x,rfl⟩)
  obtain ⟨w,hw',hφ⟩ := period_eigen T i hi
  have hne : (p:M₀) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hne' : (p:M₀) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  refine ⟨⟨degree_mul p,degree_fixed σ⟩,hval,soluble diff,?_⟩
  intro V _ _ _ ψ A f o hf hb hc
  exact hc.frame hg hi' W.nz W.positive (At.nonunit W) hw' hl' hr' hf hφ hne hne'
    hs At.leibniz o.nil hb


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- IAll
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {f : ℕ}
namespace At
variable (T : At P W)
include T in
theorem scalar_periodic (i : M →ₐ[ℚ_[p]] RootA) (a : Mˣ) (hf : 0 < f) (d : ℤ)
    (ha : (Algebra.norm ℚ_[p] a.val).valuation = f * d) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : Abs, IsUnit x ∧ Ext.orbit D.φ x (f*n) * R₁ (a.val^n) = x ∧
      ∀ j s, Clean W.O.toSubring (weight i W.t s ^ d * read P s (Ext.orbit D.φ x j)) := by
  letI : Algebra ℤ_[p] M := ((algebraMap ℚ_[p] M).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ_[p] M).injective
  let S := integralClosure ℤ_[p] M
  haveI : Module.Finite ℤ_[p] S := IsIntegralClosure.finite ℤ_[p] ℚ_[p] M S
  have hfin : (algebraMap ℤ_[p] S).Finite := by
    have he : (algebraMap ℤ_[p] S).toAlgebra = (inferInstance : Algebra ℤ_[p] S) :=
      Algebra.algebra_ext _ _ (fun _ ↦ rfl)
    unfold RingHom.Finite
    rw [he]
    exact inferInstanceAs (Module.Finite ℤ_[p] S)
  obtain ⟨hl,hc,hr,hp⟩ := BUFM.PositiveBG.ProPresentation.Integers.integral_info p _ hfin
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain ℤ_[p] ℚ_[p] M
  have hi : Function.Injective (algebraMap ℤ_[p] S) := by
    intro x y h
    have hx := congrArg (algebraMap S M) h
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] M] at hx
    exact ((algebraMap ℚ_[p] M).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])) hx
  have hn : ¬IsField S := fun h ↦ IsDiscreteValuationRing.not_isField ℤ_[p]
    (isField_of_isIntegral_of_isField hi h)
  haveI : IsDiscreteValuationRing S :=
    ((IsDiscreteValuationRing.TFAE S hn).out 0 2).mpr (inferInstance : IsDedekindDomain S)
  haveI : CharZero S := inferInstanceAs (CharZero (integralClosure ℤ_[p] M))
  haveI : IsFractionRing S M :=
    IsIntegralClosure.isFractionRing_of_finite_extension ℤ_[p] ℚ_[p] M S
  haveI : CharP (ResidueField S) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [←map_natCast (IsLocalRing.residue S),residue_eq_zero_iff]
      exact hp)
  haveI : NoZeroSMulDivisors ℤ_[p] S := by
    refine ⟨?_⟩
    intro a x h
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with ha|hx
    · exact Or.inl (hi (ha.trans (map_zero _).symm))
    · exact Or.inr hx
  haveI : Module.Free ℤ_[p] S := Module.free_of_finite_type_torsion_free'
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors ℤ_[p])) M :=
    IsIntegralClosure.isLocalization ℤ_[p] ℚ_[p] M S
  let b := Module.Free.chooseBasis ℤ_[p] S
  let c := Basis.localizationLocalization ℚ_[p] (nonZeroDivisors ℤ_[p]) M b
  have hbc : ∀ l, algebraMap S M (b l) = c l :=
    fun l ↦ (Basis.localizationLocalization_apply ℚ_[p] (nonZeroDivisors ℤ_[p]) M b l).symm
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  exact T.scalar_from_integral i b c hbc hπ a hf d ha


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end
