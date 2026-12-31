import BUFM.CurvePoint
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Algebraic.Integral
import CoreBatch00285
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import CoreBatch00259
import CoreBatch00113
import CoreBatch00283
import CoreBatch00277
import CoreBatch00103
import CoreBatch00281
import BUFM.ClosedSeries


-- Positive.IntegralUnderValuation
section





/-! # Bounding algebraic denominators for a valuation above the coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

variable {E : Type u} [Field E] [Algebra R E]

variable {A : ValuationSubring E} {h : ∀ x, algebraMap R E x ∈ A.toSubring}
set_option synthInstance.maxHeartbeats 180000

theorem integers (B : ValuationSubring E) : B.valuation.Integers B :=
  ⟨Subtype.val_injective,B.valuation_le_one,fun y hy ↦ ⟨⟨y,B.mem_of_valuation_le_one _ hy⟩,rfl⟩⟩

omit [IsAdicComplete (maximalIdeal R) R] [IsDiscreteValuationRing R] [IsDomain R] in
theorem integral_le (h : ∀ x, algebraMap R E x ∈ A.toSubring) {y : E}
    (hy : IsIntegral R y) : A.valuation y ≤ 1 := by
  letI : Algebra R A := ((algebraMap R E).codRestrict A.toSubring h).toAlgebra
  haveI : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq' rfl
  exact (A.valuation.mem_integer_iff y).mp ((integers A).mem_of_integral (hy.tower_top (A:=↥A)))

omit [IsAdicComplete (maximalIdeal R) R] [IsDiscreteValuationRing R] [IsDomain R] in
theorem denominator [Algebra.IsAlgebraic R E] (h : ∀ x, algebraMap R E x ∈ A.toSubring)
    (γ : A.ValueGroup) (hg : 0 < γ) :
    ∃ r : R, r ≠ 0 ∧ A.valuation (algebraMap R E r) ≤ γ := by
  obtain ⟨x,rfl⟩ := A.valuation_surjective γ
  obtain ⟨r,hr,hx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=R) x⁻¹).exists_integral_multiple
  refine ⟨r,hr,?_⟩
  have ht := integral_le h hx
  rw [Algebra.smul_def,map_mul,map_inv₀,← div_eq_mul_inv,div_le_one₀ hg] at ht
  exact ht

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.SmallPowers
section


/-! # Powers of the uniformizer tend to zero in every algebraic prolongation -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

variable {E : Type u} [Field E] [Algebra R E]

variable {A : ValuationSubring E} {h : ∀ x, algebraMap R E x ∈ A.toSubring}
set_option synthInstance.maxHeartbeats 180000

omit [IsAdicComplete (maximalIdeal R) R] [IsDiscreteValuationRing R] [IsDomain R] in
theorem uniformizer_small (hp : Irreducible π)
    (hl : IsLocalHom ((algebraMap R E).codRestrict A.toSubring h)) :
    A.valuation (algebraMap R E π) < 1 := by
  let f : R →+* A := (algebraMap R E).codRestrict A.toSubring h
  apply (A.valuation_lt_one_iff (f π)).mp
  exact fun hu ↦ hp.not_isUnit (hl.map_nonunit π hu)

omit [IsAdicComplete (maximalIdeal R) R] in
theorem power_bound [Algebra.IsAlgebraic R E] (hp : Irreducible π)
    (hl : IsLocalHom ((algebraMap R E).codRestrict A.toSubring h))
    (γ : A.ValueGroupˣ) :
    ∃ n : ℕ, ∀ x : R, π^n ∣ x → A.valuation (algebraMap R E x) < (γ : A.ValueGroup) := by
  have hg : (0 : A.ValueGroup) < γ := Units.zero_lt γ
  obtain ⟨r,hr,he⟩ := denominator h γ hg
  obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible hr hp
  refine ⟨n+1,?_⟩
  rintro x ⟨y,rfl⟩
  let f : R →+* A := (algebraMap R E).codRestrict A.toSubring h
  have hv : A.valuation (algebraMap R E u) = 1 :=
    (A.valuation_eq_one_iff (f u)).mp (u.isUnit.map f)
  have hm : A.valuation (algebraMap R E y) ≤ 1 := A.valuation_le_one (f y)
  rw [hu,map_mul,map_mul,hv,one_mul] at he
  rw [pow_succ,map_mul,map_mul,map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' hm)
    (lt_of_le_of_lt (mul_le_mul_right' he _) (mul_lt_of_lt_one_right hg (uniformizer_small hp hl)))

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.DigitContinuity
section




/-! # Continuity of the map from digit sequences to the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

variable {E : Type u} [Field E] [Algebra R E]

variable {A : ValuationSubring E} {h : ∀ x, algebraMap R E x ∈ A.toSubring}
set_option synthInstance.maxHeartbeats 180000

open Filter Topology Digits
variable [TopologicalSpace (ResidueField R)] [DiscreteTopology (ResidueField R)]

omit [IsAdicComplete (maximalIdeal R) R] in
theorem trunc_locally (π : R) (a : ResidueField R → R) (d : ℕ → ResidueField R) (n : ℕ) :
    ∀ᶠ e in 𝓝 d, trunc π a e n = trunc π a d n := by
  induction n generalizing d with
  | zero => simp [trunc]
  | succ n ih =>
    have hd : Continuous (fun e : ℕ → ResidueField R ↦ e ∘ Nat.succ) :=
      continuous_pi fun i ↦ continuous_apply (Nat.succ i)
    have hd' := hd.continuousAt (x:=d) |>.eventually (ih (d ∘ Nat.succ))
    have hf : ∀ᶠ e in 𝓝 d, e 0 = d 0 := by
      have hl : ∀ᶠ x in 𝓝 (d 0), x = d 0 := by simp [nhds_discrete]
      exact (continuous_apply 0).continuousAt.eventually hl
    filter_upwards [hf,hd'] with e he he'
    rw [trunc,trunc,he,he']

theorem continuous_series [Algebra.IsAlgebraic R E] (hp : Irreducible π)
    (hl : IsLocalHom ((algebraMap R E).codRestrict A.toSubring h))
    (a : ResidueField R → R) :
    letI := Valued.mk' A.valuation
    Continuous (algebraMap R E ∘ series hp a) := by
  letI := Valued.mk' A.valuation
  rw [continuous_iff_continuousAt]
  intro d s hs
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hs
  obtain ⟨n,hn⟩ := power_bound hp hl γ
  rw [Filter.mem_map]
  filter_upwards [trunc_locally π a d n] with e he
  apply hγ
  change A.valuation (algebraMap R E (series hp a e) - algebraMap R E (series hp a d)) < _
  rw [← map_sub]
  apply hn
  have ht := error hp a e n
  rw [he] at ht
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (error hp a d n) ht

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.CompactDigits
section


/-! # Compactness of the integer ring in an algebraic overfield -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

variable {E : Type u} [Field E] [Algebra R E]

variable {A : ValuationSubring E} {h : ∀ x, algebraMap R E x ∈ A.toSubring}
set_option synthInstance.maxHeartbeats 180000

open Digits

theorem compact_range [Algebra.IsAlgebraic R E] [Finite (ResidueField R)]
    (hl : IsLocalHom ((algebraMap R E).codRestrict A.toSubring h)) :
    letI := Valued.mk' A.valuation
    IsCompact (Set.range (algebraMap R E)) := by
  letI := Valued.mk' A.valuation
  letI : TopologicalSpace (ResidueField R) := ⊥
  haveI : DiscreteTopology (ResidueField R) := ⟨rfl⟩
  obtain ⟨π,hp⟩ := exists_irreducible R
  obtain ⟨a,ha⟩ := (residue_surjective (R:=R)).hasRightInverse
  have hc := isCompact_range (continuous_series hp hl a)
  rwa [Set.range_comp,(Digits.surjective hp ha).range_eq,Set.image_univ] at hc

omit [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem induced [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (hi : Function.Injective (algebraMap R E)) (hc : IsCompact (Set.range (algebraMap R E))) :
    letI := TopologicalSpace.induced (algebraMap R E) inferInstance
    CompactSpace R ∧ T2Space R ∧ IsTopologicalRing R ∧ Continuous (algebraMap R E) := by
  letI := TopologicalSpace.induced (algebraMap R E) inferInstance
  have ht := Topology.IsEmbedding.induced hi
  refine ⟨⟨ht.isCompact_iff.mpr (by rwa [Set.image_univ])⟩,ht.t2Space,?_,ht.continuous⟩
  exact {
    continuous_add := ht.continuous_iff.mpr (by
      simp only [Function.comp_def,map_add]
      exact (ht.continuous.comp continuous_fst).add (ht.continuous.comp continuous_snd))
    continuous_mul := ht.continuous_iff.mpr (by
      simp only [Function.comp_def,map_mul]
      exact (ht.continuous.comp continuous_fst).mul (ht.continuous.comp continuous_snd))
    continuous_neg := ht.continuous_iff.mpr (by
      simp only [Function.comp_def,map_neg]
      exact ht.continuous.neg) }

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.NonzeroTensor
section




/-! # Fixing a nonzero vector in a tensor factor -/
noncomputable section
namespace BUFM.Control.Adeles
open Module TensorProduct
universe u v w
set_option maxHeartbeats 1200000

variable {U : Type u} [AddCommGroup U]

theorem fix_vector (F V : Type u) [Field F] [AddCommGroup V] [Module F V] [Module F U]
    {v : U} (hv : v ≠ 0) :
    Function.Injective ((TensorProduct.mk F V U).flip v) := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem
    (show v ∉ (⊥ : Submodule F U) from hv) inferInstance
  intro x y h
  change x ⊗ₜ[F] v = y ⊗ₜ[F] v at h
  have he := congrArg (fun t ↦ TensorProduct.rid F V (TensorProduct.map (LinearMap.id : V →ₗ[F] V) f t)) h
  simp only [map_tmul,rid_tmul,LinearMap.id_apply] at he
  exact smul_right_injective V hf he

end BUFM.Control.Adeles

end
end


-- Positive.UnramifiedEvaluation
section



/-! # The evaluation functional in an unramified principal series -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Adeles Adeles.IwahoriFixed Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

variable {V : Type u} [AddCommGroup V] [Module F V]
    [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ] {r : (Matrix ι ι P.F)ˣ →* Module.End F V}


omit [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ] in
theorem borel_integral (hχ : ∀ i t, d.order t = 0 → χ i t = 1)
    (g : P.standardB ι) (hg : UpperIntegral P.O g.val) : D.borelCharacter d hw χ g = 1 := by
  let t := P.diagonalMap ι g
  have ht (i : ι) : d.order (t i) = 0 := by
    apply d.zero_if (hg.2 i).1
    rw [Units.val_inv_eq_inv_val]
    exact (hg.2 i).2
  change (∏ i, w ^ (-Torus.exponent (D.e i) * d.order (t i))) * (∏ i, χ i (t i)) = 1
  simp only [ht,mul_zero,zpow_zero,hχ _ _ (ht _),prod_const_one,mul_one]

variable {D d hw}
namespace PrincipalEmbedding
variable (E : D.PrincipalEmbedding d hw r χ)

def value : V →ₗ[F] F :=
  (LinearMap.proj (1 : GL ι P.F)).comp ((induced (D.borelCharacter d hw χ)).subtype.comp E.map)

theorem translate (b : P.standardB ι) (x : V) :
    E.value (r b.val x) = D.borelCharacter d hw χ b * E.value x := by
  change (E.map (r b.val x)).val 1 = _
  rw [E.equiv,Series.action_eval,one_mul,← mul_one b.val]
  exact (E.map x).prop.1 b _

end PrincipalEmbedding

end Frame
end BUFM.Control.Panel

end
end


-- Positive.EmbeddedFixed
section


/-! # An irreducible subrepresentation has nonzero Iwahori invariants -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Adeles Adeles.IwahoriFixed Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

variable {V : Type u} [AddCommGroup V] [Module F V]
    [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ] {r : (Matrix ι ι P.F)ˣ →* Module.End F V}


variable {D d hw}
namespace PrincipalEmbedding
variable (E : D.PrincipalEmbedding d hw r χ)

theorem not_zero [Nontrivial V] : ∃ v : V, E.value v ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  by_contra! he
  apply hv
  apply E.inj
  rw [map_zero]
  apply Subtype.ext
  funext g
  have h : (E.map (r g v)).val 1 = 0 := he _
  rw [E.equiv,Series.action_eval,one_mul] at h
  exact h

def eval [Nontrivial V] (hχ : ∀ i t, d.order t = 0 → χ i t = 1)
    (s : P.standardB ι) : Evaluation P.O s.val r where
  f := E.value
  nonzero := E.not_zero
  integral b hb v := by
    let u : P.standardB ι := ⟨b,hb.1⟩
    rw [E.translate u, D.borel_integral d hw hχ u hb,one_mul]
  step v hv := by
    rw [E.translate]
    exact mul_ne_zero ((Group.isUnit s).map (D.borelCharacter d hw χ)).ne_zero hv

include E in
theorem invariants [CharZero F] (hχ : ∀ i t, d.order t = 0 → χ i t = 1)
    (hr : IrreducibleSmooth (P := P) r) {K : Subgroup (GL ι P.F)}
    (hK : TriangularLevel P.O D.N K) (hc : IsCompact (K : Set (GL ι P.F)))
    (ho : ∀ U : OpenSubgroup (GL ι P.F), ∃ m, ∀ x, NearOne P.O P.π m x → x ∈ U)
    {s : GL ι P.F} (hs : Strict P.O P.π s) :
    ∃ y : V, y ≠ 0 ∧ ∀ g : K, r g.val y = y := by
  haveI := hr.nonzero
  have hB : s ∈ P.standardB ι := by
    change s.val.BlockTriangular id
    rw [hs.form.read]
    exact blockTriangular_diagonal _
  apply (E.eval hχ ⟨s,hB⟩).fixed hK hs (hr.on_compact K hc)
  intro v
  obtain ⟨U,hU⟩ := hr.smooth v
  obtain ⟨m,hm⟩ := ho U
  exact ⟨m,fun x hx ↦ hU _ (hm x hx)⟩

end PrincipalEmbedding

end Frame
end BUFM.Control.Panel

end
end


-- Positive.OldInvariants
section


/-! # The compact level at an old place under trivial Weil inertia -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Adeles Adeles.IwahoriFixed Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

variable {V : Type u} [AddCommGroup V] [Module F V]
    [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ] {r : (Matrix ι ι P.F)ˣ →* Module.End F V}


def contracting : GL ι P.F :=
  P.fullTorus ι (fun i ↦ P.uniformizer ^ (n-(D.e i).val))

def contractingShape : Strict P.O P.π D.contracting where
  form := ⟨fun i ↦ P.π^(n-(D.e i).val),fun i ↦ pow_ne_zero _ P.nonzero,by
    rw [contracting,Place.torus_matrix]
    simp [Units.val_pow_eq_pow_val,Place.uniformizer]⟩
  mem := P.integral
  nz := P.nonzero
  r i := n-(D.e i).val
  read _ := rfl
  gap i j hij := by
    have h : (D.e i).val < (D.e j).val := D.e.strictMono hij
    omega

variable {D d hw}

/-- A cuspidal support consisting entirely of unramified characters.
The embedding uses BZ, Theorems 2.5 and 2.9(a). -/
def UnramifiedSupport (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
    (r : GL ι P.F →* Module.End F V) : Prop :=
  ∃ χ : ι → P.Fˣ →* F, (∀ i t, d.order t = 0 → χ i t = 1) ∧
    Nonempty (D.PrincipalEmbedding d hw r χ)

theorem UnramifiedSupport.fixed [CharZero F] (h : D.UnramifiedSupport d hw r)
    (hr : IrreducibleSmooth (P := P) r) {K : Subgroup (GL ι P.F)}
    (hK : TriangularLevel P.O D.N K) (hc : IsCompact (K : Set (GL ι P.F)))
    (ho : ∀ U : OpenSubgroup (GL ι P.F), ∃ m, ∀ x, NearOne P.O P.π m x → x ∈ U) :
    ∃ y : V, y ≠ 0 ∧ ∀ g : K, r g.val y = y := by
  obtain ⟨χ,hχ,⟨E⟩⟩ := h
  exact E.invariants hχ hr hK hc ho D.contractingShape

end Frame
end BUFM.Control.Panel

end
end


-- Positive.UnramifiedPrincipalFactor
section


/-! # Restriction of the local factor to the arithmetic level away from the coefficient prime -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Adeles.IwahoriFixed
universe u v w
set_option maxHeartbeats 1200000

variable {H V F : Type u} [Group H] [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {r : H →* Module.End F V}

structure UnramifiedPrincipalFactor (n : ℕ) (r : H →* Module.End F V) where
  P : Place.{u}
  ι : Type u
  [fin : Fintype ι]
  [ord : LinearOrder ι]
  D : Frame P ι n
  d : P.Valuation
  [units : TopologicalSpace P.Fˣ]
  [top : TopologicalSpace (GL ι P.F)]
  [group : IsTopologicalGroup (GL ι P.F)]
  cofinal : ∀ U : OpenSubgroup (GL ι P.F), ∃ m, ∀ x, NearOne P.O P.π m x → x ∈ U
  K : Subgroup (GL ι P.F)
  level : TriangularLevel P.O D.N K
  compact : IsCompact (K : Set (GL ι P.F))
  projection : H →* K
  s : GL ι P.F →* Module.End F V
  agree : ∀ g, r g = s (projection g).val
  smooth : Frame.IrreducibleSmooth (P := P) s
  root : F
  nonzero : root ≠ 0
  principal : D.UnramifiedSupport d nonzero s

theorem UnramifiedPrincipalFactor.fixed [CharZero F] (C : UnramifiedPrincipalFactor n r) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, r g v = v := by
  letI := C.fin
  letI := C.ord
  letI := C.top
  letI := C.group
  letI := C.units
  obtain ⟨v,hv,h⟩ := C.principal.fixed C.smooth C.level C.compact C.cofinal
  exact ⟨v,hv,fun g ↦ by rw [C.agree];exact h _⟩

end BUFM.Control.Panel

end
end


-- Positive.EvaluationOnJacquetQuotient
section



/-! # Evaluation at the identity on Jacquet coinvariants -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

variable [TopologicalSpace P.Fˣ] [TopologicalSpace (GL ι P.F)]
    [IsTopologicalGroup (GL ι P.F)]
variable {D d hw}
namespace PrincipalEmbedding
variable (E : D.PrincipalEmbedding d hw r χ) (A : D.PrincipalEmbedding d hw r ψ)

theorem trivial_upper (u : D.H) (v : V) : E.value (r u.val v) = E.value v := by
  have hu := (D.large _).mp u.property
  let b : P.standardB ι := ⟨u.val,hu.1⟩
  have hd : P.diagonalMap ι b = 1 := funext fun i ↦ Units.ext (hu.2 i)
  change E.value (r b.val v) = _
  rw [E.translate,borelCharacter,MonoidHom.comp_apply,hd,map_one,one_mul]

theorem annihilates (x : V) (hx : Torus.image r D.H x = 0) : E.value x = 0 := by
  have hu : x ∈ coinvKer r D.H := (Submodule.Quotient.mk_eq_zero _).mp hx
  clear hx
  induction hu using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,v,rfl⟩ := ha
    exact (map_sub E.value _ _).trans (sub_eq_zero.mpr (E.trivial_upper u v))
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul a x _ h => rw [map_smul,h,smul_zero]

theorem torus (t : ι → P.Fˣ) (x : V) :
    E.value ((D.halfModulus d hw t)⁻¹ • r (P.fullTorus ι t) x) =
      diagonalCharacter χ 1 t * E.value x := by
  have hn := ((Group.isUnit t).map (D.halfModulus d hw)).ne_zero
  have ht := E.translate ⟨_,Place.torus_upper t⟩ x
  rw [borelCharacter,MonoidHom.comp_apply,Place.torus_project,MonoidHom.mul_apply] at ht
  rw [map_smul,smul_eq_mul]
  change E.value (r (P.fullTorus ι t) x) = _ at ht
  rw [ht,mul_assoc,inv_mul_cancel_left₀ hn]

end PrincipalEmbedding
end Frame
end BUFM.Control.Panel

end
end


-- Positive.DetectingASecondEmbedding
section


/-! # The first graded piece detected by a second principal embedding -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

variable [TopologicalSpace P.Fˣ] [TopologicalSpace (GL ι P.F)]
    [IsTopologicalGroup (GL ι P.F)]
variable {D d hw}
namespace PrincipalEmbedding
variable (E : D.PrincipalEmbedding d hw r χ) (A : D.PrincipalEmbedding d hw r ψ)

abbrev onQuotient (v : V) :=
  Torus.image (Series.action (D.borelCharacter d hw χ)) D.H (E.map v)

theorem kernel [CharZero F] (hc : IsCompact (D.N : Set (GL ι P.F))) (v : V)
    (h : E.onQuotient v = 0) : A.value v = 0 := by
  apply A.annihilates
  by_contra hv
  have hs := compact_smooth (D.borelCharacter d hw χ) hc
  have hr : Smooth (r.comp D.N.subtype) :=
    smooth_sub hs E.map E.inj (fun g ↦ E.equiv g.val)
  exact embedded_nonzero E.equiv E.inj hr hs D.subgroup D.conjugation
    (D.shape.exhausts D.small (fun _ hx ↦ (D.large _).mp hx)
      P.integral P.nonzero D.clear) hv h

theorem detected [CharZero F] [Nontrivial V] (hc : IsCompact (D.N : Set (GL ι P.F)))
    (T : D.TorusFiltration d hw (Series.action (D.borelCharacter d hw χ)) χ) :
    ∃ m < T.length, (∃ v, E.onQuotient v ∈ T.space (m+1) ∧ A.value v ≠ 0) ∧
      ∀ x, E.onQuotient x ∈ T.space m → A.value x = 0 := by
  classical
  let Q := fun i ↦ ∃ x, E.onQuotient x ∈ T.space i ∧ A.value x ≠ 0
  have ht : Q T.length := by
    obtain ⟨x,hx⟩ := A.not_zero
    exact ⟨x,by rw [T.top];trivial,hx⟩
  have hz : ¬ Q 0 := by
    rintro ⟨x,hx,h⟩
    rw [T.zero,Submodule.mem_bot] at hx
    exact h (E.kernel A hc _ hx)
  have h : ∃ i, Q i := ⟨_,ht⟩
  have hn := Nat.find_spec h
  have hl := Nat.find_min' h ht
  cases e : Nat.find h with
  | zero => exact (hz (e ▸ hn)).elim
  | succ m =>
    refine ⟨m,by omega,by rwa [← e],?_⟩
    intro x hx
    by_contra he
    exact Nat.find_min h (show m < Nat.find h by omega) ⟨x,hx,he⟩

end PrincipalEmbedding
end Frame
end BUFM.Control.Panel

end
end


-- Positive.MatchingInducingCharacters
section


/-! # Uniqueness of principal support with multiplicities -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

variable [TopologicalSpace P.Fˣ] [TopologicalSpace (GL ι P.F)]
    [IsTopologicalGroup (GL ι P.F)]
variable {D d hw}
namespace PrincipalEmbedding
variable (E : D.PrincipalEmbedding d hw r χ) (A : D.PrincipalEmbedding d hw r ψ)

theorem torus_layer (t : ι → P.Fˣ) (c : F) (x : V) :
    E.onQuotient ((D.halfModulus d hw t)⁻¹ • r (P.fullTorus ι t) x - c • x) =
    D.normalizedJacquet d hw (Series.action (D.borelCharacter d hw χ)) t (E.onQuotient x)
      - c • E.onQuotient x := by
  unfold onQuotient
  rw [map_sub,map_smul,E.equiv,map_smul,map_sub,map_smul,map_smul]
  rfl

include E A in
theorem permutation [CharZero F] [Nontrivial V] (hc : IsCompact (D.N : Set (GL ι P.F)))
    (h : D.GeometricalLemma d hw) :
    ∃ σ : Equiv.Perm ι, ∀ i, χ (σ i) = ψ i := by
  obtain ⟨T⟩ := h χ E.smooth
  obtain ⟨m,hm,⟨v,hv,hn⟩,hk⟩ := E.detected A hc T
  have he (t : ι → P.Fˣ) : diagonalCharacter ψ 1 t =
      diagonalCharacter χ (T.perm m) t := by
    apply mul_right_cancel₀ hn
    apply sub_eq_zero.mp
    let c := diagonalCharacter χ (T.perm m) t
    have hl := hk ((D.halfModulus d hw t)⁻¹ • r (P.fullTorus ι t) v - c • v) (by
      rw [E.torus_layer]
      exact T.quotient m hm t _ hv)
    rw [map_sub,A.torus,map_smul,smul_eq_mul] at hl
    exact hl
  refine ⟨T.perm m,fun i ↦ ?_⟩
  ext x
  have ht := he (D.unitAxis (D.e i) x)
  rw [D.unitAxis_value,D.unitAxis_value,D.e.symm_apply_apply] at ht
  exact ht.symm

end PrincipalEmbedding
end Frame
end BUFM.Control.Panel

end
end


-- Positive.ActionFromLevel
section



/-! # Actions of quotients of subgroups in the normalizer of a finite level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}
open Common
variable {Δ ι : Type u} [CommGroup Δ] {χ : U →* Δ}


theorem At.factor_action {H : Type u} [Group H] (h : T.At P U)
    (φ : H →* T.H) (δ : H →* Δ) (hs : Function.Surjective δ)
    (hn : ∀ t, φ t ∈ U.normalizer) (hk : ∀ t, δ t = 1 → φ t ∈ U) :
    ∃ _ : MulAction Δ X, ∀ t a, P.π (T.translate (φ t) a) = δ t • P.π a := by
  letI := T.act
  letI : MulAction H A := MulAction.compHom A φ
  have he : Descends P H := by
    constructor
    intro t a b he
    obtain ⟨x,rfl⟩ := (h.fibre _ _).mp he
    refine (h.fibre _ _).mpr ⟨⟨_,(Subgroup.mem_normalizer_iff.mp (hn t) _).mp x.prop⟩,?_⟩
    change T.translate (φ t * x.val * (φ t)⁻¹) (T.translate (φ t) a) =
      T.translate (φ t) (T.translate x.val a)
    rw [← translate_mul,inv_mul_cancel_right,translate_mul]
  obtain ⟨d,hd⟩ := he.factor δ hs fun t ht a ↦
    ((h.fibre _ _).mpr ⟨⟨_,hk t ht⟩,rfl⟩).symm
  exact ⟨d,fun t a ↦ (hd t a).symm⟩

theorem At.kernel_action (h : T.At P V) (hv : V = kernelGroup χ) (hs : Function.Surjective χ) :
    ∃ _ : MulAction Δ X, ∀ (u : U) a, P.π (T.translate u.val a) = χ u • P.π a := by
  exact h.factor_action U.subtype χ hs (kerNormal hv)
    fun u hu ↦ hv.symm ▸ kernel_mem u hu

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.AuxiliaryAction
section



/-! # The right action of the auxiliary diagonal quotient on the smallest level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}
open Common
variable {Δ ι : Type u} [CommGroup Δ] {χ : U →* Δ}


variable {δ : K →* Δ} {W : Subgroup T.H}

theorem Box.member (h : Box e U K V) (u : K) : e.incl u.val ∈ U :=
  (h.product _).mpr ⟨1,u,by rw [Subgroup.coe_one,one_mul]⟩

theorem local_kernel (δ : K →* Δ) (u : K) : u.val ∈ (kernelGroup δ).normalizer := by
  have hc (t : K) (x : G) (hx : x ∈ kernelGroup δ) :
      t.val*x*t.val⁻¹ ∈ kernelGroup δ := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact kernel_mem (t*v*t⁻¹) (by rw [map_mul,map_mul,show δ v = 1 from hv,
      mul_one,map_inv,mul_inv_cancel])
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨hc u g,fun h ↦ ?_⟩
  simpa only [Subgroup.coe_inv,inv_inv,← mul_assoc,inv_mul_cancel_left,
    inv_mul_cancel,one_mul,inv_mul_cancel_right] using hc u⁻¹ _ h

theorem Box.diagonal_normalizes (h : Box e U K V) (δ : K →* Δ) (u : K) :
    e.incl u.val ∈ (e.refineAt U (kernelGroup δ)).normalizer := by
  have ha := Subgroup.le_normalizer (h.member u)
  have hb := Subgroup.mem_normalizer_iff.mp (local_kernel δ u)
  apply Subgroup.mem_normalizer_iff.mpr
  intro t
  change t ∈ U ∧ e.proj t ∈ kernelGroup δ ↔
    e.incl u.val * t * (e.incl u.val)⁻¹ ∈ U ∧
      e.proj (e.incl u.val * t * (e.incl u.val)⁻¹) ∈ kernelGroup δ
  rw [← Subgroup.mem_normalizer_iff.mp ha t,map_mul,map_mul,map_inv,e.left,← hb]

theorem Box.auxiliary_action (h : Box e U K V) (hs : Function.Surjective δ)
    (a : T.At P (e.refineAt U (kernelGroup δ))) :
    ∃ _ : MulAction Δ X, ∀ (u : K) z, P.π (u.val⁻¹ • z) = δ u • P.π z := by
  have hi : Function.Surjective (δ⁻¹ : K →* Δ) := by
    intro d
    obtain ⟨u,hu⟩ := hs d⁻¹
    exact ⟨u,by rw [MonoidHom.inv_apply,hu,inv_inv]⟩
  have hk (u : K) (hu : δ⁻¹ u = 1) : e.incl u.val ∈ e.refineAt U (kernelGroup δ) := by
    refine ⟨h.member u,?_⟩
    change e.proj _ ∈ kernelGroup δ
    rw [e.left]
    exact kernel_mem u (inv_eq_one.mp hu)
  obtain ⟨d,hd⟩ := a.factor_action (e.incl.comp K.subtype) δ⁻¹ hi (h.diagonal_normalizes δ) hk
  refine ⟨d,fun u z ↦ ?_⟩
  rw [e.acts]
  simpa only [MonoidHom.comp_apply,Subgroup.subtype_apply,Subgroup.coe_inv,
    MonoidHom.inv_apply,map_inv,inv_inv] using hd u⁻¹ z

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.OutsideAction
section



/-! # The primary deck action after changing the auxiliary compact subgroup -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}
open Common
variable {Δ ι : Type u} [CommGroup Δ] {χ : U →* Δ}


theorem Part.normalizesAt (h : V = kernelGroup χ) (K : Subgroup G)
    (u : U) (hu : e.proj u.val = 1) : u.val ∈ (e.refineAt V K).normalizer := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro t
  change t ∈ V ∧ e.proj t ∈ K ↔ u.val * t * u.val⁻¹ ∈ V ∧ e.proj (u.val*t*u.val⁻¹) ∈ K
  rw [← Subgroup.mem_normalizer_iff.mp (kerNormal h u) t,map_mul,map_mul,map_inv,
    hu,inv_one,one_mul,mul_one]

theorem At.outside_action (h : T.At P (e.refineAt V K)) (hv : V = kernelGroup χ)
    (hs : ∀ d, ∃ u : U, χ u = d ∧ e.proj u.val = 1) :
    ∃ _ : MulAction Δ X, ∀ u : U, e.proj u.val = 1 → ∀ a,
      P.π (T.translate u.val a) = χ u • P.π a := by
  let W := (e.proj.comp U.subtype).ker
  have hw : Function.Surjective (χ.comp W.subtype) := by
    intro d
    obtain ⟨u,hu,hp⟩ := hs d
    exact ⟨⟨u,hp⟩,hu⟩
  have hn (w : W) : w.val.val ∈ (e.refineAt V K).normalizer :=
    Part.normalizesAt hv K _ w.prop
  have hk (w : W) (hw : χ w.val = 1) : w.val.val ∈ e.refineAt V K := by
    refine ⟨hv.symm ▸ kernel_mem w.val hw,?_⟩
    change e.proj w.val.val ∈ K
    rw [show e.proj w.val.val = 1 from w.prop]
    exact K.one_mem
  obtain ⟨d,hd⟩ := h.factor_action (U.subtype.comp W.subtype) (χ.comp W.subtype) hw hn hk
  exact ⟨d,fun u hu ↦ hd ⟨u,hu⟩⟩

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.ClosedMixedSpan
section


/-! # Closed spans with coefficient and target rings in separate universes -/
noncomputable section
namespace BUFM.Series.Separate
open IsLocalRing Polar Patch Filter
universe u v
variable {A : Type u} {R : Type v} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]
    {f : A →+* R} [IsLocalHom f]

theorem same_precision {a b : A} {n : ℕ}
    (h : πn (maximalIdeal A) n a = πn (maximalIdeal A) n b) :
    πn (maximalIdeal R) n (f a) = πn (maximalIdeal R) n (f b) := by
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  have he : Ideal.map f (maximalIdeal A ^ n) ≤ maximalIdeal R ^ n := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (Curves.map_local f) n
  exact he (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h))

variable [Algebra A R] [IsLocalHom (algebraMap A R)] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [IsHausdorff (maximalIdeal R) R]

theorem closed_span {m : ℕ} (v : Fin m → R) :
    ClosedAt (Submodule.span A (Set.range v)).toAddSubgroup := by
  intro x h
  choose y hy hxy using h
  choose c hc using fun n ↦ (Submodule.mem_span_range_iff_exists_fun A).mp
    (show y n ∈ Submodule.span A (Set.range v) from hy n)
  haveI : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  choose l hl using fun i ↦ scalar_limit (maximalIdeal A) (IsNoetherian.noetherian _)
    (fun n ↦ c n i)
  apply (Submodule.mem_span_range_iff_exists_fun A).mpr
  refine ⟨l,eq_of_precisions (maximalIdeal R) fun k ↦ ?_⟩
  have he := eventually_all.mpr (fun i ↦ hl i k)
  obtain ⟨n,hn,hk⟩ := (he.and ((eventually_ge_atTop k).filter_mono track_le)).exists
  symm
  refine (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right hk (hxy n))).trans ?_
  rw [← hc n,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul]
  exact congrArg (· * _) (same_precision (f := algebraMap A R) (hn i))

end BUFM.Series.Separate

end
end
