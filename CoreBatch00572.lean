import CoreBatch00567
import BUFM.PolarizedSpan
import BUFM.AmbientSpan
import BUFM.ChosenBlocks
import BUFM.AbsoluteCM
import BUFM.EigenSigns
import CoreBatch00566
import CoreBatch00262
import BUFM.OrdinaryWeights
import BUFM.RationalStart
import BUFM.DepthDescent
import BUFM.LocalizedDepth
import CoreBatch00264


-- Extended755.E243
section


/-! # The character test on the full diagonal group. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
def assigned (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) : (ι → P.Fˣ) →* F :=
  D.halfModulus d hw * diagonalCharacter χ σ

theorem shifted_character (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (t : ι → P.Fˣ) :
    D.borelCharacter d hw χ ((system D hc).shift (axes D hc) σ t) =
      D.halfModulus d hw (t ∘ σ.symm) * diagonalCharacter χ σ t := by
  let f := D.halfModulus d hw * diagonalCharacter χ 1
  refine (congrArg f (shift_formula D hc σ t)).trans ?_
  rw [show f = D.halfModulus d hw * diagonalCharacter χ 1 from rfl,MonoidHom.mul_apply,permute_character]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
theorem tested_units (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (t : ι → P.Fˣ)
    (ht : ∀ i, d.order (t i) = 0) :
    (system D hc).sampled (D.borelCharacter d hw χ) (axes D hc) σ t
      (assigned D d hw χ σ t) := by
  apply Cells.sampled_unit
  · exact fun x hx ↦ unit_contracts D d ht ⟨x,hx⟩
  · have hi : ∀ i, d.order (t⁻¹ i) = 0 := by
      intro i
      rw [Pi.inv_apply,d.inverse,ht,neg_zero]
    exact fun x hx ↦ unit_contracts D d hi ⟨x,hx⟩
  · refine (shifted_character D d hw hc χ σ t).trans ?_
    rw [assigned,MonoidHom.mul_apply,
      all_units D d hw (t:=t ∘ σ.symm) (fun i ↦ ht _),all_units D d hw ht]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
theorem tested_leading (hroot : w^2 = (Fintype.card P.K:F))
    (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (l : ℕ) :
    (system D hc).sampled (D.borelCharacter d hw χ) (axes D hc) σ
      (D.cocharacter l) (assigned D d hw χ σ (D.cocharacter l)) := by
  letI : DecidablePred (· ∈ Rectangle.initial D.e l) :=
    fun i ↦ inferInstanceAs (Decidable ((D.e i).val < l))
  have h : ∀ i, (leadingForm D l).d i = if i ∈ Rectangle.initial D.e l then P.π else 1 := by
    intro i
    change (D.cocharacter l i).val = if (D.e i).val < l then P.π else 1
    rw [Frame.cocharacter]
    split <;> rfl
  apply sample_rectangle _ _ _ (standard_stabilizer D hc σ) D.small
    (Rectangle.initial_lt D.e l) (leadingForm D l) h P.residueDigits
  · exact fun x hx ↦ leading_contracts D l ⟨x,hx⟩
  · refine (shifted_character D d hw hc χ σ (D.cocharacter l)).trans ?_
    rw [leading_ratio D d hw hroot,assigned,MonoidHom.mul_apply,mul_assoc]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
theorem all_directions (hroot : w^2 = (Fintype.card P.K:F))
    (χ : ι → P.Fˣ →* F) :
    (system D hc).sufficient (D.borelCharacter d hw χ) (axes D hc) (assigned D d hw χ) := by
  intro σ L h
  exact torus_generated D.e P.uniformizer d.order d.mul d.uniformizer L
    (fun t ht ↦ h t (tested_units D d hw hc χ σ t ht))
    (fun l _ ↦ h _ (tested_leading D d hw hc hroot χ σ l))

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E244
section


/-! # The normalized filtration for two copies of the upper Borel. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
theorem normalize_layer {V : Type u} [AddCommGroup V] [Module F V]
    (A : Submodule F V) {x y : V} {a b : F} (ha : a ≠ 0)
    (h : y - (a*b) • x ∈ A) : a⁻¹ • y - b • x ∈ A := by
  have e := A.smul_mem a⁻¹ h
  rwa [smul_sub,← MulAction.mul_smul,inv_mul_cancel_left₀ ha] at e

def normalized (χ : ι → P.Fˣ →* F)
    (z : (system D hc).Flag (D.borelCharacter d hw χ) (axes D hc)
      (assigned D d hw χ) ⊥ Finset.univ) :
    D.TorusFiltration d hw (action (D.borelCharacter d hw χ)) χ where
  space := z.level
  length := z.length
  perm := z.order
  unique := z.distinct
  zero := z.first
  top := z.last
  quotient i hi t v hv :=
    normalize_layer (z.level i) (a:=D.halfModulus d hw t)
      (b:=diagonalCharacter χ (z.order i) t)
      (x:=v) (y:=(system D hc).travel (D.borelCharacter d hw χ) (axes D hc) t v)
      ((Group.isUnit t).map (D.halfModulus d hw)).ne_zero (z.law i hi t v hv)

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
include hc in
theorem geometric_in_frame [CharZero F] [LocallyCompactSpace (GL ι P.F)]
    (hroot : w^2 = (Fintype.card P.K:F))
    (hk : IsCompact (P.hyp ι : Set (GL ι P.F)))
    (hi : FactorsThrough (P.standardB ι) (P.hyp ι)) : D.GeometricalLemma d hw := by
  have hj : ∀ x : GL ι P.F, ∃ b ∈ (system D hc).B, ∃ k ∈ (P.hyp ι : Set _), x = b * k := by
    intro x
    obtain ⟨b,k,e⟩ := hi x
    exact ⟨b.val,b.property,k.val,k.property,e⟩
  intro χ _
  obtain ⟨z⟩ := (system D hc).filtration (D.borelCharacter d hw χ) (axes D hc)
    (assigned D d hw χ) hk hj (trivial_intersection D d hw hc χ)
      (all_directions D d hw hc hroot χ)
  exact ⟨normalized D d hw hc χ z⟩

end BUFM.PositiveBG.CellCalculation

end
end


-- BUFM.AllCoordinates
section


/-! # Simultaneous recovery from traces at a finite level -/

noncomputable section
namespace BUFM.Coord
open Matrix Signed

variable {G ι A L : Type*} [Group G] [Fintype ι] [DecidableEq ι] [CommRing A]
    [InvolutiveNeg L] {P : Paired ι A}
    {T : Subring A} [IsLocalRing T] [IsNoetherianRing T] [Module.Finite T A]
    {r : G →* Matrix ι ι A} {c : Labels P L}

/-- Matrix hypotheses in the normalized bases. The two transport conditions
are statements about entries of group algebra elements, before cutting
out the corresponding matrix units. -/
structure PointData (c : Labels P L) (T : Subring A) [IsLocalRing T]
    (r : G →* Matrix ι ι A) (β F : Matrix ι ι A) (t : Aˣ) : Prop where
  traces : ∀ g, trace (r g) ∈ T
  polarization : Polarized T r β
  symmetric : βᵀ = β
  chosen : F ∈ space T r
  unit : IsUnit F
  form : P.form = F * β
  simple : SimpleResidues T (fun i ↦ ((P.q i / P.q (P.star i) : Aˣ) : A))
  forward : ∀ i, ∃ X ∈ space T r, X i (c.base i) = 1
  backward : ∀ i, ∃ X ∈ space T r, IsUnit (X (c.base i) i)
  reference : ∀ u, Known T P t (c.ref u) ∨ Known T P t (c.ref (-u))

namespace PointData

variable {β F : Matrix ι ι A} {t : Aˣ} (d : PointData c T r β F t)
include d

theorem normalized : Normalized c T r := by
  obtain ⟨F',he⟩ := d.unit.exists_right_inv
  have hC := asymmetry_in_space d.polarization d.symmetric d.chosen he d.form
  have hd := dagger_in_space d.polarization d.chosen he d.form
  have hm := hC
  rw [asymmetry_diagonal] at hm
  have hu := simultaneous_projector d.simple hm
  have ht (i : ι) : stdBasisMatrix i (c.base i) 1 ∈ space T r := by
    obtain ⟨X,hx,h1⟩ := d.forward i
    have hh := sandwich hx (hu i) (hu (c.base i))
    rwa [h1] at hh
  refine ⟨d.traces,hd,hC,ht,?_⟩
  intro i
  obtain ⟨X,hx,hi⟩ := d.backward i
  obtain ⟨a,ha⟩ := hi.exists_right_inv
  have hs := sandwich hx (hu (c.base i)) (hu i)
  have hmem := trace_mem d.traces (times hs (ht i))
  rw [StdBasisMatrix.mul_same,mul_one,trace_unit] at hmem
  have hh := scale (inverse_in_ring hmem ha) hs
  rw [smul_stdBasisMatrix,smul_eq_mul,mul_comm,ha] at hh
  exact hh

theorem reference_ratios (i j : ι) : ((P.q i / P.q j : Aˣ) : A) ∈ T :=
  all_ratios d.normalized d.reference i j

theorem normalized_units (i : ι) : Known T P t i := known_all d.normalized d.reference i

theorem internal_entry (g : G) {i j : ι} (hij : c.lab i = c.lab j) : r g i j ∈ T :=
  internal d.normalized g hij

theorem invariant_entry_product [DecidableEq L] (l : List (G × ι × ι))
    (bal : Balanced (l.map fun a ↦ entry c (r a.1) a.2.1 a.2.2)) :
    (l.map fun a ↦ r a.1 a.2.1 a.2.2).prod ∈ T :=
  invariant_monomial d.normalized d.reference l bal

end PointData
end BUFM.Coord

end
end


-- BUFM.ArithmeticChart
section


/-! # A completed incidence chart from a tower and the ambient matrix map -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Flags Series Curves
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype T] [Fintype ξ] [Fintype J] [Finite Z] [CompactSpace U]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField Λ) p]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {e : U} {loss deg δ : ℕ}
    {z : Z} {ω : Z →* Oˣ} {D₀ n : T → ℕ}
    [Fintype (Cells P)] {X₀ : LocalValues L d ν}
    {ρ : F.Γ →* Point d (induced (residue Λ) ν)}
    (M : Tower F K m X₀ e H₀ v u root E loss)
    (hu : M.UniformReal z deg)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (D : ResidualData F v H₀ m X₀ ρ)
    (hpair : (ρ (v e)).mat.val = perm (d.π (ρ (v e)).tag))
    (B : BlockPlan F X₀ root z)
    {A : Presentation w d ν K m a} (hA : A.AtResidual X₀ (ρ.comp v))
open Geometry
namespace Tower
open Incidence Dual
variable {R X : Type u} [CommRing R] [TopologicalSpace X]
    {J₀ : Projection R X} {x : X} {mats : U → Mat ι R}
    {r dim : ℕ} {Ω : Ideal R → Prop}

def chart (M : Tower F K m X₀ e H₀ v u root E loss) (hu : M.UniformReal z deg)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (D : ResidualData F v H₀ m X₀ ρ)
    (hpair : (ρ (v e)).mat.val = perm (d.π (ρ (v e)).tag))
    (B : BlockPlan F X₀ root z) (hA : A.AtResidual X₀ (ρ.comp v))
    (hloc : NormalLocal Λ) (hr : ringKrullDim Λ = r)
    (hb : dim + loss = r + Fintype.card ι * Fintype.card J)
    (L₀ : AffineBranch J₀ x A.ideal) (he : A.Reads L₀ mats)
    (hf : ∀ q, Generic q → Ω (J₀.atPoint (L₀.incl q)) → finiteAt L₀.j q) :
    CompletedChart J₀ x (fun y ↦ ambientSpan P mats (F.q.comp v) (J₀.atPoint y)) Ω dim where
  T := SeriesRing
  I := A.ideal
  D := L₀
  span := A.SpansAt (F.q.comp v)
  pulls b := (Presentation.reads_span L₀ he b).mp
  normal := (completed_locus M hu CA norm D hpair B hA hloc hr hb).2
  pure := (completed_locus M hu CA norm D hpair B hA hloc hr hb).1
  finite := hf

end Tower
end BUFM.Polar

end
end


-- BUFM.CuspidalTerms
section



/-! # From the residual Hecke eigenvalues to cuspidality of each discrete term -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter
variable {I₀ : Type u} [Fintype I₀] {d₀ b : I₀ → ℕ} {S' : Set (Place K)}
    {r : ∀ a, cmGroup ρ →* Matrix (Fin (d₀ a)) (Fin (d₀ a)) k}
    {χ : cmGroup ρ → k}


def stringTrace (r : ∀ a, cmGroup ρ →* Matrix (Fin (d₀ a)) (Fin (d₀ a)) k)
    (b : I₀ → ℕ) (χ : cmGroup ρ → k) (g : cmGroup ρ) :=
  ∑ a, ∑ i ∈ Finset.range (b a), χ g ^ i * (r a g).trace

theorem string_lc (b : I₀ → ℕ) (hr : ∀ a, IsLocallyConstant (r a))
    (hχ : IsLocallyConstant χ) : IsLocallyConstant (stringTrace r b χ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  have he : ∀ᶠ x in 𝓝 g, ∀ a, r a x = r a g :=
    eventually_all.mpr fun a ↦ (IsLocallyConstant.iff_eventually_eq _).mp (hr a) g
  filter_upwards [he,(IsLocallyConstant.iff_eventually_eq _).mp hχ g] with x hx h
  simp only [stringTrace,hx,h]

variable [CharZero K]

theorem FinePoint.cuspidal [Infinite k] (B : FinePoint L p ρ) (C : Chebotarev K)
    (h : S'.Finite) (j : R →+* k) (hr : ∀ a, IsLocallyConstant (r a))
    (hχ : IsLocallyConstant χ) (hc : ∀ g : cmGroup ρ, Reduction.epsilon K p g.val = 1 → χ g = 1)
    (hf : ∀ z : Frobenius K, z.v ∉ S' → ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
      (cmResidual ρ j g).trace = stringTrace r b χ g)
    (hd : ∀ a, 0 < d₀ a) (hb : ∀ a, 0 < b a)
    (he : ∑ a, d₀ a * b a = Fintype.card ι) : ∀ a, b a = 1 := by
  have hh := B.ground.residual_agree C h j Matrix.trace _ (string_lc b hr hχ) hf
  have ht : Strings (testResidual p ρ j) (fun a ↦ (r a).comp (intoCM p ρ)) b
      (χ ∘ intoCM p ρ) := fun g ↦ hh (intoCM p ρ g)
  exact ht.lengths (B.cuts j) (fun g ↦ hc _ (test_cycl g)) hd hb he

end BUFM.Primes

end
end


-- BUFM.FamilyPoints
section


/-! # Obtaining the signed laws from polarized representations at every finite level -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing Filter
universe u v w
variable {S V κ : Type u} [CommRing S] [CommRing V] [Algebra S V] [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S} {T : System V κ I}

open Polar (Point Symmetry)
namespace System.Family
variable {U Z ι K : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B E : ℕ → Type u} [∀ n, CommRing (B n)] [Field K] [IsAlgClosed K]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U}
    {ω : Z →* Sˣ} {z : (d.δ.comp τ).ker → V}
    (H : Family T z ι B E K)


omit [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]
    [Nonempty ι] [IsAlgClosed K] in
theorem of_points
    (hs : (d.δ.comp τ) c = -1) (hc : ω (τ c) = 1)
    (hd : IsUnit (2 : S) ∨ Odd (Fintype.card ι)) (hf : ∀ i j, Q i j)
    (μ : Z →* Kˣ) (s : ∀ n, E n → U →* Point d μ)
    (he : ∀ n i x, (s n i x).tag = τ x)
    (hm : ∀ n i, H.r n i = evenMat (s n i) (he n i))
    (hr : ∀ n i, s n i c * s n i c = 1)
    (hx : ∀ n l, ∃ x, T.act n (algebraMap S V (ω l).val) = H.β n x ∧
      ∀ i, H.q n i x = (μ l).val) : Signs d τ c ω H := by
  refine ⟨hs,hc,hd,hf,?_,?_⟩
  · intro n i
    rw [hm]
    change (s n i (c*c)).mat.val = 1
    rw [map_mul,hr,Point.mat_one,Units.val_one]
  intro n g
  obtain ⟨x,hβ,hq⟩ := hx n (τ g.val)
  refine ⟨x,hβ,fun i ↦ ?_⟩
  rw [hm,hq]
  have ht := odd_trace (evenMat (s n i) (he n i)) (μ.comp τ) (s n i c).mat g
  rw [odd_action (s n i) (he n i) (show d.δ (τ c) = -1 from hs)] at ht
  exact ht

end System.Family
end BUFM.Patch

end
end


-- BUFM.Flag
section


/-! # The ordinary flag criterion over a geometric point -/

noncomputable section
namespace BUFM.Flag
open Matrix Polynomial Module

variable {K I G : Type*} [Field K] [Group I] [Group G] {n : ℕ}
    (r : I →* Matrix (Fin n) (Fin n) K) (χ : Fin n → I →* K)
    (R : G →* Matrix (Fin n) (Fin n) K)

/-- Full flags, extended by the whole space for indices at least n.
The inclusion below says that inertia acts by the prescribed scalar on
each successive quotient. -/
structure Ordered (F : ℕ → Space K n) : Prop where
  zero : F 0 = ⊥
  top : ∀ i, n ≤ i → F i = ⊤
  dim : ∀ i, i ≤ n → finrank K (F i) = i
  stable : ∀ i, Stable R (F i)
  increasing : ∀ i, i < n → F i ≤ F (i+1)
  graded : ∀ i (hi : i < n), F (i+1) ≤ grow r χ (F i) ⟨i,hi⟩

def stage (i : ℕ) : Space K n := accumulate r χ ⊥ ((List.finRange n).take i)

theorem stage_zero : stage r χ 0 = ⊥ := by simp [stage, accumulate]

theorem stage_succ {i : ℕ} (hi : i < n) :
    stage r χ (i+1) = grow r χ (stage r χ i) ⟨i,hi⟩ := by
  have h : i < (List.finRange n).length := by simpa using hi
  unfold stage
  rw [List.take_succ_eq_append_getElem h, List.getElem_finRange, accumulate_append]
  rfl

theorem stage_top (hz : ∀ h, word r χ (List.finRange n) h = 0) (i : ℕ) (hi : n ≤ i) :
    stage r χ i = ⊤ := by
  unfold stage
  rw [List.take_of_length_le (by simpa using hi)]
  exact top_of_product r χ (List.nodup_finRange n) hz

theorem stage_strict (c : Restriction r χ R)
    (hi : Function.Injective χ) (ht : ∀ g, trace (r g) = ∑ i, χ i g)
    (hz : ∀ h, word r χ (List.finRange n) h = 0) (i : ℕ) (h : i < n) :
    stage r χ i < stage r χ (i+1) := by
  have hl : i < (List.finRange n).length := by simpa using h
  have e : (List.finRange n).take i ++ (⟨i,h⟩ : Fin n) :: (List.finRange n).drop (i+1)
      = List.finRange n := by
    have e' := List.take_append_drop i (List.finRange n)
    rw [List.drop_eq_getElem_cons hl, List.getElem_finRange] at e'
    exact e'
  rw [stage_succ r χ h]
  apply strict_step r χ R c hi ht _ _ ((List.finRange n).drop (i+1))
  · rw [e]
    exact List.nodup_finRange _
  · rw [e]
    exact List.mem_finRange
  · rw [e]
    exact top_of_product r χ (List.nodup_finRange n) hz

theorem rank_chain (F : ℕ → Space K n) (h : ∀ i, i < n → F i < F (i+1))
    (i : ℕ) (hi : i ≤ n) : finrank K (F i) = i := by
  let d (j : ℕ) := finrank K (F j)
  have grow' (j : ℕ) (hj : j < n) : d j < d (j+1) :=
    Submodule.finrank_lt_finrank_of_lt (h j hj)
  have dist (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : d a + b ≤ d b + a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b h ih =>
      have := ih (by omega)
      have := grow' b hb
      omega
  have low := dist 0 i (Nat.zero_le i) hi
  have high := dist i n hi le_rfl
  have bound : d n ≤ n := by
    have hh := (F n).finrank_le
    simpa only [finrank_pi, Fintype.card_fin] using hh
  change d i = i
  omega

theorem ordered_stage (c : Restriction r χ R)
    (hi : Function.Injective χ) (ht : ∀ g, trace (r g) = ∑ i, χ i g)
    (hz : ∀ h, word r χ (List.finRange n) h = 0) : Ordered r χ R (stage r χ) := by
  have h := stage_strict r χ R c hi ht hz
  refine ⟨stage_zero _ _, stage_top _ _ hz, rank_chain _ h, ?_, fun i j ↦ (h i j).le, ?_⟩
  · intro i
    apply stable_accumulate r χ R c
    intro g x hx
    rw [Submodule.mem_bot] at hx
    rw [hx, mulVec_zero]
    exact Submodule.zero_mem _
  · intro i k
    exact le_of_eq (stage_succ r χ k)

theorem eq_stage {F : ℕ → Space K n} (hf : Ordered r χ R F)
    (hs : Ordered r χ R (stage r χ)) : F = stage r χ := by
  funext i
  induction i with
  | zero => rw [hf.zero, hs.zero]
  | succ i ih =>
    by_cases h : i < n
    · apply Submodule.eq_of_le_of_finrank_eq
      · rw [stage_succ _ _ h, ← ih]
        exact hf.graded i h
      · rw [hf.dim (i+1) h, hs.dim (i+1) h]
    · rw [hf.top _ (by omega), hs.top _ (by omega)]

/-- Equations on inertia suffice for the existence and uniqueness of the
ordinary flag. Only the trace part of the first equation is needed. -/
theorem unique_flag (c : Restriction r χ R) (hi : Function.Injective χ)
    (ht : ∀ g, trace (r g) = ∑ i, χ i g)
    (hz : ∀ h, word r χ (List.finRange n) h = 0) :
    ∃! F, Ordered r χ R F := by
  have hs := ordered_stage r χ R c hi ht hz
  exact ⟨stage r χ, hs, fun _ hf ↦ eq_stage r χ R hf hs⟩

theorem flag_image [IsAlgClosed K] (H : Subgroup G) [H.Normal]
    (ψ : Fin n → H →* K)
    (hc : ∀ (g : G) (h h' : H), (h' : G) = g⁻¹ * h * g → ∀ i, ψ i h = ψ i h')
    (hi : Function.Injective ψ)
    (ht : ∀ h : H, (R h).charpoly = ∏ i, (X - C (ψ i h)))
    (hz : ∀ h, word (R.comp H.subtype) ψ (List.finRange n) h = 0) :
    ∃! F, Ordered (R.comp H.subtype) ψ R F := by
  apply unique_flag _ _ _ _ hi (fun g ↦ trace_of_charpoly _ ψ g (ht g)) hz
  constructor
  · exact fun h ↦ ⟨h,rfl⟩
  · intro g h
    have hm : g⁻¹ * (h : G) * g ∈ H := by
      simpa using (inferInstance : H.Normal).conj_mem (h : G) h.property g⁻¹
    let h' : H := ⟨_,hm⟩
    refine ⟨h', ?_, hc g h h' rfl⟩
    change R (h : G) * R g = R g * R (g⁻¹ * (h : G) * g)
    rw [← map_mul, ← map_mul, ← mul_assoc g, ← mul_assoc g, mul_inv_cancel, one_mul]

end BUFM.Flag

end
end


-- BUFM.FromCompletion
section


/-! # Contraction of the distinguished generic point to an actual affine chart -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]


open Incidence Dual
variable {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X]
    {Δ : Type u} [Group Δ] {q : U →* Δ} {M : U → Mat ι R}
    [Fintype (Cells P)] {A : Presentation w d ν K m a}
    {B : Projection R X} {x : X} (D : AffineBranch B x A.ideal)

namespace Presentation

theorem choose_from_completion (H : LocalDimensions.{u}) (hc : IsClosed ({x} : Set X))
    (h : A.Reads D M) {Q : Ideal SeriesRing}
    (hs : A.SpansAt q Q) (hu : ∀ P ∈ A.ideal.minimalPrimes, P = Q) :
    ∃ y : Chosen X, y.flag = x ∧ ambientSpan P M q (B.atPoint y.generic) ∧
      ∀ r, r ∈ B.atPoint y.generic ↔
        ∀ s, Ideal.Quotient.mk A.ideal s = D.c (D.j r) → s ∈ Q := by
  let N := D.localMap H hc
  obtain ⟨b,hb,y,hy,he⟩ := N.chosen hu
  refine ⟨y,hy,?_,?_⟩
  · rw [he]
    apply (reads_span D h b).mpr
    rw [hb]; exact hs
  · intro r
    rw [he,show N.map b = D.incl (PrimeSpectrum.comap D.c b) from rfl,D.over,← hb]
    change D.c (D.j r) ∈ b.asIdeal ↔ ∀ s, Ideal.Quotient.mk A.ideal s = D.c (D.j r) →
      Ideal.Quotient.mk A.ideal s ∈ b.asIdeal
    constructor
    · exact fun h' _ e ↦ e.symm ▸ h'
    · intro h'
      obtain ⟨s,e⟩ := Ideal.Quotient.mk_surjective (D.c (D.j r))
      exact e ▸ h' s e

end Presentation
end BUFM.Polar

end
end


-- BUFM.GenericOldKernel
section



/-! # Generic old projection and separation at the p-adic places -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
namespace DominantChart
variable [IsNoetherianRing (ChartRing U)] [Fintype (Polar.Cells Q)] {i : T} {j : ResidueField R →+* ResidueField O} (D : N.DominantChart e χ G U c i δ j)
    {E : Type u} [Field E] {f₁ : MvPowerSeries N.coords (ChartRing U) →+* E}

abbrev toBase (f₁ : MvPowerSeries N.coords (ChartRing U) →+* E) :=
  f₁.comp (MvPowerSeries.C N.coords (ChartRing U))

omit [IsNoetherianRing (ChartRing U)]

theorem injective (hf : RingHom.ker f₁ = D.component.prime) :
    Function.Injective (toBase f₁) := by
  rw [RingHom.injective_iff_ker_eq_bot,toBase,← RingHom.comap_ker,hf]
  haveI := D.noeth
  exact D.component.dominant

theorem old (hf : RingHom.ker f₁ = D.component.prime) :
    RingHom.ker ((toBase f₁).comp (U.oldMap X.Coord)) = I₀ := by
  rw [← RingHom.comap_ker,(RingHom.injective_iff_ker_eq_bot _).mp (D.injective hf),
    ← RingHom.ker_eq_comap_bot,U.oldKernel]

theorem separate (hf : RingHom.ker f₁ = D.component.prime) (j : X.t) :
    ∃ v ∈ X.inertia j, Function.Injective (toBase f₁ ∘ FullSpace.weight (D.data j) v) := by
  obtain ⟨v,hv,a,ha,hd⟩ := FullSpace.distinct U D.frames D.points j
  exact ⟨v,hv,hd _ (fun h ↦ ha (D.injective hf (h.trans (map_zero _).symm)))⟩

end DominantChart
end Marking
end BUFM.Primes

end
end


-- BUFM.LaunchReduction
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Primes IsLocalRing InductionDomain SinglePrime
universe u
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}

/-- Both choices have the original cyclotomic kernel and real lift;
in characteristic two the minor and the avoidance data are taken
relative to the level-four field. -/
inductive Started (P : SinglePrime U V) (c : GK F) : Type (u+1) where
  | odd (hp : p ≠ 2)
      (A : (InductionDomain.full V p).Launch P (FieldView.identity F) c (oddFactor V) PEmpty.{u+1})
  | dyadic (hp : p = 2) (Z : Extension (InductionDomain.cyclotomic V p).baseGroup)
      (imaginary : Nonreal Z.E) (root : ∃ z : Z.E, IsPrimitiveRoot z (p^2))
      (A : (InductionDomain.cyclotomic V p).Launch P Z.view c 1 PUnit.{u+1})

theorem start_pair (C : Burnside.{u,u}) {φ : F →+* ℂ} {c : GK F} (hc : RealLift φ c)
    (h : 2 * Module.finrank F U.K * n + 1 ≤ Nat.card (ResidueField U.D.D))
    (P : SinglePrime U V) : Nonempty (Started P c) := by
  by_cases hp : p = 2
  · obtain ⟨Z,hr,⟨A⟩⟩ := dyadic_start P C hc.square h
    have hi : Nonreal Z.E := by
      obtain ⟨z,hz⟩ := hr
      apply nonreal_of_four (z := z)
      exact (show p^2 = (2 : ℕ)^2 by rw [hp]) ▸ hz
    exact ⟨.dyadic hp Z hi hr A⟩
  obtain ⟨A⟩ := odd_start P C hc.square h
  exact ⟨.odd hp A⟩

theorem torsion_of_launch (C : RayInput.{u,u}) (I : RationalInertia.{u})
    (stop : ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n → Least.{u,u} p n →
      ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
      FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
      ∀ (U : Curve.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
        (P : SinglePrime U V), Started P c → False) : TorsionTheorem.{u,u} := by
  apply torsion_of_rational C I
  intro p n _ hn hl F _ _ hF hI φ c hc U _ V h P
  obtain ⟨A⟩ := start_pair C.burnside hc h P
  exact stop p n hn hl F hF hI φ c hc U V P A

end BUFM.Reduction

end
end


-- BUFM.OrdinaryDepth
section


/-! # The ordinary part does not change under deepening the lower congruence -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
universe u
variable {G I J A X Y O : Type u} [Group G] [Fintype I] [Fintype J] [CommRing O]
    [MulAction G A] {N K L : Subgroup G} {s t : G}

namespace PositiveStep
variable {R : OrdinaryReps N s I} {π : A → Y} {q : Y → X}
    {U : Module.End O (X → O)} {V : Module.End O (Y → O)}

variable (h : PositiveStep N K L s)
    (hq : Function.Surjective q) (hπ : Function.Surjective π)
    (hL : ∀ a : A, ∀ v : L, π (v.val⁻¹ • a) = π a)
    (hK : ∀ a b, q (π a) = q (π b) → ∃ u : K, u.val⁻¹ • a = b)
    (hv : Acts R π V) (hu : Acts R (q ∘ π) U)

include h hq hπ hL hK hv hu
theorem ordinary [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {m : Ideal O} [IsHausdorff m O]
    {E : Module.End O (X → O)} {F : Module.End O (Y → O)}
    (e : OrdinaryPart m (Pi.basisFun O X) U E)
    (f : OrdinaryPart m (Pi.basisFun O Y) V F) :
    Function.Bijective (cut E F (LinearMap.funLeft O O q)) := by
  apply e.change_depth f
  · exact fun x ↦ (restriction hπ hv hu x).symm
  · intro x y he
    funext z
    obtain ⟨w,rfl⟩ := hq z
    exact congrFun he w
  · exact h.lands hq hπ hL hK hv

end PositiveStep
end BUFM.Control

end
end


-- BUFM.PositiveLevels
section



/-! # A single prescribed basis for all operators after changing the lower depth -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
universe u
variable {G I J A X Y O : Type u} [Group G] [Fintype I] [Fintype J] [CommRing O]
    [MulAction G A] {N K L : Subgroup G} {s t : G}

namespace PositiveStep
variable {R : OrdinaryReps N s I} {π : A → Y} {q : Y → X}
    {U : Module.End O (X → O)} {V : Module.End O (Y → O)}

variable (h : PositiveStep N K L s)
    (hq : Function.Surjective q) (hπ : Function.Surjective π)
    (hL : ∀ a : A, ∀ v : L, π (v.val⁻¹ • a) = π a)
    (hK : ∀ a b, q (π a) = q (π b) → ∃ u : K, u.val⁻¹ • a = b)
    (hv : Acts R π V) (hu : Acts R (q ∘ π) U)


open LinearMap Module
variable {ι κ : Type u} [Fintype κ] [DecidableEq κ]
    {m : Ideal O} [IsHausdorff m O] {z : ι → O}
    {T : ι → Module.End O (X → O)} {S : ι → Module.End O (Y → O)}
    {E : Module.End O (X → O)} {F : Module.End O (Y → O)}

include h hq hπ hL hK hv hu
theorem retained_basis [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : Retained m (Pi.basisFun O X) U T z E)
    (f : Retained m (Pi.basisFun O Y) V S z F)
    (hs : ∀ i x, T i x ∘ q = S i (x ∘ q))
    (B : Basis κ O (LinearMap.range E)) :
    ∃ B₀ : Basis κ O (LinearMap.range F), ∀ (L₀ : Module.End O (X → O))
      (L₁ : Module.End O (Y → O)), (∀ x, L₀ x ∘ q = L₁ (x ∘ q)) →
      toMatrix B₀ B₀ (push F L₁) = toMatrix B B (push E L₀) := by
  let A₀ := LinearMap.funLeft O O q
  have hd : ∀ x, A₀ (U x) = V (A₀ x) := fun x ↦ (restriction hπ hv hu x).symm
  have ht : ∀ i x, A₀ (T i x) = S i (A₀ x) := hs
  have hi : Function.Injective A₀ := by
    intro x y he
    funext z
    obtain ⟨w,rfl⟩ := hq z
    exact congrFun he w
  have hl : ∀ y, ∃ x, A₀ x = V y := h.lands hq hπ hL hK hv
  exact ⟨B.map (e.equiv f hd ht hi hl),fun _ _ he ↦ e.matrices f hd ht hi hl B he⟩

end PositiveStep
end BUFM.Control

end
end


-- BUFM.RecastModel
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000
variable {f : R →+* ResidueField Λ} {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {g : Λ →+* B} {μ : Z →* Bˣ}
variable [Fintype (Cells Q)] {r : Reps L ι Λ}

omit [Fintype ι] [DecidableEq ι] [Fintype (Cells Q)] in
theorem agree_shape {a b : Symmetry Q Z} (ha : Refines d a) (hb : Refines d b) : a = b := by
  have h₁ := ha.sign.symm.trans hb.sign
  have h₂ := ha.permutation.symm.trans hb.permutation
  cases a
  cases b
  dsimp only at h₁ h₂
  congr

omit [NumberField K] [Fintype T] in
theorem InfiniteModel.recast {Q' : ι → ι → Prop} {e' : Symmetry Q' Z} [Fintype (Cells Q')]
    (h : InfiniteModel p L ρ t f r) (he : Refines d e) (he' : Refines d e')
    (hq : Q = Q') : ∃ t' : GK K →* Point e' ω, InfiniteModel p L ρ t' f r := by
  subst Q'
  obtain rfl := agree_shape he he'
  exact ⟨t,by convert h using 1⟩
end Marking
end BUFM.Primes

end
end
