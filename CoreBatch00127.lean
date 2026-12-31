import CoreBatch00102
import BUFM.TowerOpen
import Positive.SlopesOverFields
import BUFM.TowerRegular
import CoreBatch00106
import BUFM.ResidualLimit
import BUFM.PullBasis
import BUFM.LiftConfiguration
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Matrix.Notation
import BUFM.CyclicDescent
import BUFM.CosetRegular
import BUFM.FiniteSeparation
import BUFM.SpectralPowers
import BUFM.SignedAbsolute
import BUFM.ViewCyclotomy
import BUFM.EtaleConstants
import BUFM.RankOneLocal
import BUFM.RankTwists


-- Positive.CofinalSlope
section



/-! # Frobenius gradients from cofinal tests on a second set -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsCfs" => Position ξ ι T J
local notation "SeriesRingCfs" => MvPowerSeries VarsCfs Λ
local notation "baseMapCfs" => MvPowerSeries.C VarsCfs Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open CompactSupport Characters
variable {B : Type u} [CommRing B] [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    {t : MvPowerSeries (Position ξ ι T J) Λ →+* B} {μ : Z →* Bˣ}
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {π : B} {k h c n : ℕ}

    {F : FixedBase d p} {H₀ : Subgroup F.Γ} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {e : U} {root : ∀ i, ℕ → L i}
    (D₀ : Tower F K m A.old e H₀ v u root C loss) (Y : Origin A.raw F v H₀)
    (hd : Diagonal K σ) [Finite (ResidueField Λ)]
    {I : Type u} (u₀ : I → J) (j₀ : J) (hu : ∀ i, u₀ i ≠ j₀)
    (hp₀ : ∀ i j, P i j)
open Filter

def TestBeyond {I : Type u} (u₀ : I → J) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop,
    let M := D₀.levels n
    Nonempty (Additional p (2*Nat.card ι^2) h M.q M.H (M.s.frob ∘ u₀) (M.s.inertia ∘ u₀))

variable (hs : TestBeyond D₀ u₀)
include D₀ Y hd hu hp₀ hs


set_option maxHeartbeats 1400000 in
theorem finite_slope [CharP (ResidueField B) p] (hy : ∀ i, F.q (v (ys i)) = 1)
    (hp : Precision p k π) (hi : A.ideal ≤ RingHom.ker t) :
    FullSlope A.ideal t (A.raw.t (m.frob j₀)).mat.val (t (A.raw.basisElement ys)^4) := by
  haveI := residue_series (τ := VarsCfs) (Λ := Λ)
  let μ := induced t (induced baseMapCfs ν)
  have hh := dual_order_positive (C := C) (Q := Point d μ) d μ hp
  have hc : 0 < Nat.card (Point d μ) := Nat.card_pos
  have he := hd.growing.tendsto_atTop.eventually
    ((D₀.move.ready Y A.dense hy k hh hc).and (hs _ hh))
  obtain ⟨i,hn,h₁,h₂⟩ := ((eventually_ge_atTop
    (max (Nat.card (Point d μ)) (Nat.card (Point d (up μ))))).and he).exists
  obtain ⟨tr,td,_⟩ := D₀.duality (σ i) k (precision_pos hp)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hn
  exact slope_site (μ := μ) hd hi (fun _ ↦ rfl) ((D₀.levels (σ i)).site h₁ td)
    rfl rfl h₃ h₄ hp hp₀ u₀ j₀ hu h₂.some

end Presentation
end BUFM.Polar

end
end


-- Positive.SlopeBranch
section




/-! # Relative Frobenius submersion at the generic point -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsSbr" => Position ξ ι T J
local notation "SeriesRingSbr" => MvPowerSeries VarsSbr Λ
local notation "baseMapSbr" => MvPowerSeries.C VarsSbr Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open CompactSupport Characters
variable {B : Type u} [CommRing B] [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    {t : MvPowerSeries (Position ξ ι T J) Λ →+* B} {μ : Z →* Bˣ}
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {π : B} {k h c n : ℕ}

    {F : FixedBase d p} {H₀ : Subgroup F.Γ} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {e : U} {root : ∀ i, ℕ → L i}
    (D₀ : Tower F K m A.old e H₀ v u root C loss) (Y : Origin A.raw F v H₀)
    (hd : Diagonal K σ) [Finite (ResidueField Λ)]
    {I : Type u} (u₀ : I → J) (j₀ : J) (hu : ∀ i, u₀ i ≠ j₀)
    (hp₀ : ∀ i j, P i j)
open Filter

variable (hs : TestBeyond D₀ u₀)
include D₀ Y hd hu hp₀ hs


open Geometry
variable {r : ℕ} [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [CharP (ResidueField Λ) p] [Q.IsPrime]

set_option maxHeartbeats 1700000 in
theorem slope_branch (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (hn : NormalLocal Λ) (hr : ringKrullDim Λ = r) (cfg : Configuration F A.raw A.old root e)
    (hQ : Q ∈ A.ideal.minimalPrimes) (hU : A.SpansAt (F.q.comp v) Q)
    {E : Type u} [Field E] (l : FractionRing (SeriesRingSbr ⧸ Q) →+* E) :
    FullSlope Q (l.comp (genericMap Q)) (A.raw.t (m.frob j₀)).mat.val 1 := by
  obtain ⟨_,_,_,reg⟩ := regular D₀ Y hd (sharp := true) (fun _ ↦ ⟨cfg⟩) CA norm hr hQ.1.2 hU
  haveI := ((reg rfl).2.2.1 hn).2.1
  haveI := (CA.complete Λ VarsSbr).2
  haveI := residue_series (τ := VarsSbr) (Λ := Λ)
  haveI : IsLocalHom baseMapSbr := ⟨fun x h ↦ by
    simpa using MvPowerSeries.isUnit_iff_constantCoeff.mp h⟩
  haveI : CharP (ResidueField SeriesRingSbr) p :=
    ((ResidueField.map baseMapSbr).charP_iff_charP p).mp inferInstance
  obtain ⟨ys,hy,hb⟩ := hU
  refine slopes_over_fields (b := A.raw.basisElement ys ^ 4)
    (fun h ↦ hb (‹Q.IsPrime›.mem_of_pow_mem _ h)) hQ (CA.pit _) norm ?_ l
  intro V s hi n
  letI := local_cut V.D n
  letI := finite_cut_ring V.D n
  letI := cut_char (D := V.D) (p := p) n
  obtain ⟨π,hp⟩ := precision_cut (D := V.D) (p := p) n
  dsimp only
  rw [map_pow]
  refine finite_slope D₀ Y hd u₀ j₀ hu hp₀ hs hy hp ?_
  intro y hy
  rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp (hi (hQ.1.2 hy)),map_zero]

end Presentation
end BUFM.Polar

end
end


-- Positive.DiscBranch
section



/-! # First-list discriminants from the independent second-list test -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsDbr" => Position ξ ι T J
local notation "SeriesRingDbr" => MvPowerSeries VarsDbr Λ
local notation "baseMapDbr" => MvPowerSeries.C VarsDbr Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open CompactSupport Characters
variable {B : Type u} [CommRing B] [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    {t : MvPowerSeries (Position ξ ι T J) Λ →+* B} {μ : Z →* Bˣ}
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {π : B} {k h c n : ℕ}

    {F : FixedBase d p} {H₀ : Subgroup F.Γ} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {e : U} {root : ∀ i, ℕ → L i}
    (D₀ : Tower F K m A.old e H₀ v u root C loss) (Y : Origin A.raw F v H₀)
    (hd : Diagonal K σ) [Finite (ResidueField Λ)]
    {I : Type u} (u₀ : I → J) (j₀ : J) (hu : ∀ i, u₀ i ≠ j₀)
    (hp₀ : ∀ i j, P i j)
open Filter

variable (hs : TestBeyond D₀ u₀)
include D₀ Y hd hu hp₀ hs


open Geometry
variable {r : ℕ} [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [CharP (ResidueField Λ) p] [Q.IsPrime]
set_option maxHeartbeats 1700000 in
theorem disc_branch (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (hn : NormalLocal Λ) (hr : ringKrullDim Λ = r) (cfg : Configuration F A.raw A.old root e)
    (hQ : Q ∈ A.ideal.minimalPrimes) (hU : A.SpansAt (F.q.comp v) Q)
    : Discriminant.value (A.raw.t (m.frob j₀)).mat.val ∉ Q := by
  apply FormalCoordinates.discriminant_of_slopes
  exact slope_branch D₀ Y hd u₀ j₀ hu hp₀ hs CA norm hn hr cfg hQ hU _

end Presentation
end BUFM.Polar

end
end


-- Positive.TowerSlot
section




/-! # The second test is unchanged by extension to the universal base -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsTss" => Position ξ ι T J
local notation "SeriesRingTss" => MvPowerSeries VarsTss Λ
local notation "baseMapTss" => MvPowerSeries.C VarsTss Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

variable {p : ℕ} [Fact p.Prime] [IsNoetherianRing Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] {e : U} {loss deg : ℕ} {z : Z} {A : Presentation w d ν K m a}
    {ρ : F.Γ →* Point d (induced (residue Λ) ν)} {X₀ : LocalValues L d ν}
    [Fintype T] [Fintype J] [Fintype ξ] [CompactSpace U] [Finite Z]
    (M : Tower F K m X₀ e H₀ v u root E loss)


namespace Tower
open Filter Series Curves Geometry
variable {I : Type u} (r : I → J)

def AdditionalTest (M : Tower F K m X₀ e H₀ v u root E loss) (r : I → J) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, let V := M.levels n
    Nonempty (Additional p (2 * Nat.card ι^2) h V.q V.H (V.s.frob ∘ r) (V.s.inertia ∘ r))

include M in
omit [Finite (ResidueField Λ)] [Fintype ξ] [CompactSpace U] [Finite Z] in
theorem tested (h : A.AtResidual X₀ (ρ.comp v)) (ht : M.AdditionalTest r) :
    ∃ M' : Tower F K m A.old e H₀ v u root E loss, M'.AdditionalTest r := by
  haveI := Presentation.base_local (σ := VarsTss) (R := Λ)
  rw [h.1]
  exact ⟨M.push (f := baseMapTss) (μ := induced baseMapTss ν) (fun _ ↦ rfl),ht⟩

end Tower
end BUFM.Polar

end
end


-- Positive.TowerDisc
section



/-! # A nonzero discriminant on a prescribed component -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsTdi" => Position ξ ι T J
local notation "SeriesRingTdi" => MvPowerSeries VarsTdi Λ
local notation "baseMapTdi" => MvPowerSeries.C VarsTdi Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

variable {p : ℕ} [Fact p.Prime] [IsNoetherianRing Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] {e : U} {loss deg : ℕ} {z : Z} {A : Presentation w d ν K m a}
    {ρ : F.Γ →* Point d (induced (residue Λ) ν)} {X₀ : LocalValues L d ν}
    [Fintype T] [Fintype J] [Fintype ξ] [CompactSpace U] [Finite Z]
    (M : Tower F K m X₀ e H₀ v u root E loss)


namespace Tower
open Filter Series Curves Geometry
variable {I : Type u} (r : I → J)

variable [Fintype (Cells P)] [IsAlgClosed E] [CharZero E]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP (ResidueField Λ) p]
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {b : ℕ}

include M in
set_option maxHeartbeats 1100000 in
theorem disc_at (hw : FreeOn w) (hu : M.UniformReal z deg)
    (D : ResidualData F v H₀ m X₀ ρ)
    (hp : (ρ (v e)).mat.val = perm (d.π (ρ (v e)).tag))
    (B : BlockPlan F X₀ root z) (hc : ∀ i j, P i j)
    (ht : M.AdditionalTest r) (j : J) (hj : ∀ i, r i ≠ j)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p) (hn : NormalLocal Λ)
    (hr : ringKrullDim Λ = b) (hA : A.AtResidual X₀ (ρ.comp v))
    (hQ : Q ∈ A.ideal.minimalPrimes) (hU : A.SpansAt (F.q.comp v) Q) :
    Discriminant.value (A.raw.t (m.frob j)).mat.val ∉ Q := by
  haveI := hQ.1.1
  obtain ⟨Y⟩ := hA.origin D.lc D.tags D.kernel D.cyclo
  obtain ⟨M',hM⟩ := M.tested r hA ht
  obtain ⟨σ,hd⟩ := Marked.select K hw.dense
  have he : (ρ.comp v e).tag = z := (D.tags _).trans (M.arch_tag hu)
  have hb' : BlockPlan F X₀ root (ρ.comp v e).tag := he.symm ▸ B
  exact Presentation.disc_branch M' Y hd r j hj hc hM CA norm hn hr
    (hA.configuration hp hb') hQ hU

end Tower
end BUFM.Polar

end
end


-- Positive.SimpleBlock
section




/-! # Rank-one matrices in a pair of adjacent coordinates -/
noncomputable section
namespace BUFM.Control.RootBlock
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R]
abbrev Block (R : Type u) [CommRing R] := GL (Fin 2) R

def n (x : R) : Block R where
  val := !![1,x;0,1]
  inv := !![1,-x;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def swap (R : Type u) [CommRing R] : Block R where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def d (a b : Rˣ) : Block R where
  val := !![a.val,0;0,b.val]
  inv := !![a.inv,0;0,b.inv]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem square : swap R * swap R = 1 := Units.ext (swap R).val_inv

theorem commute (x y : R) : Commute (n x) (n y) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem flipped (a b : Rˣ) : d a b * swap R = swap R * d b a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap,d,Matrix.mul_apply,Fin.sum_univ_two]

theorem reflection (y : Rˣ) : swap R * n y.val * swap R =
    n y.inv * d (-y⁻¹) y * swap R * n y.inv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n,d,swap,Matrix.mul_apply,Fin.sum_univ_two]

end BUFM.Control.RootBlock

end
end


-- Positive.TameMinus
section


/-! # The image of minus one in the retained tame quotient, including at two -/
noncomputable section
namespace BUFM.Control

universe u v w
set_option maxHeartbeats 1200000

variable {p j : ℕ} [hp : Fact p.Prime] {k D : Type u} [Field k] [Finite k] [Group D]

theorem tame_minus (δ : kˣ →* D) (hj : 0 < j)
    (hd : Nat.card D = p^(2*j)) (hq : p^(3*j) ∣ Nat.card k - 1) : δ (-1) = 1 := by
  have he (x : kˣ) : δ x ^ (p^(2*j)) = 1 := by rw [← hd,pow_card_eq_one']
  have hm : (-1 : kˣ)^2 = 1 := by simp
  by_cases h : p = 2
  · apply away_kill (p := p) (b := 1) δ he
    · exact (pow_dvd_pow p (by omega : 2*j+1 ≤ 3*j)).trans hq
    · rwa [pow_one,h]
  apply orderOf_eq_one_iff.mp
  have hf : ¬p ∣ 2 := fun h' ↦ h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
  exact Nat.eq_one_of_dvd_coprimes (hp.out.coprime_pow_of_not_dvd hf)
    (orderOf_dvd_of_pow_eq_one (show δ (-1) ^ 2 = 1 by rw [← map_pow,hm,map_one]))
    (orderOf_dvd_of_pow_eq_one (he _))

theorem tame_pair (δ : kˣ →* D) (hj : 0 < j)
    (hd : Nat.card D = p^(2*j)) (hq : p^(3*j) ∣ Nat.card k - 1) (y : kˣ) :
    δ (-y⁻¹) = (δ y)⁻¹ := by
  rw [← neg_one_mul,map_mul,tame_minus δ hj hd hq,one_mul,map_inv]

end BUFM.Control

end
end


-- BUFM.SteinbergPair
section


set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 600000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

variable {G : Type w} [Group G] {r : G →* GL ι k} {D N : Subgroup G} {g x y : G}

/-- Linear data supplied by a single Steinberg parameter: a deep inertia
element, a geometric Frobenius and its non-periodic eigenvalue ratios. -/
structure Pair (r : G →* GL ι k) (D : Subgroup G) where
  inertia : G
  frobenius : G
  q : ℕ
  inside : inertia ∈ D
  block : Block (r inertia)
  rule : (r frobenius)⁻¹ * r inertia * r frobenius = (r inertia)^q
  distinct : AllPowers (r frobenius)

variable {Q : Type*} [CommGroup Q] {χ : G →* Q}
    (L : LinearGroups.{u}) (E : Reduction.EndDensity.{u,u,u})
    (hr : Simple r.range) (B₀ : Pair r χ.ker)
include hr B₀

omit [IsAlgClosed k] [Nonempty ι] in
theorem Pair.restrict (V : Subgroup G) [V.FiniteIndex] :
    Simple ((χ.ker ⊓ V).map r) :=
  simple_on hr B₀.inside B₀.block V

include L E in
theorem Pair.open_hit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {V : Set G} (ho : IsOpen V) (hx : x ∈ V) :
    ∃ t ∈ V, χ t = χ x ∧ Discriminant.value (r t).val ≠ 0 := by
  obtain ⟨U,hU⟩ := Marked.separates ho hx
  haveI := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen'
  haveI : U.toSubgroup.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  obtain ⟨t,ht,he⟩ := regular_coset L E hr B₀.block B₀.rule B₀.distinct χ U.toSubgroup x
  have hq : QuotientGroup.mk' U.toSubgroup t = 1 :=
    QuotientGroup.eq_one_iff _ |>.mpr ht.1
  exact ⟨_,hU _ (by rw [map_mul,hq,one_mul]),by rw [map_mul,
    show χ t = 1 from ht.2,one_mul],he⟩

end BUFM.SingleBlock

end
end


-- BUFM.SteinbergRoots
section


set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 600000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

omit [Nonempty ι] [IsAlgClosed k] [LinearOrder ι] [Fintype ι] in
theorem distinct_ratios {a : k} {q m : ℕ} (ha : a ≠ 0) (hq : 1 < q) (hm : 0 < m)
    {b : ι → ℕ} (hb : Function.Injective b) :
    Function.Injective (fun i ↦ (a * (q : k) ^ b i)^m) := by
  intro i j he
  change (a * (q : k) ^ b i)^m = (a * (q : k) ^ b j)^m at he
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at he
  have hz := mul_left_cancel₀ (pow_ne_zero m ha) he
  have heq : q^(b i * m) = q^(b j * m) := by exact_mod_cast hz
  exact hb (Nat.eq_of_mul_eq_mul_right hm (Nat.pow_right_injective hq heq))

omit [Nonempty ι] in
theorem geometric_powers {a : k} {q : ℕ} (ha : a ≠ 0) (hq : 1 < q)
    {b : ι → ℕ} (hb : Function.Injective b)
    (he : M.val.charpoly = (diagonal fun i ↦ a * (q : k) ^ b i).charpoly) :
    AllPowers M := by
  intro m hm
  rw [Units.val_pow_eq_pow_val,Patch.spectral_powers he,diagonal_pow,LocalBasis.diagonal_poly,
    Polynomial.separable_prod_X_sub_C_iff]
  exact distinct_ratios ha hq hm hb

end BUFM.SingleBlock

end
end


-- BUFM.AbsoluteRegular
section



set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 600000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

open Primes Reduction
variable {F K T : Type u} [Field F] [Field K] [Field T]
    [NumberField F] [NumberField K] [NumberField T] [Algebra F K] [Algebra T K]
    {V : FieldView F K} {Y : FieldView T K} {p : ℕ} [Fact p.Prime]
    {r : GK T →* GL ι k} {Z : Type u} [Group Z] {t : GK F →* Z}

variable (L : LinearGroups.{u}) (E : EndDensity.{u,u,u})
    (hr : Simple r.range) (W₀ : Pair r (epsilon T p).ker)

include L E hr W₀ in
theorem Pair.hit (Y : FieldView T K) {O : Set (GK K)} (ho : IsOpen O)
    {x : GK K} (hx : x ∈ O) (hk : epsilon K p x = 1) :
    ∃ y ∈ O, epsilon K p y = 1 ∧ Discriminant.value (r (Y.emb y)).val ≠ 0 := by
  haveI := top_group (K := T)
  haveI := compact_galois (K := T)
  haveI : TotallyDisconnectedSpace (GK T) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure T ≃ₐ[T] AlgebraicClosure T))
  obtain ⟨_,⟨y,hy,rfl⟩,hε,h⟩ := W₀.open_hit L E hr (Y.open_embedding.isOpenMap _ ho)
    (show Y.emb x ∈ Y.emb '' O from ⟨x,hx,rfl⟩)
  rw [Y.cyclotomic,Y.cyclotomic,hk] at hε
  exact ⟨y,hy,hε,h⟩

include L E hr W₀ in
theorem Pair.dense (V : FieldView F K) (Y : FieldView T K)
    (ht : IsLocallyConstant t) (hv : (paired p t).ker ≤ V.emb.range)
    {R : Type u} [CommRing R] {f : R →+* k} {ρ : GK F → Matrix ι ι R}
    (he : ∀ y, f.mapMatrix (ρ (V.emb y)) = (r (Y.emb y)).val) :
    Dense {x : (paired p t).ker | Discriminant.value (ρ x.val) ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨x,hx⟩
  obtain ⟨O,ho,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨y,hy⟩ := hv x.property
  have hk : (epsilon F p x.val,t x.val) = (1,1) := x.property
  have hc : epsilon K p y = 1 := (V.cyclotomic p y).symm.trans
    (by rw [hy];exact congrArg Prod.fst hk)
  have hm : y ∈ V.emb ⁻¹' (O ∩ t ⁻¹' {1}) := by
    rw [Set.mem_preimage,hy]
    exact ⟨hx,congrArg Prod.snd hk⟩
  obtain ⟨z,⟨hz,h₁⟩,h₂,h₃⟩ := W₀.hit L E hr Y
    ((ho.inter (ht.isOpen_fiber 1)).preimage V.continuous) hm hc
  have ha : V.emb z ∈ (paired p t).ker :=
    Prod.ext ((V.cyclotomic p z).trans h₂) h₁
  refine ⟨⟨V.emb z,ha⟩,hz,fun h ↦ h₃ ?_⟩
  rw [← he,← Discriminant.base_change]
  exact (congrArg f h).trans (map_zero _)

end BUFM.SingleBlock

end
end


-- Positive.FiniteScalars
section



/-! # Finite scalars over a complete equal-characteristic base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry 
variable {p : ℕ} [Fact p.Prime] {A D O : Type u} [CommRing A] [CommRing D] [CommRing O]
    [IsLocalRing A] [CharP A p] [IsLocalRing O] [IsDomain D] [IsDiscreteValuationRing D]
    [CharP D p] [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal D) D]
    {F : Type u} [Field F] [Finite F] [CharP F p]


include p in
theorem lift_finite [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] (T : EtaleConstants.{u}) (q : F →+* ResidueField A) :
    ∃ a : F →+* A, (residue A).comp a = q := by
  let c := ZMod.castHom (dvd_refl p) F
  let c' := c.codRestrict c.fieldRange (fun x ↦ ⟨x,rfl⟩)
  have h : Function.Surjective c' := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := (RingEquiv.ofBijective c' ⟨c'.injective,h⟩).symm
  let a := (ZMod.castHom (dvd_refl p) A).comp e.toRingHom
  let f := (ZMod.castHom (dvd_refl p) F).comp e.toRingHom
  have hh : q.comp f = (residue A).comp a :=
    congrArg (fun g : ZMod p →+* ResidueField A ↦ g.comp e.toRingHom) (RingHom.ext_zmod
      (q.comp (ZMod.castHom (dvd_refl p) F)) ((residue A).comp (ZMod.castHom (dvd_refl p) A)))
  obtain ⟨s,_,hs⟩ := T.finite (G := c.fieldRange) (H := F) f (T := A) a q hh
  exact ⟨s,hs⟩

include p in
theorem same_scalars [IsDomain A] {Z : Type u} [Group Z] [Finite Z]
    (a b : Z →* Aˣ) (h : ∀ z, residue A (a z).val = residue A (b z).val) :
    ∀ z, (a z).val = (b z).val := by
  intro z
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ ↦ z^(p^i))
  have hz : ((a z).val - (b z).val)^(p^i) = ((a z).val - (b z).val)^(p^j) := by
    rw [sub_pow_char_pow,sub_pow_char_pow,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,← map_pow,← map_pow,← map_pow,← map_pow]
    rw [show z^(p^i) = z^(p^j) from he]
  have hm : (a z).val - (b z).val ∈ maximalIdeal A :=
    (residue_eq_zero_iff _).mp (by rw [map_sub,h,sub_self])
  apply sub_eq_zero.mp
  rcases lt_or_gt_of_ne hij with ht|ht
  · exact nil_or_constant ht hm hz
  exact nil_or_constant ht hm hz.symm

end BUFM.PositiveBG

end
end


-- Positive.EqualExtension
section


/-! # Lifting the prescribed embedding of the residue field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry 
variable {p : ℕ} [Fact p.Prime] {A D O : Type u} [CommRing A] [CommRing D] [CommRing O]
    [IsLocalRing A] [CharP A p] [IsLocalRing O] [IsDomain D] [IsDiscreteValuationRing D]
    [CharP D p] [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal D) D]
    {F : Type u} [Field F] [Finite F] [CharP F p]


/-- Finite unramified extensions of a complete discrete valuation ring
with finite residue field, in equal characteristic. -/
def EqualEtale.{t} (p : ℕ) : Prop := ∀ {D F : Type t} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [CharP D p] [IsAdicComplete (maximalIdeal D) D]
    [Finite (ResidueField D)] [Field F] [Finite F] (b : ResidueField D →+* F),
    Nonempty (UnramifiedConstants D F b)

variable {b : ResidueField D →+* F}

omit [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal D) D] in
include p in
theorem lift_residue (T : EtaleConstants.{u}) (U : UnramifiedConstants D F b) :
    ∃ a : F →+* U.A, ∀ x, residue U.A (a (b x)) = ResidueField.map (algebraMap D U.A) x := by
  haveI := charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective D U.A) p
  haveI := IsLocalHom.of_surjective U.q U.onto
  let r := ResidueField.lift U.q
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨x,rfl⟩ := U.onto y
    exact ⟨residue _ x,ResidueField.lift_residue_apply _ x⟩
  let e := RingEquiv.ofBijective r ⟨r.injective,hr⟩
  obtain ⟨a,ha⟩ := lift_finite (p := p) T e.symm.toRingHom
  refine ⟨a,fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := residue_surjective x
  rw [← RingHom.comp_apply,ha,ResidueField.map_residue]
  apply e.injective
  rw [RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,e.apply_symm_apply]
  exact (DFunLike.congr_fun U.comm y).symm.trans
    (ResidueField.lift_residue_apply U.q _).symm

end BUFM.PositiveBG

end
end


-- Positive.StringReversal
section


/-! # Reversing the blocks of a discrete string -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

def reversal (ι : Type w) (b : ℕ) : Equiv.Perm (ι × Fin b) :=
  Equiv.prodCongr (Equiv.refl ι) Fin.revPerm

def repeated (b : ℕ) (B : Matrix ι ι F) : Matrix (ι × Fin b) (ι × Fin b) F :=
  blockDiagonal fun _ ↦ B

omit [DecidableEq ι] in
theorem repeated_mul (B C : Matrix ι ι F) :
    repeated b B * repeated b C = repeated b (B*C) :=
  (blockDiagonal_mul (fun _ ↦ B) (fun _ ↦ C)).symm

omit [Fintype ι] in
theorem repeated_one : repeated b (1 : Matrix ι ι F) = 1 := blockDiagonal_one

def anti (b : ℕ) (P : GL ι F) : GL (ι × Fin b) F where
  val := (repeated b P.val).submatrix (reversal ι b) (Equiv.refl _)
  inv := (repeated b P.inv).submatrix (Equiv.refl _) (reversal ι b)
  val_inv := by rw [submatrix_mul_equiv,repeated_mul,P.val_inv,repeated_one,submatrix_one_equiv]
  inv_val := by rw [submatrix_mul_equiv,repeated_mul,P.inv_val,repeated_one,submatrix_one_equiv]

theorem anti_symmetric (P : GL ι F) (hp : P.valᵀ = P.val) :
    (anti b P).valᵀ = (anti b P).val := by
  ext ⟨i,j⟩ ⟨t,k⟩
  have he : P.val t i = P.val i t := congrFun (congrFun hp i) t
  have hv : k.rev = j ↔ j.rev = k := Fin.rev_eq_iff.trans eq_comm
  simp only [anti,repeated,submatrix_apply,transpose_apply,reversal,Equiv.prodCongr_apply,Prod.map,
    Equiv.refl_apply,Fin.revPerm_apply,blockDiagonal_apply,he,hv]

omit [Fintype ι] [DecidableEq ι] in
theorem reverse_blocks (M : Fin b → Matrix ι ι F) :
    (blockDiagonal M).submatrix (reversal ι b) (reversal ι b) =
      blockDiagonal (fun j ↦ M j.rev) := by
  ext ⟨i,j⟩ ⟨t,k⟩
  simp [reversal,blockDiagonal_apply]

end BUFM.Isobaric

end
end


-- Positive.StringDual
section


/-! # Conjugate duality across a discrete string -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

theorem anti_product (P : GL ι F) (M : Matrix (ι × Fin b) (ι × Fin b) F) :
    (anti b P).val * M * (anti b P).inv =
    (repeated b P.val * M * repeated b P.inv).submatrix (reversal ι b) (reversal ι b) := by
  change (repeated b P.val).submatrix (reversal ι b) (Equiv.refl _) *
    M.submatrix (Equiv.refl _) (Equiv.refl _) *
    (repeated b P.inv).submatrix (Equiv.refl _) (reversal ι b) = _
  rw [submatrix_mul_equiv,submatrix_mul_equiv]

theorem anti_diagonal (P : GL ι F) (M : Fin b → Matrix ι ι F) (c : F) :
    (anti b P).val * (c • (blockDiagonal M)ᵀ) * (anti b P).inv =
    blockDiagonal (fun j ↦ P.val * (c • (M j.rev)ᵀ) * P.inv) := by
  rw [anti_product,blockDiagonal_transpose,← blockDiagonal_smul]
  unfold repeated
  rw [← blockDiagonal_mul,← blockDiagonal_mul,reverse_blocks]
  rfl

def string (s : Fin b → G →* Matrix ι ι F) : G →* Matrix (ι × Fin b) (ι × Fin b) F where
  toFun g := blockDiagonal (fun i ↦ s i g)
  map_one' := by simp only [map_one]; exact blockDiagonal_one
  map_mul' x y := by simp only [map_mul]; exact blockDiagonal_mul _ _

theorem Form.string {s : Fin b → G →* Matrix ι ι F} (P : GL ι F) (hp : P.valᵀ = P.val)
    (he : ∀ j g, s j (σ g) = P.val * (ν g • (s j.rev g⁻¹)ᵀ) * P.inv) :
    Form σ ν (Isobaric.string s) := by
  refine ⟨anti b P,anti_symmetric P hp,fun g ↦ ?_⟩
  change blockDiagonal (fun i ↦ s i (σ g)) =
    (anti b P).val * (ν g • (blockDiagonal (fun i ↦ s i g⁻¹))ᵀ) * (anti b P).inv
  rw [anti_diagonal]
  exact congrArg blockDiagonal (funext fun j ↦ he j g)

end BUFM.Isobaric

end
end


-- Positive.SpehDual
section


/-! # All lengths in the discrete spectrum, with the Galois normalization -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

def speh (b : ℕ) (ε : G →* Fˣ) (r : G →* Matrix ι ι F) :=
  string (fun i : Fin b ↦ tensor (values (ε ^ i.val)) r)

theorem Form.adjust (h : Form σ (power ε (1-a)) r)
    (he : ∀ g, χ (σ g)*χ g = ε g ^ ((a : ℤ)-N-b+1)) :
    Form σ (power ε ((1 : ℤ)-N-(b-1))) (tensor (values χ) r) := by
  apply h.twist
  intro g
  change (ε g ^ ((1 : ℤ)-N-(b-1))).val =
    (χ (σ g)*χ g*ε g ^ ((1 : ℤ)-a)).val
  rw [he,← zpow_add,show (a : ℤ)-N-b+1+(1-a) = 1-N-(b-1) by ring]

theorem string_shift (x : Fˣ) (j : Fin b) :
    (x ^ j.val : Fˣ) * x ^ ((1 : ℤ)-N-(b-1)) =
      x ^ ((1 : ℤ)-N) * (x⁻¹ ^ j.rev.val) := by
  rw [← zpow_natCast,← zpow_natCast (x⁻¹),inv_zpow,← zpow_neg,← zpow_add,← zpow_add]
  congr 1
  have hv := Fin.val_rev j
  omega

theorem Form.speh (h : Form σ (power ε ((1 : ℤ)-N-(b-1))) r)
    (hc : ∀ g, ε (σ g) = ε g) :
    Form σ (power ε (1-N)) (Isobaric.speh b ε r) := by
  obtain ⟨P,hp,hr⟩ := h
  refine Form.string (s := fun j : Fin b ↦ tensor (values (ε ^ j.val)) r) P hp ?_
  intro j g
  change ((ε ^ j.val) (σ g)).val • r (σ g) =
    P.val * (power ε (1-N) g • (((ε ^ j.rev.val) g⁻¹).val • r g⁻¹)ᵀ) * P.inv
  rw [hr,MonoidHom.pow_apply,MonoidHom.pow_apply,hc,map_inv ε g]
  simp only [power,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [← Units.val_mul,← Units.val_mul,string_shift]

end BUFM.Isobaric

end
end


-- Positive.DiscreteSum
section


/-! # Polarization of the full isobaric sum with arbitrary Speh lengths -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

variable {J : Type*} [Fintype J] [DecidableEq J]

def reorder (e : ι ≃ J) (r : G →* Matrix ι ι F) : G →* Matrix J J F :=
  (reindexAlgEquiv F F e).toMonoidHom.comp r

theorem Form.reorder (h : Form σ μ r) (e : ι ≃ J) :
    Form σ μ (Isobaric.reorder e r) := by
  obtain ⟨P,hp,he⟩ := h
  let f := reindexAlgEquiv F F e
  refine ⟨Units.map f.toMonoidHom P,?_,fun g ↦ ?_⟩
  · exact congrArg f hp
  change f (r (σ g)) = f P.val * (μ g • (f (r g⁻¹))ᵀ) * f P.inv
  rw [he,map_mul,map_mul,map_smul]
  rfl

variable {A : Type*} [Fintype A] [DecidableEq A] {d l : A → ℕ}
    {s : ∀ a, G →* Matrix (Fin (d a)) (Fin (d a)) F} {ψ : A → G →* Fˣ}

def discrete (ε : G →* Fˣ) (s : ∀ a, G →* Matrix (Fin (d a)) (Fin (d a)) F)
    (ψ : A → G →* Fˣ) (l : A → ℕ) (e : ι ≃ Index (fun a ↦ d a * l a)) :=
  orthogonal e (fun i ↦ reorder finProdFinEquiv (speh (l i) ε (tensor (values (ψ i)) (s i))))

theorem Form.discrete (hc : ∀ g, ε (σ g) = ε g)
    (hs : ∀ i, Form σ (power ε (1-d i)) (s i))
    (he : ∀ i g, ψ i (σ g)*ψ i g = ε g ^ ((d i : ℤ)-Fintype.card ι-l i+1))
    (e : ι ≃ Index (fun i ↦ d i * l i)) (U : GL ι F)
    (hx : ∀ g, ν g = (ξ (σ g)*ξ g*ε g ^ ((1 : ℤ)-Fintype.card ι)).val) :
    Form σ ν (tensor (values ξ) (basis U (Isobaric.discrete ε s ψ l e))) := by
  have hm := Form.orthogonal
    (fun i ↦ (((hs i).adjust (he i)).speh hc).reorder finProdFinEquiv) e
  exact (hm.change U).twist _ hx

end BUFM.Isobaric

end
end
