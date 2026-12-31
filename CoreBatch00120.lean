import CoreBatch00114
import BUFM.NullityGrowth
import BUFM.WordSubstitution
import BUFM.WordPositions
import BUFM.Subbase


-- Positive.FiniteComparison
section




/-! # Removing the bounded dual error at one sufficiently deep precision -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν}


open Polynomial
variable [IsLocalRing S] [IsLocalRing B] [TopologicalSpace G]
  {T J : Type u} {a : T} {L : T → Type u} {m : Words G L J} {H : Subgroup G}
  {X : LocalValues L d (induced (f.comp s) ν)} {Y : T → Point d (induced (f.comp s) ν)}
  {g : J → S[X]} {V : Subalgebra B (Mat ι B)}

variable {τ : Type u} {Z₀ : τ → Mat ι S}

variable (M : WordModel r H m g) (ha : Y a = 1)
    (O : WordEquations m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)))

variable {σ F : Type u} [Field F] [Fintype σ] [IsDomain R] [IsPrincipalIdealRing R]
    [Algebra R F] [IsFractionRing R F]
    (W : Submodule F (σ → F)) {z : σ → S}

def Count (s : S →+* R) (f : R →+* B) (r : G →* Point d ν) (H : Subgroup G) (m : Words G L J)
    (g : J → S[X]) (V : Subalgebra B (Mat ι B)) (u v e : ℕ) : Prop :=
  ∃ (X : LocalValues L d (induced (f.comp s) ν)) (Y : T → Point d (induced (f.comp s) ν))
    (a : T), Y a = 1 ∧
    WordEquations m ((specialize d (f.comp s) ν).comp r) X Y (fun j ↦ (g j).map (f.comp s)) ∧
    let N := Narrow V H m ((specialize d (f.comp s) ν).comp r) X Y (fun j ↦ (g j).map (f.comp s)) a
    Finite N ∧ Nat.card N * Nat.card B ^ u ≤ Nat.card B ^ v * e

include M in
theorem compare_count (hf : Function.Surjective f) (hd : Detects l r g Z₀)
    (hw : ∀ x : vectors R W, ∃ v : Direction l s f r m V Z₀, ∀ i, v.diff.d (z i) = x.val i)
    {u v e : ℕ} (h : Count s f r H m g V u v e) (he : e < Nat.card B) :
    finrank F W + u ≤ v := by
  obtain ⟨X,Y,a,ha,ho,hf',hb⟩ := h
  have hl := narrow_lower M ha ho W hf hd hw
  apply KernelSize.power_compare he
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ hl).trans hb

end BUFM.SectionNine

end
end


-- Positive.RecordedCoordinates
section



/-! # Generation before normalization using translated formal coordinates -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν}


open Polynomial
variable [IsLocalRing Λ]
  {T J : Type u} {a : T} {L : T → Type u} {m : Words G L J} {H : Subgroup G}
  {X : LocalValues L d (induced (f.comp s) ν)} {Y : T → Point d (induced (f.comp s) ν)}
  {g : J → S[X]} {V : Subalgebra B (Mat ι B)}

variable {τ : Type u} {Z₀ : τ → Mat ι S}

variable {σ : Type u} [Fintype σ] (π : MvPowerSeries σ Λ →+* S) (c : σ → Λ)

def Recorded (π : MvPowerSeries σ Λ →+* S) (c : σ → Λ)
    (r : G →* Point d ν) (g : J → S[X]) (Z₀ : τ → Mat ι S) : Prop :=
  ∀ D : Subring S, (∀ a, π (MvPowerSeries.C σ Λ a) ∈ D) →
    (∀ x i j, (r x).mat.val i j ∈ D) → (∀ j n, (g j).coeff n ∈ D) →
    (∀ a i j, Z₀ a i j ∈ D) → ∀ i, π (translated c i) ∈ D

theorem detect_of_recorded (hp : Function.Surjective π) (h : Recorded π c r g Z₀) :
    Detects (π.comp (MvPowerSeries.C σ Λ)) r g Z₀ := by
  intro B _ _ _ u v hl hr hg hy
  have hcoeff (j n) : u ((g j).coeff n) = v ((g j).coeff n) := by
    rw [← coeff_map,hg,coeff_map]
  have he : u.comp π = v.comp π :=
    translated_unique (c := c) hl (h (u.eqLocus v) hl hr hcoeff hy)
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := hp x
  exact DFunLike.congr_fun he y

end BUFM.SectionNine

end
end


-- Positive.PositionTable
section



/-! # A presentation by matrices, flag data and separate polynomial coefficients -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν}


open Polynomial
variable [IsLocalRing Λ]
  {T J : Type u} {a : T} {L : T → Type u} {m : Words G L J} {H : Subgroup G}
  {X : LocalValues L d (induced (f.comp s) ν)} {Y : T → Point d (induced (f.comp s) ν)}
  {g : J → S[X]} {V : Subalgebra B (Mat ι B)}

variable {τ : Type u} {Z₀ : τ → Mat ι S}

variable {ξ : Type u} 
def table (w : ξ → G) (r : G →* Point d ν) (g : J → S[X]) (Z₀ : τ → Mat ι S) :
    Position ξ ι τ J → S
  | .inl (a,i,j) => (r (w a)).mat.val i j
  | .inr (.inl (a,i,j)) => Z₀ a i j
  | .inr (.inr (a,i)) => (g a).coeff i

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S} {c : σ → Λ}

theorem from_table (hp : Function.Surjective π) (w : ξ → G)
    (σ₀ : σ → Position ξ ι τ J) (h : ∀ i, π (translated c i) = table w r g Z₀ (σ₀ i)) :
    Detects (π.comp (MvPowerSeries.C σ Λ)) r g Z₀ := by
  apply detect_of_recorded π c hp
  intro D _ hr hg hy i
  rw [h]
  rcases σ₀ i with ⟨a,j,k⟩ | (⟨a,j,k⟩ | ⟨a,j⟩)
  · exact hr _ _ _
  · exact hy _ _ _
  · exact hg _ _

end BUFM.SectionNine

end
end


-- Positive.CoefficientSubring
section



/-! # The complete domain generated by a list of matrix coordinates -/
noncomputable section
namespace BUFM.SectionNine
open IsLocalRing MvPowerSeries Polar Patch Series
universe u v w
set_option maxHeartbeats 1200000

variable {R O σ : Type u} [CommRing R] [CommRing O] [Fintype σ] [IsLocalRing R] [IsLocalRing O]
    [IsDomain R] [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

theorem generated_ring (H : CommutativeAlgebra.{u}) {b : O →+* R}
    (hb : Function.Surjective ((residue R).comp b)) (x : σ → R) :
    ∃ (U : Inside O R b) (π : MvPowerSeries σ O →+* U.A), U.c = π.comp (C σ O) ∧
      ∃ c : σ → O, Function.Surjective π ∧ ∀ i, U.f (π (translated c i)) = x i := by
  choose c hc using fun i ↦ hb (residue R (x i))
  have hz (i : σ) : x i - b (c i) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_sub]
    exact sub_eq_zero.mpr (hc i).symm
  obtain ⟨q,hq,hx⟩ := at_complete (maximalIdeal R) b _ hz
  let Q := RingHom.ker q
  haveI : Q.IsPrime := RingHom.ker_isPrime _
  let π := Ideal.Quotient.mk Q
  obtain ⟨hno,hco⟩ := H.complete O σ
  haveI := residue_series (τ := σ) (Λ := O)
  haveI : IsDomain (MvPowerSeries σ O ⧸ Q) := Ideal.Quotient.isDomain _
  haveI : IsLocalRing (MvPowerSeries σ O ⧸ Q) := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  haveI := Curves.quot_complete π Ideal.Quotient.mk_surjective
  haveI := toward_finite q.kerLift
  haveI := Finite.of_injective (ResidueField.map q.kerLift) (ResidueField.map q.kerLift).injective
  obtain ⟨_,d,_,he,_⟩ := H.heights.chain Q
  refine ⟨{ A := MvPowerSeries σ O ⧸ Q
            dim := d
            hd := he
            f := q.kerLift
            inj := q.kerLift_injective
            c := π.comp (C σ O)
            base := fun x ↦ (q.kerLift_mk _).trans (hq x) },π,rfl,c,?_,?_⟩
  · exact Ideal.Quotient.mk_surjective
  · intro i
    rw [q.kerLift_mk,translated,map_add,hq,hx,add_sub_cancel]

end BUFM.SectionNine

end
end
