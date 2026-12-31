import Positive.IntegralLog
import Positive.ChangeVariation
import CoreBatch00114
import BUFM.LocalCharts
import BUFM.WordFormal
import Positive.FixedConjugate
import CoreBatch00115
import CoreBatch00120
import BUFM.SiteRealization
import Positive.DescentMark
import Positive.MatrixDescent
import BUFM.JetStable


-- Positive.GenericLog
section



/-! # Logarithmic support for every direction over the fraction field -/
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

open SubDual
variable [IsNoetherianRing S]  {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S}
  {rel : Finset (RingHom.ker π)} (C : Chart π rel)
  (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))
local notation "π₀" => RingHom.comp π (MvPowerSeries.C σ Λ)
local notation "j₀" => algebraMap R F
local notation "t₀" => RingHom.comp (algebraMap R F) s

structure Control (r : G →* Point d ν) (q : G →* Δ) (l : Λ →+* S) (c t : G)
    (e : G →* ℤ_[p]) (δ : G →* ℤ) where
  base : ∀ z, ∃ y, l y = (ν z).val
  adic : AdicPoints r
  joint : Joint e δ q
  gen : CyclicLevels (signedChar e δ).ker t p
  complex : e c = -1
  sign : δ c = -1

theorem generic_log (W : Control r q π₀ c t e δ) (hn : j₀ (s I.a) ≠ 0)
    {x : σ → F} (hx : Chart.admissible t₀ rel x)
    (hz : ∀ i, C.variation t₀ (r (I.marks i).val).mat.val x = 0)
    (hc : C.variation t₀ (r c).mat.val x = 0)
    (ht : C.variation t₀ (r t).mat.val x = 0) (g : G) :
    C.logarithm t₀ (r g).mat x ∈ (curveHull F s q tag).toSubmodule := by
  obtain ⟨a,ha,y,hy⟩ := clear (D := R) (tangent (RingHom.comp t₀ π) rel) hx
  have h : Chart.admissible s rel y.val :=
    Chart.of_map (IsFractionRing.injective R F) y.property
  let D := C.differential s y.val h
  have hv (z) : D.d (ν z).val = 0 := by
    obtain ⟨u,hu⟩ := W.base z
    rw [← hu,D.base]
  have hs (X : Mat ι S) (hX : C.variation t₀ X x = 0) : X.map D.d = 0 := by
    apply C.zero_map h (IsFractionRing.injective R F)
    rw [hy,map_smul,hX,smul_zero]
  apply Lattice.remove_scalar ha
  rw [← map_smul,← hy,← C.log_map h]
  exact on_all I D hv W.adic W.joint W.gen W.complex W.sign
    (fun i ↦ hs _ (hz i)) hn (hs _ hc) (hs _ ht) g

end BUFM.SectionNine

end
end


-- Positive.LocalFlags
section



/-! # Fixed local flags and group elements used in the dimension bound -/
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

open SubDual
variable [IsNoetherianRing S]  {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S}
  {rel : Finset (RingHom.ker π)} (C : Chart π rel)
  (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))

variable {J τ : Type u} [Fintype J] [Fintype τ] {m : J → ℕ}

structure Flags (r : G →* Point d ν) (m : J → ℕ) where
  Q : J → ι → ι → Prop
  tr : ∀ i, Transitive (Q i)
  U : J → (Mat ι S)ˣ
  x : ∀ i, Fin (m i) → G
  pos : ∀ i a, Pattern.On (Q i) ((U i).inv * (r (x i a)).mat.val * (U i).val)
  neg : ∀ i a, Pattern.On (Q i) ((U i).inv * (r (x i a)).mat.inv * (U i).val)

namespace Flags
variable (L : Flags r m)
def allowed (t : S →+* F) (A : Subalgebra F (Mat ι F)) (i : J) :=
  A.toSubmodule ⊓ flag t (L.U i) (L.Q i)

def count (t : S →+* F) (A : Subalgebra F (Mat ι F)) (i : J) :=
  finrank F (L.allowed t A i)

omit [Fintype J] [IsLocalRing S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
omit [Finite (ResidueField R)] [IsHausdorff (maximalIdeal R) R] in
theorem count_bound (s : S →+* R) (A : Subalgebra F (Mat ι F)) (i : J) :
    L.count ((algebraMap R F).comp s) A i ≤ L.count ((residue R).comp s)
      (Lattice.quotientAlgebra A residue_surjective) i := by
  have h := Lattice.framed (K := F) (f := residue R) residue_surjective
    (s.mapMatrix (L.U i).val) (s.mapMatrix (L.U i).inv) (L.Q i)
  exact (Lattice.bound_inf (residue R) A.toSubmodule (flag ((algebraMap R F).comp s) (L.U i) (L.Q i))).trans
    (Submodule.finrank_mono (inf_le_inf le_rfl h))

omit [Fintype J] [IsLocalRing S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem count_le (t : S →+* F) (A : Subalgebra F (Mat ι F)) (i : J) :
    L.count t A i ≤ Fintype.card ι ^ 2 := by
  have h := Submodule.finrank_le (L.allowed t A i)
  simpa only [finrank_matrix,finrank_self,mul_one,sq] using h

end Flags
end BUFM.SectionNine

end
end


-- Positive.TransportedFlag
section




/-! # Using the local charts in the global basis -/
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

open Polynomial
variable [IsNoetherianRing S] [IsLocalRing S] [TopologicalSpace G]
    {r : G →* Point d ν} {T J : Type u} {L : T → Type u} {m : Words G L J}
    {X : LocalValues L d ν} {Y : T → Point d ν} {g : J → S[X]}
    {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)} {n : T → ℕ}
    (E : AdicEquations m r X Y g) (A : LocalCharts X F₀ n)

def frame (Y : T → Point d ν) (A : LocalCharts X F₀ n) (i : T) : GL ι S :=
  (Y i).mat * A.flag i

include E A
theorem local_value (i : T) (x : L i) :
    (r (m.localWord i x)).mat.val = (Y i).mat.val * (X i x).mat.val * (Y i).mat.inv := by
  rw [E.at_old,pos_conj _ _ (A.tags i x) (by rw [E.tag,map_one])]

theorem read_flag (i : T) (x : L i) :
    (frame Y A i).inv * (r (m.localWord i x)).mat.val * (frame Y A i).val =
    (A.flag i).inv * (X i x).mat.val * (A.flag i).val := by
  rw [local_value E A]
  change ((A.flag i).inv * (Y i).mat.inv) * _ * ((Y i).mat.val * (A.flag i).val) = _
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (Y i).mat.inv (Y i).mat.val,
    (Y i).mat.inv_val,one_mul]

omit E A [IsLocalRing S] in
theorem inverse_flag {U Z : GL ι S} {Q : ι → ι → Prop} (hq : Pattern.Order Q)
    (h : Pattern.On Q (U.inv * Z.val * U.val)) :
    Pattern.On Q (U.inv * Z.inv * U.val) := by
  apply Pattern.inverse hq h
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc U.val U.inv,U.val_inv,one_mul,
    ← Matrix.mul_assoc Z.val Z.inv,Z.val_inv,U.inv_val]

def use_flags : Flags r n where
  Q i j k := (F₀ i).idx j ≤ (F₀ i).idx k
  tr _ := fun _ _ _ ↦ le_trans
  U := frame Y A
  x i j := m.localWord i (A.test i j)
  pos i a := by
    rw [read_flag E A]
    exact A.stable i a
  neg i a := by
    apply inverse_flag (Q := fun j k ↦ (F₀ i).idx j ≤ (F₀ i).idx k) ⟨fun _ ↦ le_rfl, fun x y ↦ le_trans x y⟩
    rw [read_flag E A]
    exact A.stable i a

end BUFM.SectionNine

end
end


-- Positive.RemainingSpace
section


/-! # The two stages of linear constraints on a prime tangent space -/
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

open SubDual
variable [IsNoetherianRing S]  {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S}
  {rel : Finset (RingHom.ker π)} (C : Chart π rel)
  (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))

variable {J τ : Type u} [Fintype J] [Fintype τ] {m : J → ℕ}

variable (L : Flags r m) (Y : τ → Mat ι S)

def Fixed (c t : G) (x : σ → F) (s : S →+* R) : Prop :=
  Chart.admissible ((algebraMap R F).comp s) rel x ∧
  (∀ i, C.variation ((algebraMap R F).comp s) (r (I.marks i).val).mat.val x = 0) ∧
  C.variation ((algebraMap R F).comp s) (r c).mat.val x = 0 ∧ C.variation ((algebraMap R F).comp s) (r t).mat.val x = 0 ∧
  (∀ i, C.variation ((algebraMap R F).comp s) (L.U i).val x = 0) ∧ (∀ i, C.variation ((algebraMap R F).comp s) (Y i) x = 0)

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem first_cut (c t : G) :
    ∃ V : Submodule F (σ → F), (∀ x ∈ V, Fixed C I L Y c t x s) ∧
      finrank F (tangent (RingHom.comp ((algebraMap R F).comp s) π) rel) ≤
        (Lattice.rank (imageAlgebra q tag K) + 2 + (Fintype.card J + Fintype.card τ)) *
          Fintype.card ι ^ 2 + finrank F V := by
  let Z : (Fin (Lattice.rank (imageAlgebra q tag K)) ⊕ Bool) ⊕ (J ⊕ τ) → Mat ι S :=
    Sum.elim (Sum.elim (fun i ↦ (r (I.marks i).val).mat.val)
      (fun b ↦ if b then (r c).mat.val else (r t).mat.val))
      (Sum.elim (fun i ↦ (L.U i).val) Y)
  obtain ⟨V,hv,hz,hd⟩ := C.freeze ((algebraMap R F).comp s) Z
  refine ⟨V,fun x hx ↦ ⟨hv _ hx,fun i ↦ hz x hx (.inl (.inl i)),
    hz x hx (.inl (.inr true)),hz x hx (.inl (.inr false)),
    fun i ↦ hz x hx (.inr (.inl i)),fun i ↦ hz x hx (.inr (.inr i))⟩,?_⟩
  simpa only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using hd

end BUFM.SectionNine

end
end


-- Positive.FixedLocalWords
section




/-! # Freezing four extra matrices per place suffices for actual local charts -/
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

open Polynomial
variable [IsNoetherianRing S] [IsLocalRing S] [TopologicalSpace G]
    {r : G →* Point d ν} {T J : Type u} {L : T → Type u} {m : Words G L J}
    {X : LocalValues L d ν} {Y : T → Point d ν} {g : J → S[X]}
    {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)} {n : T → ℕ}
    (E : AdicEquations m r X Y g) (A : LocalCharts X F₀ n)

abbrev Slot (T : Type u) := T × (Bool ⊕ Fin 2)

def extras (Y : T → Point d ν) (A : LocalCharts X F₀ n) : Slot T → Mat ι S
  | (i, .inl true) => (Y i).mat.val
  | (i, .inl false) => (A.flag i).val
  | (i, .inr j) => A.extra i j

theorem slots [Fintype T] : Fintype.card T + Fintype.card (Slot T) = 5 * Fintype.card T := by
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  omega

variable [IsLocalRing R] [IsNoetherianRing R] [IsHausdorff (maximalIdeal R) R]
    [Finite (ResidueField R)]
include E A in
theorem local_words (D : Differential l s)
    (he : ∀ a, (extras Y A a).map D.d = 0)
    (hx : ∀ i j, (r ((use_flags E A).x i j)).mat.val.map D.d = 0)
    (i : T) (x : L i) : (r (m.localWord i x)).mat.val.map D.d = 0 := by
  have hy : (Y i).mat.val.map D.d = 0 := he (i,.inl true)
  have h (u : L i) :
      (r (m.localWord i u)).mat.val.map D.d = 0 ↔ (X i u).mat.val.map D.d = 0 := by
    rw [local_value E A]
    exact fixed_conjugate D _ hy _
  apply (h x).mpr
  rcases A.enough i with hp|⟨w,hw,hg⟩
  · have ht (j : Fin (n i)) : (X i (A.test i j)).mat.val.map D.d = 0 :=
      (h (A.test i j)).mp (hx i j)
    exact generated_zero (X := fun z ↦ (X i z).mat) (a := A.test i) hp D ht x
  · have ht (j : Fin 2) : (X i (w j)).mat.val.map D.d = 0 := by
      rw [hg]
      exact he (i,.inr j)
    exact generated_zero (X := fun z ↦ (X i z).mat) (a := w) hw D ht x

end BUFM.SectionNine

end
end


-- Positive.LocalCut
section


/-! # The exact loss of tangent dimension from local generators -/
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

open SubDual
variable [IsNoetherianRing S]  {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S}
  {rel : Finset (RingHom.ker π)} (C : Chart π rel)
  (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))

variable {J τ : Type u} [Fintype J] [Fintype τ] {m : J → ℕ}

variable (L : Flags r m) (Y : τ → Mat ι S)

variable (W : Control r q (π.comp (MvPowerSeries.C σ Λ)) c t e δ) (hn : (algebraMap R F) (s I.a) ≠ 0)

def Constrained (c t : G) (s : S →+* R) (x : σ → F) : Prop :=
  Fixed C I L Y c t x s ∧
  ∀ i a, C.variation ((algebraMap R F).comp s) (r (L.x i a)).mat.val x = 0

include W hn in
theorem second_cut :
    ∃ V : Submodule F (σ → F), (∀ x ∈ V, Constrained C I L Y c t s x) ∧
    finrank F (tangent (RingHom.comp ((algebraMap R F).comp s) π) rel) ≤
      (Lattice.rank (imageAlgebra q tag K) + 2 + (Fintype.card J + Fintype.card τ)) *
        Fintype.card ι ^ 2 +
      ((∑ i, m i * L.count ((residue R).comp s)
        (Lattice.quotientAlgebra (curveHull F s q tag) residue_surjective) i) + finrank F V) := by
  obtain ⟨V,hv,hc⟩ := first_cut (s := s) (F := F) C I L Y c t
  let A := curveHull F s q tag
  let h := fun i a ↦ C.logarithm ((algebraMap R F).comp s) (r (L.x i a)).mat
  have hall (i a x) (hx : x ∈ V) : h i a x ∈ L.allowed ((algebraMap R F).comp s) A i := by
    obtain ⟨ha,hz,h₁,h₂,h₃,_⟩ := hv x hx
    exact ⟨generic_log C I W hn ha hz h₁ h₂ _,
      in_flag (L.tr i) (rule (C.differential _ _ ha)) (U := L.U i) (h₃ i)
        _ (L.pos i a) (L.neg i a)⟩
  obtain ⟨V',hle,hd,hzero⟩ := cut_family V m (L.allowed ((algebraMap R F).comp s) A) h hall
  refine ⟨V',?_,hc.trans (Nat.add_le_add_left (hd.trans (Nat.add_le_add_right ?_ _)) _)⟩
  · intro x hx
    have ht := hv x (hle hx)
    exact ⟨ht,fun i a ↦ C.log_zero ht.1 _ (hzero x hx i a)⟩
  exact Finset.sum_le_sum (fun i _ ↦ Nat.mul_le_mul_left _ (L.count_bound s A i))

end BUFM.SectionNine

end
end


-- Positive.DirectionsExist
section




/-! # Integral tangent directions give actual supported word lifts -/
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

open SubDual
variable [IsNoetherianRing S]  {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S}
  {rel : Finset (RingHom.ker π)} (C : Chart π rel)
  (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))

open Polynomial
variable {T J : Type u} {L : T → Type u} {m : Words G L J} {g : J → S[X]}
    {X : LocalValues L d ν} {Y : T → Point d ν}
    {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)} {n : T → ℕ}
    (E : AdicEquations m r X Y g) (A : LocalCharts X F₀ n)
    (W : Control r q (π.comp (MvPowerSeries.C σ Λ)) c t e δ) (hn : (algebraMap R F) (s I.a) ≠ 0)

include W hn in
theorem directions_exist (hf : Function.Surjective f)
    {x : σ → R} (h : Constrained C I (use_flags E A) (extras Y A) c t s ((algebraMap R F) ∘ x)) :
    ∃ v : Direction (π.comp (MvPowerSeries.C σ Λ)) s f r m (Lattice.quotientAlgebra (curveHull F s q tag) hf) (extras Y A),
      ∀ i, v.diff.d (π (MvPowerSeries.X i)) = x i := by
  obtain ⟨⟨hx,hz,hc,ht,_,he⟩,ha⟩ := h
  have inj := IsFractionRing.injective R F
  have hv := Chart.of_map (s := s) (v := x) inj hx
  let D := C.differential s x hv
  have hm (z) : D.d (ν z).val = 0 := by
    obtain ⟨a,hu⟩ := W.base z
    rw [← hu,D.base]
  have hfz : ∀ a, (extras Y A a).map D.d = 0 := fun a ↦ C.zero_map hv inj (he a)
  have hlo := local_words E A D hfz (fun i j ↦ C.zero_map hv inj (ha i j))
  refine ⟨⟨D,hm,hfz,hlo,?_⟩,fun i ↦ C.coord hv i⟩
  intro k
  apply Lattice.reduce_mem
  exact on_all I D hm W.adic W.joint W.gen W.complex W.sign
    (fun i ↦ C.zero_map hv inj (hz i)) hn (C.zero_map hv inj hc) (C.zero_map hv inj ht) k

end BUFM.SectionNine

end
end


-- Positive.TangentEstimate
section



/-! # Upper bound on the full Jacobian kernel at a curve point -/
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

open SubDual
variable [IsNoetherianRing S]  {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S}
  {rel : Finset (RingHom.ker π)} (C : Chart π rel)
  (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))

open Polynomial
variable {T J : Type u} {L : T → Type u} {m : Words G L J} {g : J → S[X]}
    {X : LocalValues L d ν} {Y : T → Point d ν}
    {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)} {n : T → ℕ}
    (E : AdicEquations m r X Y g) (A : LocalCharts X F₀ n)
    (W : Control r q (π.comp (MvPowerSeries.C σ Λ)) c t e δ) (hn : (algebraMap R F) (s I.a) ≠ 0)

variable [Fintype T] {H : Subgroup G}
    (hk : H ≤ r.ker) (hd : Detects (π.comp (MvPowerSeries.C σ Λ)) r g (extras Y A))
    {err u v : ℕ}

include C W hn hk hd in
theorem tangent_estimate [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    (hf : Function.Surjective f)
    (h : Count s f r H m g (Lattice.quotientAlgebra (curveHull F s q tag) hf) u v err)
    (he : err < Nat.card B) :
    finrank F (tangent (RingHom.comp ((algebraMap R F).comp s) π) rel) + u ≤
      (Lattice.rank (imageAlgebra q tag K) + 2 + 5 * Fintype.card T) * Fintype.card ι ^ 2 +
      (∑ i, n i * (use_flags E A).count ((residue R).comp s)
        (Lattice.quotientAlgebra (curveHull F s q tag) residue_surjective) i) + v := by
  obtain ⟨V,hv,hh⟩ := second_cut C I (use_flags E A) (extras Y A) W hn
  have hM : WordModel r H m g := ⟨E.cont,hk,E.at_aux⟩
  have hl := compare_count (z := fun i ↦ π (MvPowerSeries.X i)) hM V hf hd
    (fun x ↦ directions_exist C I E A W hn hf (hv _ x.property)) h he
  rw [slots] at hh
  omega

end BUFM.SectionNine

end
end


-- Positive.DimensionError
section


/-! # The error in the tangent count is independent of the number of auxiliary places -/
noncomputable section
namespace BUFM.SectionNine
open Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

theorem cost_bound {a b N s : ℕ} (ha : a ≤ N^2) (hb : b ≤ N^2) :
    (a + 2 + 5*s) * N^2 + 2*s*N^2 + b * (b+2) ≤ 10*(s+1)*N^4 := by
  have h := Nat.le_mul_self (N^2)
  have h' := Nat.mul_le_mul_left s h
  calc
    _ ≤ (N^2 + 2 + 5*s) * N^2 + 2*s*N^2 + N^2 * (N^2+2) := by gcongr
    _ ≤ _ := by nlinarith

theorem local_sum {T : Type*} [Fintype T] {n d L : T → ℕ} {N : ℕ}
    (hn : ∀ i, n i ≤ d i + 2) (hl : ∀ i, L i ≤ N^2) :
    ∑ i, n i * L i ≤ (∑ i, d i * L i) + 2 * Fintype.card T * N^2 := by
  calc
    _ ≤ ∑ i, (d i * L i + 2 * N^2) := by
      apply Finset.sum_le_sum
      intro i _
      exact (Nat.mul_le_mul_right (L i) (hn i)).trans (by rw [add_mul]; gcongr; exact hl i)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul]; ring

theorem estimate {T : Type*} [Fintype T] {n d L : T → ℕ} {N a b δ u t D z : ℕ}
    (hn : ∀ i, n i ≤ d i + 2) (hl : ∀ i, L i ≤ N^2)
    (ha : a ≤ N^2) (hb : b ≤ N^2) (hd : D ≤ δ + z)
    (hz : z + u ≤ (a+2+5*Fintype.card T)*N^2 + (∑ i, n i * L i) + (N*t + b*(b+2))) :
    D + u ≤ δ + N*t + (∑ i, d i * L i) + 10*(Fintype.card T+1)*N^4 := by
  have h := local_sum hn hl
  have hh := cost_bound (s := Fintype.card T) ha hb
  omega

end BUFM.SectionNine

end
end


-- Positive.CurveDimension
section


/-! # The dimension inequality on a prime quotient from one finite comparison -/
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

open SubDual
variable [IsNoetherianRing S]  {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsFractionRing R F] [IsHausdorff (maximalIdeal R) R] [IsLocalRing S]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}

variable {σ : Type u} [Fintype σ] {π : MvPowerSeries σ Λ →+* S}
  {rel : Finset (RingHom.ker π)} (C : Chart π rel)
  (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))

open Polynomial
variable {T J : Type u} {L : T → Type u} {m : Words G L J} {g : J → S[X]}
    {X : LocalValues L d ν} {Y : T → Point d ν}
    {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)} {n : T → ℕ}
    (E : AdicEquations m r X Y g) (A : LocalCharts X F₀ n)
    (W : Control r q (π.comp (MvPowerSeries.C σ Λ)) c t e δ) (hn : (algebraMap R F) (s I.a) ≠ 0)

variable [Fintype T] {H : Subgroup G}
    (hk : H ≤ r.ker) (hd : Detects (π.comp (MvPowerSeries.C σ Λ)) r g (extras Y A))
    {err u v : ℕ}

variable [Fintype J] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [IsDomain S] {deg : T → ℕ} {δ₀ D : ℕ}

theorem rank_le {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Subalgebra K (Matrix ι ι K)) : Lattice.rank A ≤ Fintype.card ι ^ 2 := by
  simpa only [finrank_matrix,finrank_self,mul_one,sq] using Submodule.finrank_le A.toSubmodule

def expense (A : Subalgebra F (Mat ι F)) (J : Type u) [Fintype J] :=
  Fintype.card ι * Fintype.card J + Lattice.rank A * (Lattice.rank A + 2)

include C W hn hk hd in
theorem curve_dimension [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    (CA : Series.CommutativeAlgebra.{u})
    (hb : ringKrullDim Λ = δ₀) (hs : ringKrullDim S = D) (hm : ∀ i, n i ≤ deg i + 2)
    (hf : Function.Surjective f)
    (h : Count s f r H m g (Lattice.quotientAlgebra (curveHull F s q tag) hf)
      u (expense (curveHull F s q tag) J) err) (he : err < Nat.card B) :
    D + u ≤ δ₀ + Fintype.card ι * Fintype.card J +
      (∑ i, deg i * (use_flags E A).count ((residue R).comp s)
        (Lattice.quotientAlgebra (curveHull F s q tag) residue_surjective) i) +
          10 * (Fintype.card T + 1) * Fintype.card ι ^ 4 := by
  have hp : Function.Surjective π := fun x ↦ ⟨C.rep x,C.section_eq x⟩
  have hk' : RingHom.ker π ≤ RingHom.ker (RingHom.comp ((algebraMap R F).comp s) π) := by
    intro x hx
    exact (congrArg ((algebraMap R F).comp s) (RingHom.mem_ker.mp hx)).trans (map_zero _)
  haveI := RingHom.ker_isPrime π
  have hD := dimension CA hk' hb
    ((ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hp)).trans hs) rel
  exact estimate hm ((use_flags E A).count_le _ _) (rank_le _) (rank_le _) hD
    (tangent_estimate C I E A W hn hk hd hf h he)

end BUFM.SectionNine

end
end


-- Positive.ReadArch
section




/-! # Reading the real loss on the fixed word for complex conjugation -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}
    (V : Site A (K (σ n)) m X b C p k h c loss)
    {R B F : Type u} [CommRing R] [CommRing B] [Field F] [Algebra R F]
    [IsNoetherianRing B] [IsLocalRing B] [Finite B]
    {s : S →+* R} {f : R →+* B}
    {r : V.G →* Point d (induced (f.comp s) ν)}
    (hm : Match V.p₀ V.q₁ ((specialize d (f.comp s) ν).comp A.t) r)

def archRank {k : Type u} [Field k] (ρ : S →+* k)
    (x : (Mat ι S)ˣ) (M : Subalgebra k (Mat ι k)) :=
  finrank k (M.toSubmodule.map (Lattice.realNorm (ρ.mapMatrix x.val) (ρ.mapMatrix x.inv)))

variable [IsLocalRing R] (l : B →+* ResidueField R)
    (M : Subalgebra (ResidueField R) (Mat ι (ResidueField R)))
    (H : AtPoint V.s r (A.marks (f.comp s)) V.ε V.tr)

omit [Finite B] in
include hm in
theorem read_arch (hl : l.comp f = residue R) {e : U} (hw : V.p₀ e = V.q₁ (SubDual.cx H V.arch)) :
    SubDual.skewRank H l M V.arch = archRank ((residue R).comp s) (A.t e).mat M := by
  unfold SubDual.skewRank SubDual.px
  rw [← hm _ _ hw,← hl]
  rfl

end BUFM.SectionNine

end
end


-- Positive.ArithmeticStability
section



/-! # Stability on the arithmetic representative and equality of kernel images -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}
    (V : Site A (K (σ n)) m X b C p k h c loss)
    {R B F : Type u} [CommRing R] [CommRing B] [Field F] [Algebra R F]
    [IsNoetherianRing B] [IsLocalRing B] [Finite B]
    {s : S →+* R} {f : R →+* B}
    {r : V.G →* Point d (induced (f.comp s) ν)}
    (hm : Match V.p₀ V.q₁ ((specialize d (f.comp s) ν).comp A.t) r)

variable {Δ : Type u} [Group Δ] {q : U →* Δ} {tag : ∀ i : q.ker, (A.t i.val).tag = 1}
  [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [IsFractionRing R F]
  (hf : Function.Surjective f)
  (I : Lattice.Tests (curveHull F s q tag) (Lattice.change (representation A.t q tag) s))


include hm in
omit [Finite B] [IsLocalRing B] [Finite (ResidueField R)] [IsFractionRing R F] in
theorem stable_at : SubDual.Stable r (Lattice.quotientAlgebra (curveHull F s q tag) hf) := by
  have hw : SubDual.Stable ((specialize d (f.comp s) ν).comp A.t) (Lattice.quotientAlgebra (curveHull F s q tag) hf) :=
    SubDual.stable_fibre (K := F) (r := (specialize d s ν).comp A.t)
      (μ := (induced (f.comp s) ν)) q (fun i ↦ tag i) hf (fun _ ↦ rfl)
  apply hw.of_range
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := V.links.words.surjective (V.q₁ x)
  exact ⟨y,hm y x hy⟩

omit [Finite B] [IsLocalRing B] [Finite (ResidueField R)] [IsDomain R] [IsDiscreteValuationRing R] in
theorem same_at {t : ∀ x : V.q.ker, (r x.val).tag = 1}
    (he : q.ker.map ((specialize d (f.comp s) ν).comp A.t) = V.q.ker.map r) :
    Set.range (f.mapMatrix ∘ Lattice.change (representation A.t q tag) s) =
      Set.range (representation r V.q t) :=
  Lattice.image_transfer he (fun x ↦ x.mat.val)

end BUFM.SectionNine

end
end


-- Positive.DescentRaw
section




/-! # Raw representations over the closed ring of coordinates -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Series Marked Polynomial
open BUFM.Dual (Mat)
open BUFM.Flags (Over)
universe u v w
set_option maxHeartbeats 1200000

variable {ι U Z ξ R S : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U] [TopologicalSpace U]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {μ : Z →* Sˣ}
    {f : S →+* R} [IsLocalHom f] (hf : Function.Injective f)
    (hm : ∀ z, f (μ z).val = (ν z).val)
    [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]
    {t : U →* Point d ν} {w : ξ → U}

variable {T J : Type u} {L : T → Type u} {X : LocalValues L d ν} {X' : LocalValues L d μ}
    {Y : T → Point d ν} {g : J → R[X]} {m : Words U L J}
    {G : T → BUFM.Flags.Chart ι (ResidueField R)} {n : T → ℕ}
    (A : LocalCharts X G n)
    [IsHausdorff (maximalIdeal R) R]

variable {z : Position ξ ι T J → R} {A₀ : Raw w d ν z}
    {z' : Position ξ ι T J → S} {B₀ : Raw w d μ z'}

structure Descends (hm : ∀ z, f (μ z).val = (ν z).val) (A₀ : Raw w d ν z)
    (B₀ : Raw w d μ z') : Prop where
  rep : ∀ x, Point.map d f hm (B₀.t x) = A₀.t x
  frame : ∀ i, Point.map d f hm (B₀.Y i) = A₀.Y i
  aux : ∀ j, (B₀.f j).map f = A₀.f j

include hf hm in
theorem descend_raw (hw : Generates w) (hx : ∀ k, Over f (A₀.t (w k)).mat.val)
    (hy : ∀ i, Over f (A₀.Y i).mat.val)
    (hg : ∀ j (i : Fin (Fintype.card ι)), (A₀.f j).coeff i ∈ Set.range f) :
    ∃ (z' : Position ξ ι T J → S) (B₀ : Raw w d μ z'), Descends hm A₀ B₀ := by
  obtain ⟨t',ht',ht⟩ := AdicPoints.descend_over hm hf A₀.adic
    (generated_entries hf hm A₀.adic hw hx)
  choose Y' hY using fun i ↦ Point.from_entries hm hf (A₀.Y i) (hy i)
  choose g' hG using fun j ↦ lift_coeff (A₀.degree j) (hg j)
  refine ⟨record w t' Y' g',{
    t := t'
    adic := ht'
    Y := Y'
    f := g'
    tag := fun i ↦ (congrArg Point.tag (hY i)).trans (A₀.tag i)
    gen := fun _ _ _ _ ↦ rfl
    frame := fun _ _ _ _ ↦ rfl
    mark := fun _ _ ↦ rfl
    degree := fun j ↦ reflect_degree hf (by rw [hG]; exact A₀.degree j)
    small := ?_ },⟨fun x ↦ DFunLike.congr_fun ht x,hY,hG⟩⟩
  intro j i h
  apply A₀.small j i
  rw [← hG,coeff_map]
  exact h.map f

end BUFM.SectionNine

end
end


-- Positive.SiteEstimate
section



/-! # The one-precision comparison for the given marked site -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}
    (V : Site A (K (σ n)) m X b C p k h c loss)
    {R B F : Type u} [CommRing R] [CommRing B] [Field F] [Algebra R F]
    [IsNoetherianRing B] [IsLocalRing B] [Finite B]
    {s : S →+* R} {f : R →+* B}
    {r : V.G →* Point d (induced (f.comp s) ν)}
    (hm : Match V.p₀ V.q₁ ((specialize d (f.comp s) ν).comp A.t) r)

variable {Δ : Type u} [Group Δ] {q : U →* Δ} {tag : ∀ i : q.ker, (A.t i.val).tag = 1}
  [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [IsFractionRing R F]
  (hf : Function.Surjective f)
  (I : Lattice.Tests (curveHull F s q tag) (Lattice.change (representation A.t q tag) s))


variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Fintype (Cells P)]
    [IsAlgClosed C] [CharZero C] [CharP (ResidueField B) p]
    (hw : Generates w) (hd : Diagonal K σ) (hl : Nat.card (Point d (up (induced (f.comp s) ν))) ≤ n)
    (hc : c = Nat.card (Point d (induced (f.comp s) ν)))
    (hh : h = correction (Space P B →+ Tors p k (Additive Cˣ)) (Point d (induced (f.comp s) ν)))
    (he : q.ker.map ((specialize d (f.comp s) ν).comp A.t) = V.q.ker.map r)
    (eqs : WordEquations m ((specialize d (f.comp s) ν).comp A.t) (changeValues (ν' := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl) X) (A.frames (μ := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl)) (A.marks (f.comp s))) (ha : (A.frames (μ := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl)) a = 1)

include hm hw hd hl hc hh he eqs ha in
theorem site_estimate (H : AtPoint V.s r (A.marks (f.comp s)) V.ε V.tr) {e : U}
    (hre : V.p₀ e = V.q₁ (SubDual.cx H V.arch)) :
    Count s f A.t (limit K) m A.f (Lattice.quotientAlgebra (curveHull F s q tag) hf)
      (Fintype.card V.W * archRank ((residue R).comp s) (A.t e).mat
        (Lattice.quotientAlgebra (curveHull F s q tag) residue_surjective))
      (expense (curveHull F s q tag) J) (KernelSize.index I.a ^ (Lattice.rank (curveHull F s q tag) * Nat.card ξ)) := by
  let j := f.comp s
  have hj (i) : j (ν i).val = ((induced (f.comp s) ν) i).val := rfl
  let E := V.tests j hj hm hc hh
  have w' := stable_at (F := F) (q := q) (tag := tag) V hm hf
  have st := stabilized hd H.precision V.links hl V.kernel V.killed
    (V.residual_tag j hj hm) (V.residual_matrix j hj hm) V.residualCyclo (V.at_old j hj) hm
  obtain ⟨l,hi,hf',hr⟩ := Lattice.through_residue hf
  have hsame : Set.range (f.mapMatrix ∘ Lattice.change (representation A.t q tag) s) =
      Set.range (representation r E.q E.tags) := same_at (tag := tag) (t := E.tags) V he
  let y := (specialize d s ν).comp A.t
  have htag (i : q.ker) : (y i.val).tag = 1 := tag i
  obtain ⟨hfi,hb⟩ := SubDual.dvr_upper H E V.links.words V.links.actual hw V.killed hf I w'
    (SubDual.inside_fibre (K := F) (r := y) q htag hf)
    (Lattice.hull_mem (Lattice.change (representation A.t q tag) s) (algebraMap R F))
    hsame V.duality hf' hr a V.arch
  rw [read_arch V hm l _ H hr hre] at hb
  obtain ⟨hN,hn⟩ := narrow_upper H w' st (st.equations eqs) ha
  exact ⟨(changeValues (ν' := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl) X),(A.frames (μ := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl)),a,ha,eqs,hN,(Nat.mul_le_mul_right _ hn).trans hb⟩

end BUFM.SectionNine

end
end
