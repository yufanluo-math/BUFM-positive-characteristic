import Positive.ReflectGeneration
import CoreBatch00212
import CoreBatch00120
import BUFM.ChartGenerators
import CoreBatch00114
import BUFM.SpanningWord
import Gen.Positions
import CoreBatch00111
import Positive.MatchedImage
import BUFM.MarkedTower
import BUFM.SiteLevels
import BUFM.LimitGroup
import BUFM.PolarPrecision
import BUFM.SitePrecision


-- Positive.LocalChartDescent
section



/-! # Descent of the flag bases, local tests and all additional coordinates -/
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

include hf in
theorem descend_chart
    (he : ∀ i x, Point.map d f hm (X' i x) = X i x)
    (hu : ∀ i, Over f (A.flag i).val) (hd : ∀ i j, Over f (A.extra i j)) :
    ∃ (G' : T → BUFM.Flags.Chart ι (ResidueField S)) (C : LocalCharts X' G' n),
      (∀ i, (G' i).idx = (G i).idx) ∧
      (∀ i, GeneralLinearGroup.map f (C.flag i) = A.flag i) ∧
      ∀ i j, f.mapMatrix (C.extra i j) = A.extra i j := by
  choose y hy using fun i ↦ descend_unit (hu i)
  choose z hz using fun i j ↦ BUFM.Flags.descend_matrix f (hd i j)
  let G' (i : T) : BUFM.Flags.Chart ι (ResidueField S) :=
    ⟨GeneralLinearGroup.map (residue S) (y i),(G i).idx⟩
  have hX (i x) : GeneralLinearGroup.map f (X' i x).mat = (X i x).mat :=
    congrArg Point.mat (he i x)
  refine ⟨G',{
    tags := fun i x ↦ (congrArg Point.tag (he i x)).trans (A.tags i x)
    flag := y
    residue_flag := fun _ ↦ rfl
    test := A.test
    extra := z
    stable := ?_
    enough := ?_ },fun _ ↦ rfl,hy,hz⟩
  · intro i j a b hab
    apply hf
    rw [map_zero]
    have hh (Y : GL ι S) (Z : GL ι S) :
        f.mapMatrix (Y.inv * Z.val * Y.val) =
          (GeneralLinearGroup.map f Y).inv * (GeneralLinearGroup.map f Z).val *
            (GeneralLinearGroup.map f Y).val := by rw [map_mul,map_mul]; rfl
    change f.mapMatrix _ a b = 0
    rw [hh,hy,hX]
    exact A.stable i j a b hab
  intro i
  rcases A.enough i with h|⟨v,h,hv⟩
  · exact .inl (reflect_generation hf h (hX i))
  refine .inr ⟨v,reflect_generation hf h (hX i),fun j ↦ ?_⟩
  exact Matrix.map_injective hf ((congrArg Units.val (hX i (v j))).trans
    ((hv j).trans (hz i j).symm))

end BUFM.SectionNine

end
end


-- Positive.ReflectEquations
section


/-! # Reconstruction of local parameters and reflection of word equations -/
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

namespace Descends
variable (D : Descends hm A₀ B₀)
include D hf

omit [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]
    [IsHausdorff (maximalIdeal R) R] [IsLocalHom f] in
theorem kernel {H : Subgroup U} (hk : H ≤ A₀.t.ker) : H ≤ B₀.t.ker := by
  intro x h
  rw [MonoidHom.mem_ker]
  apply Point.map_injective hm hf
  rw [D.rep,map_one]
  exact hk h

omit [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]
    [IsHausdorff (maximalIdeal R) R] [IsLocalHom f] in
theorem anchor {a : T} (ha : A₀.Y a = 1) : B₀.Y a = 1 := by
  apply Point.map_injective hm hf
  rw [D.frame,ha,map_one]

omit [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]
    [IsHausdorff (maximalIdeal R) R] [IsLocalHom f] in
theorem equations (he : AdicEquations m A₀.t X A₀.Y A₀.f) :
    ∃ X' : LocalValues L d μ, (∀ i x, Point.map d f hm (X' i x) = X i x) ∧
      AdicEquations m B₀.t X' B₀.Y B₀.f := by
  let X' : LocalValues L d μ := fun i x ↦
    (B₀.Y i)⁻¹ * B₀.t (m.localWord i x) * B₀.Y i
  refine ⟨X',?_,B₀.adic,B₀.tag,?_,?_⟩
  · intro i x
    dsimp [X']
    rw [map_mul,map_mul,map_inv,D.frame,D.rep,he.at_old]
    group
  · intro i x
    dsimp [X']
    group
  intro j
  apply reflect_mark hf hm
  rw [D.rep,D.rep,D.aux]
  exact he.at_aux j

end Descends
end BUFM.SectionNine

end
end


-- Positive.DescentData
section





/-! # Simultaneous descent of the full table of coordinates -/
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

variable {G' : T → BUFM.Flags.Chart ι (ResidueField S)} {A' : LocalCharts X' G' n}

local notation "AllPos" => Position ξ ι (Slot T) J
local notation "Basic" => Position ξ ι T J

structure TableDescent (hm : ∀ z, f (μ z).val = (ν z).val) (A₀ : Raw w d ν z)
    (A : LocalCharts X G n) (B₀ : Raw w d μ z') (A' : LocalCharts X' G' n)
    : Prop extends Descends hm A₀ B₀ where
  old : ∀ i x, Point.map d f hm (X' i x) = X i x
  idx : ∀ i, (G' i).idx = (G i).idx
  flag : ∀ i, GeneralLinearGroup.map f (A'.flag i) = A.flag i
  extra : ∀ i j, f.mapMatrix (A'.extra i j) = A.extra i j

include hf hm in
theorem descend_table (hw : Generates w) (E : AdicEquations m A₀.t X A₀.Y A₀.f)
    (ht : ∀ i, table w A₀.t A₀.f (extras A₀.Y A) i ∈ Set.range f) :
    ∃ (z' : Basic → S) (B₀ : Raw w d μ z') (X' : LocalValues L d μ)
      (G' : T → BUFM.Flags.Chart ι (ResidueField S)) (A' : LocalCharts X' G' n),
      TableDescent hm A₀ A B₀ A' ∧ AdicEquations m B₀.t X' B₀.Y B₀.f := by
  obtain ⟨z',B₀,hB⟩ := descend_raw (A₀ := A₀) hf hm hw
    (fun k i j ↦ ht (.inl (k,i,j))) (fun k i j ↦ ht (.inr (.inl ((k,.inl true),i,j))))
    (fun j i ↦ ht (.inr (.inr (j,i))))
  obtain ⟨X',hx,he⟩ := hB.equations hf hm E
  obtain ⟨G',A',hg,hu,hd⟩ := descend_chart hf hm A hx
    (fun k i j ↦ ht (.inr (.inl ((k,.inl false),i,j))))
    (fun k y i j ↦ ht (.inr (.inl ((k,.inr y),i,j))))
  exact ⟨z',B₀,X',G',A',⟨hB,hx,hg,hu,hd⟩,he⟩

end BUFM.SectionNine

end
end


-- Positive.DescentEntries
section


/-! # Recovery of translated coordinates and of every original local value -/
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
    
    {t : U →* Point d ν} {w : ξ → U}

variable {T J : Type u} {L : T → Type u} {X : LocalValues L d ν} {X' : LocalValues L d μ}
    {Y : T → Point d ν} {g : J → R[X]} {m : Words U L J}
    {G : T → BUFM.Flags.Chart ι (ResidueField R)} {n : T → ℕ}
    {A : LocalCharts X G n}

variable {z : Position ξ ι T J → R} {A₀ : Raw w d ν z}
    {z' : Position ξ ι T J → S} {B₀ : Raw w d μ z'}

variable {G' : T → BUFM.Flags.Chart ι (ResidueField S)} {A' : LocalCharts X' G' n}

local notation "AllPos" => Position ξ ι (Slot T) J
local notation "Basic" => Position ξ ι T J

namespace TableDescent
variable (D : TableDescent hm A₀ A B₀ A')
include D

omit [IsLocalHom f] in
theorem entries : Narrow.Stored (1 : GL ι R) A₀.Y A f := by
  refine ⟨BUFM.Flags.Over.one _,?_,?_,?_,?_⟩
  · intro i k l
    exact ⟨_,congrArg (fun x ↦ x.mat.val k l) (D.frame i)⟩
  · intro i k l
    exact ⟨_,congrArg (fun x ↦ x.val k l) (D.flag i)⟩
  · intro i j k l
    exact ⟨_,congrArg (fun x ↦ x k l) (D.extra i j)⟩
  intro i x k l
  exact ⟨_,congrArg (fun y ↦ y.mat.val k l) (D.old i x)⟩

omit [IsLocalHom f] in
theorem table_map (s : AllPos) :
    f (table w B₀.t B₀.f (extras B₀.Y A') s) = table w A₀.t A₀.f (extras A₀.Y A) s := by
  rcases s with ⟨i,k,l⟩ | (⟨⟨i,(a|j)⟩,k,l⟩ | ⟨j,t⟩)
  · exact congrArg (fun x ↦ x.mat.val k l) (D.rep (w i))
  · cases a
    · exact congrArg (fun x ↦ x.val k l) (D.flag i)
    exact congrArg (fun x ↦ x.mat.val k l) (D.frame i)
  · exact congrArg (fun x ↦ x k l) (D.extra i j)
  change f ((B₀.f j).coeff t) = (A₀.f j).coeff t
  rw [← D.aux,coeff_map]

end TableDescent
end BUFM.SectionNine

end
end


-- Positive.DescentSpanning
section





/-! # The spanning minor descends before passage to a curve -/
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
    
    {t : U →* Point d ν} {w : ξ → U}

variable {T J : Type u} {L : T → Type u} {X : LocalValues L d ν} {X' : LocalValues L d μ}
    {Y : T → Point d ν} {g : J → R[X]} {m : Words U L J}
    {G : T → BUFM.Flags.Chart ι (ResidueField R)} {n : T → ℕ}
    {A : LocalCharts X G n}

variable {z : Position ξ ι T J → R} {A₀ : Raw w d ν z}
    {z' : Position ξ ι T J → S} {B₀ : Raw w d μ z'}

variable {G' : T → BUFM.Flags.Chart ι (ResidueField S)} {A' : LocalCharts X' G' n}


namespace TableDescent
variable (D : TableDescent hm A₀ A B₀ A')
include D

variable [Fintype (Cells P)]
omit [IsLocalHom f] in
theorem minor (b : Cells P → U) : f (B₀.basisElement b) = A₀.basisElement b := by
  rw [Raw.basisElement,Raw.basisElement,basisDet,basisDet,RingHom.map_det]
  congr 1
  ext i j
  exact congrArg (fun x ↦ x.mat.val i.val.1 i.val.2) (D.rep (b j))

variable {p : ℕ} [Fact p.Prime] {F : FixedBase d p} {v : U →* F.Γ} {H₀ : Subgroup F.Γ}
    {K : Type u} [Field K] [Algebra S K]

omit [IsLocalHom f] in
include hf in
theorem nonspanning (Y₀ : Origin B₀ F v H₀)
    (hb : ∀ b : Cells P → U, (∀ i, F.q (v (b i)) = 1) → A₀.basisElement b = 0) :
    ¬ B₀.Spanning (F.q.comp v) (algebraMap S K) := by
  rw [B₀.spanning_iff Y₀]
  rintro ⟨b,hb₁,hb₂⟩
  apply hb₂
  have he : B₀.basisElement b = 0 := hf (by rw [D.minor hm,hb b hb₁,map_zero])
  rw [he,map_zero]

end TableDescent
end BUFM.SectionNine

end
end


-- Positive.ProperHull
section



/-! # Strict defect for a nonspanning representation -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar SubDual GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι U Z ξ R S : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U] [TopologicalSpace U]
    [CommRing R] [IsNoetherianRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {w : ξ → U} {T J : Type u} {z : Position ξ ι T J → S} {A : Raw w d ν z}
    {Δ : Type u} [Group Δ] {q : U →* Δ} {tag : ∀ g : q.ker, (A.t g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F] {s : S →+* R}

omit [Fintype ι] [DecidableEq ι] in
theorem position_rank (K : Type u) [Field K] (P : ι → ι → Prop) [Fintype (Cells P)] :
    finrank K (positions K P) = Fintype.card (Cells P) := by
  let l : positions K P ≃ₗ[K] (Cells P → K) :=
    { toEquiv := readSpace P K
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [l.finrank_eq,Module.finrank_pi]

theorem strict_nonspan (h : ¬ A.Spanning q (algebraMap S K)) :
    (imageAlgebra q tag K).toSubmodule < positions K P := by
  let j := algebraMap S K
  let t := (Point.map d (ν := ν) (μ := induced j ν) j (fun _ ↦ rfl)).comp A.t
  have ht' (x : q.ker) : (t x.val).tag = 1 := tag x
  refine ⟨fun X hx ↦ hull_inside (r := t) q ht' X hx,?_⟩
  intro hw
  apply h
  intro X hx
  rw [one_smul]
  exact hw hx

theorem curve_rank (I : Lattice.Tests (imageAlgebra q tag K) (representation A.t q tag))
    (hn : algebraMap R F (s I.a) ≠ 0) :
    Lattice.rank (curveHull F s q tag) ≤ Lattice.rank (imageAlgebra q tag K) :=
  I.rank_curve (f := (algebraMap R F).comp s) hn (fun i ↦ Lattice.gen_mem _ i)

end BUFM.SectionNine

end
end


-- Positive.ProperCurve
section



/-! # Strictness in the special fibre of the curve -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar SubDual GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι U Z ξ R S : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U] [TopologicalSpace U]
    [CommRing R] [IsNoetherianRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {w : ξ → U} {T J : Type u} {z : Position ξ ι T J → S} {A : Raw w d ν z}
    {Δ : Type u} [Group Δ] {q : U →* Δ} {tag : ∀ g : q.ker, (A.t g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F] {s : S →+* R}

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]

theorem proper_curve (h : ¬ A.Spanning q (algebraMap S K))
    (I : Lattice.Tests (imageAlgebra q tag K) (representation A.t q tag))
    (hn : algebraMap R F (s I.a) ≠ 0) :
    (Lattice.quotientAlgebra (curveHull F s q tag) residue_surjective).toSubmodule <
      positions (ResidueField R) P := by
  classical
  have h₁ := Submodule.finrank_lt_finrank_of_lt (strict_nonspan (tag := tag) h)
  have h₂ := lt_of_le_of_lt (curve_rank I hn) h₁
  have h₃ : finrank (ResidueField R) (Lattice.specialize (residue R)
      (curveHull F s q tag).toSubmodule) < finrank (ResidueField R) (positions (ResidueField R) P) := by
    rw [Lattice.rank_specialize,position_rank,← position_rank K P]
    exact h₂
  refine ⟨fun X hx ↦ ?_,fun hh ↦ not_le_of_gt h₃ (Submodule.finrank_mono hh)⟩
  exact inside_fibre (r := (specialize d s ν).comp A.t) q (fun g ↦ tag g)
    (K := F) residue_surjective X hx

end BUFM.SectionNine

end
end


-- Positive.FiniteDescent
section


/-! # Dimension is unchanged by passing to the subring generated by the table -/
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
    
    {t : U →* Point d ν} {w : ξ → U}

variable {T J : Type u} {L : T → Type u} {X : LocalValues L d ν} {X' : LocalValues L d μ}
    {Y : T → Point d ν} {g : J → R[X]} {m : Words U L J}
    {G : T → BUFM.Flags.Chart ι (ResidueField R)} {n : T → ℕ}
    {A : LocalCharts X G n}

variable {z : Position ξ ι T J → R} {A₀ : Raw w d ν z}
    {z' : Position ξ ι T J → S} {B₀ : Raw w d μ z'}

variable {G' : T → BUFM.Flags.Chart ι (ResidueField S)} {A' : LocalCharts X' G' n}


namespace TableDescent
variable (D : TableDescent hm A₀ A B₀ A')
include D

variable {O Λ : Type u} [CommRing O] [CommRing Λ] [IsLocalRing O] [IsLocalRing Λ]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]
    [Fintype ξ] [Fintype T] [Fintype J]
    {b : O →+* R} {φ : MvPowerSeries (Position ξ ι T J) Λ →+* R} {c : (Position ξ ι T J) → Λ}

include hf in
theorem finite_dim (hb : b.range ≤ f.range) (hs : Function.Surjective φ)
    (hC : A.FiniteChart b (φ.comp (MvPowerSeries.C (Position ξ ι T J) Λ)))
    (hc : ∀ i, φ (translated c i) = record w A₀.t A₀.Y A₀.f i) :
    ringKrullDim R = ringKrullDim S := by
  haveI := toward_finite φ
  obtain ⟨τ,y,hy,hz⟩ := (D.entries hm).original_base hb hC
  have hfin : f.Finite := by
    apply finite_translated (z := c) hs hy hz
    intro s
    rw [hc]
    rcases s with ⟨i,k,l⟩ | (⟨i,k,l⟩ | ⟨j,t⟩)
    · exact ⟨_,congrArg (fun x ↦ x.mat.val k l) (D.rep (w i))⟩
    · exact ⟨_,congrArg (fun x ↦ x.mat.val k l) (D.frame i)⟩
    exact ⟨_,D.table_map hm (.inr (.inr (j,t)))⟩
  letI := f.toAlgebra
  haveI : Module.Finite S R := hfin
  haveI := Algebra.IsIntegral.of_finite S R
  exact integral_dimension hf

end TableDescent
end BUFM.SectionNine

end
end


-- Positive.SiteComparisonPoint
section


/-! # Obtaining the required arithmetic representative from stabilized words -/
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
    (eqs : WordEquations m ((specialize d (f.comp s) ν).comp A.t) (changeValues (ν' := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl) X) (A.frames (μ := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl)) (A.marks (f.comp s))) (ha : (A.frames (μ := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl)) a = 1)

variable {e : U} {π : B}

include hw hd hl hc hh eqs ha in
theorem site_count (hn : c ≤ n) (hp : Precision p k π)
    (hk : limit K ≤ A.t.ker) (hre : V.p₀ e = V.q₁ V.conjugation)
    (hit : ∀ y, Match V.p₀ V.q₁ ((specialize d (f.comp s) ν).comp A.t) y → q.ker.map ((specialize d (f.comp s) ν).comp A.t) = V.q.ker.map y) :
    Count s f A.t (limit K) m A.f (Lattice.quotientAlgebra (curveHull F s q tag) hf)
      (Fintype.card V.W * archRank ((residue R).comp s) (A.t e).mat
        (Lattice.quotientAlgebra (curveHull F s q tag) residue_surjective))
      (expense (curveHull F s q tag) J) (KernelSize.index I.a ^ (Lattice.rank (curveHull F s q tag) * Nat.card ξ)) := by
  have hker : limit K ≤ (((specialize d (f.comp s) ν).comp A.t)).ker := by
    intro i hi
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,show A.t i = 1 from hk hi,map_one]
  obtain ⟨y,hy,h₁,h₂⟩ := V.representative ((specialize d (f.comp s) ν).comp A.t) eqs.lc
    ((at_size hd (show Nat.card (Point d (induced (f.comp s) ν)) ≤ n from hc ▸ hn) _ eqs.lc).mpr hker)
  let H := V.atPoint (f.comp s) (μ := (induced (f.comp s) ν)) (fun _ ↦ rfl) hy hp h₁ h₂ eqs
  exact site_estimate V hy hf I hw hd hl hc hh (hit _ hy) eqs ha H hre

end BUFM.SectionNine

end
end


-- Positive.RawPoint
section



/-! # Transport of the matrix and marking equations from a complete coefficient ring -/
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

omit [Fintype T] [Fintype J] in
theorem cut_equations (E : AdicEquations m A.t X A.Y A.f) :
    WordEquations m ((specialize d (f.comp s) ν).comp A.t) (changeValues (ν' := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl) X) (A.frames (μ := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl)) (A.marks (f.comp s)) := by
  refine ⟨E.cont.specialize _ _,E.tag,?_,fun j ↦ (E.at_aux j).base _ _⟩
  intro i x
  rw [MonoidHom.comp_apply,E.at_old,map_mul,map_mul,map_inv]
  rfl

omit [Fintype T] [Fintype J] [Finite B] [IsLocalRing B] in
theorem anchor (h : A.Y a = 1) : (A.frames (μ := (induced (f.comp s) ν)) (f.comp s) (fun _ ↦ rfl)) a = 1 := by
  change specialize d (f.comp s) ν (A.Y a) = 1
  rw [h,map_one]

end BUFM.SectionNine

end
end


-- Positive.ChooseSite
section





/-! # Simultaneous choice of the deep arithmetic test and the kernel image -/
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
    {R B F : Type u} [CommRing R] [CommRing B] [Field F] [Algebra R F]
    [IsNoetherianRing B] [IsLocalRing B] [Finite B]
    {s : S →+* R} {f : R →+* B}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
  [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [IsFractionRing R F]
  (hf : Function.Surjective f)
  (I : Lattice.Tests (curveHull F s (Ω.q.comp v) tag) (Lattice.change (representation A.t (Ω.q.comp v) tag) s))


variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

open Filter
include D hw hd in
omit [IsLocalRing B] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] in
theorem choose_site (hv : Function.Surjective v) (hh : 0 < h) (hc : 0 < c)
    (k : ℕ) (j : ℕ) :
    ∃ n, j ≤ n ∧ Ready Y m (K (σ n)) (u (σ n)) (fun _ ↦ 1) (σ n) k h c ∧
      ∀ x : U →* Point d (induced (f.comp s) ν),
        (Ω.q.comp v).ker.map x = (Ω.q.comp (u (σ n))).ker.map x := by
  have h₁ := D.move.ready (ys := fun _ ↦ 1) Y hw
    (fun _ ↦ by rw [map_one,map_one]) k hh hc
  have h₂ := D.move.eventually_same hw (Point d (induced (f.comp s) ν)) hv
  exact ((eventually_ge_atTop j).and
    (hd.growing.tendsto_atTop.eventually (h₁.and h₂))).exists

end BUFM.SectionNine

end
end


-- Positive.TowerCount
section


/-! # One finite comparison from the moving arithmetic tower, without residual matrix units -/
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
    {R B F : Type u} [CommRing R] [CommRing B] [Field F] [Algebra R F]
    [IsNoetherianRing B] [IsLocalRing B] [Finite B]
    {s : S →+* R} {f : R →+* B}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
  [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [IsFractionRing R F]
  (hf : Function.Surjective f)
  (I : Lattice.Tests (curveHull F s (Ω.q.comp v) tag) (Lattice.change (representation A.t (Ω.q.comp v) tag) s))


variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {π : B} {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

include Y hw hd hv hW he ha hk in
theorem tower_count [CharP (ResidueField B) p] (hp : Precision p k π) :
    Count s f A.t (limit K) m A.f (Lattice.quotientAlgebra (curveHull F s (Ω.q.comp v) tag) hf)
      (places * archRank ((residue R).comp s) (A.t e).mat
        (Lattice.quotientAlgebra (curveHull F s (Ω.q.comp v) tag) residue_surjective))
      (expense (curveHull F s (Ω.q.comp v) tag) J) (KernelSize.index I.a ^ (Lattice.rank (curveHull F s (Ω.q.comp v) tag) * Nat.card ξ)) := by
  classical
  letI : Fintype (Cells P) := Fintype.ofFinite _
  let c := Nat.card (Point d (induced (f.comp s) ν))
  let j := Nat.card (Point d (up (induced (f.comp s) ν)))
  have hc : 0 < c := Nat.card_pos
  have hh := dual_order_positive (C := C) (Q := Point d (induced (f.comp s) ν)) d (induced (f.comp s) ν) hp
  obtain ⟨n,hn,hready,hsame⟩ := choose_site (s := s) (f := f) D Y hw hd hv hh hc k (max c j)
  let M := D.levels (σ n)
  obtain ⟨tr,td,_⟩ := D.duality (σ n) k (precision_pos hp)
  let V := M.site hready td
  have hj : Fintype.card V.W = places := hW (σ n)
  rw [← hj]
  refine site_count V hf I hw hd (le_trans (le_max_right c j) hn) rfl rfl
    (cut_equations he) (anchor ha) (le_trans (le_max_left c j) hn) hp hk M.word ?_
  intro y hy
  exact (hsame ((specialize d (f.comp s) ν).comp A.t)).trans (M.kernel_match hy)

end BUFM.SectionNine

end
end


-- Positive.ArchLimit
section



/-! # The signs on the fixed real word after passage to the limit -/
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
    {R B F : Type u} [CommRing R] [CommRing B] [Field F] [Algebra R F]
    [IsNoetherianRing B] [IsLocalRing B] [Finite B]
    {s : S →+* R} {f : R →+* B}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
  [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [IsFractionRing R F]
  (hf : Function.Surjective f)
  (I : Lattice.Tests (curveHull F s (Ω.q.comp v) tag) (Lattice.change (representation A.t (Ω.q.comp v) tag) s))


variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

open PadicInt
include D in
omit [Finite Z] [Finite (ResidueField S)] in
theorem arch_limit :
    Ω.ε (Ω.q (v e)) = -1 ∧ d.δ (Ω.ζ (Ω.q (v e))) = -1 := by
  have h := (Ω.continuous.tendsto _).comp (D.move.convergence e)
  constructor
  · apply Patch.eq_of_precisions (maximalIdeal ℤ_[p])
    intro i
    obtain ⟨k,hk⟩ := (h.eventually ((Ω.finite i).eventually_eq _)).exists
    change toZModPow i (Ω.ε (Ω.q (u k e))) = toZModPow i (Ω.ε (Ω.q (v e))) at hk
    rw [(D.levels k).over _ _ (D.levels k).word] at hk
    let he := (D.levels k).real (D.levels k).arch
    rw [Ideal.Quotient.eq,maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
      ← ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero,← hk]
    exact congrArg (toZModPow i) he.cyclo
  obtain ⟨k,hk⟩ := (h.eventually (D.finite.eventually_eq _)).exists
  change Ω.ζ (Ω.q (u k e)) = Ω.ζ (Ω.q (v e)) at hk
  rw [← hk,(D.levels k).over _ _ (D.levels k).word]
  exact ((D.levels k).real (D.levels k).arch).sign

end BUFM.SectionNine

end
end


-- Positive.TowerDimension
section




/-! # Prime dimension estimate on a labelled tower with no residual span hypothesis -/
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
    {R B F : Type u} [CommRing R] [CommRing B] [Field F] [Algebra R F]
    [IsNoetherianRing B] [IsLocalRing B] [Finite B]
    {s : S →+* R} {f : R →+* B}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
  [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [IsFractionRing R F]
  (hf : Function.Surjective f)
  (I : Lattice.Tests (curveHull F s (Ω.q.comp v) tag) (Lattice.change (representation A.t (Ω.q.comp v) tag) s))


variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {π : B} {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

variable [CompactSpace U] {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)}
    {n₀ : T → ℕ} (Z₀ : LocalCharts X F₀ n₀)
    [IsHausdorff (maximalIdeal R) R] [CharP (ResidueField R) p]
    {Λ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [Fintype τ] [IsDomain S]
    {ψ : MvPowerSeries τ Λ →+* S} {rel : Finset (RingHom.ker ψ)}
    (P₀ : Chart ψ rel) {M : Type u} [Field M] [Algebra S M]
    (I₀ : Lattice.Tests (SubDual.imageAlgebra (Ω.q.comp v) tag M)
      (representation A.t (Ω.q.comp v) tag))
    {deg : T → ℕ} {b₀ dim : ℕ}

include Y hw hd hW he ha hk P₀ hv in
theorem tower_dimension (CA : Series.CommutativeAlgebra.{u}) (cv : Continuous v)
    (hm : ∀ i, n₀ i ≤ deg i + 2) (hb : ringKrullDim Λ = b₀) (hs : ringKrullDim S = dim)
    (hn : algebraMap R F (s I₀.a) ≠ 0)
    (base : ∀ z, ∃ y, ψ (MvPowerSeries.C τ Λ y) = (ν z).val)
    (det : Detects (ψ.comp (MvPowerSeries.C τ Λ)) A.t A.f (extras A.Y Z₀)) :
    dim + places * archRank ((residue R).comp s) (A.t e).mat
      (Lattice.quotientAlgebra (curveHull F s (Ω.q.comp v) tag) residue_surjective) ≤
      b₀ + Fintype.card ι * Fintype.card J +
        (∑ i, deg i * (use_flags he Z₀).count ((residue R).comp s)
          (Lattice.quotientAlgebra (curveHull F s (Ω.q.comp v) tag) residue_surjective) i) +
          10 * (Fintype.card T + 1) * Fintype.card ι ^ 4 := by
  obtain ⟨x,hx⟩ := (Ω.onto.comp hv) Ω.γ
  let W : Control A.t (Ω.q.comp v) (ψ.comp (MvPowerSeries.C τ Λ)) e x
      (Ω.ε.comp (Ω.q.comp v)) (d.δ.comp (Ω.ζ.comp (Ω.q.comp v))) :=
    ⟨base,he.cont,Ω.pull_joint v,Ω.pull_digits cv hx,(arch_limit D).1,(arch_limit D).2⟩
  obtain ⟨I⟩ := Lattice.has_tests (A := (curveHull F s (Ω.q.comp v) tag)) (Lattice.change (representation A.t (Ω.q.comp v) tag) s) rfl
  let k := KernelSize.index I.a ^ (Lattice.rank (curveHull F s (Ω.q.comp v) tag) * Nat.card ξ)
  haveI := Presentation.local_cut R k
  haveI := Presentation.finite_cut_ring R k
  let f := KernelSize.cut R k
  haveI := to_finite f
  haveI := Primes.charp_over (p := p) f
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  obtain ⟨π,hp⟩ := precision_cut (p := p) (D := R) k
  have hcount := tower_count hf I D Y hw hd hv hW he ha hk hp
  exact curve_dimension P₀ I₀ he Z₀ W hn hk det CA hb hs hm hf hcount (KernelSize.exceeds R k)

end BUFM.SectionNine

end
end
