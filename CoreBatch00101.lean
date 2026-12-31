import Positive.SignedPairPoint
import BUFM.Subpattern
import Positive.GenericDual
import Positive.PairedSupport
import BUFM.PairOpen
import BUFM.RetainedMinor
import BUFM.PairBasis
import BUFM.RetainedHalf
import Positive.PairedGeneric
import BUFM.FreeFinite
import BUFM.OpenAvoidance
import BUFM.ViewCyclotomy
import BUFM.SplitDyadic
import BUFM.SignedSplit
import BUFM.InitialSigns
import BUFM.SplitOpen
import Positive.Ground
import Positive.AdicHalves
import BUFM.CoordinatedFlags


-- Positive.PairedReduction
section




set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)

omit [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O] in
theorem parts_refine {P Q : ι → ι → Prop} (h : ∀ i j, P i j → Q i j) :
    ∀ i j : Rows ι O, parts P i j → parts Q i j := by
  rintro (i|o|i) (j|q|j) <;> first | exact h _ _ | exact fun a ↦ a

omit [Fintype O] [DecidableEq O] in
theorem refinement :
    Refines (fineShape L η O) (coarseShape L η O) :=
  ⟨parts_refine (fun _ _ ↦ id),rfl,rfl⟩

theorem on_lattice : Realization L η O (coarse M H) (RingHom.id R) :=
  ⟨L.coarse_eq,L.action,fun _ _ _ ↦ coarse_support L _ _ _⟩

theorem on_residue : Realization L η O (coarse M H) (residue R) :=
  ⟨L.coarse_eq,L.special.preserves,fun _ _ _ ↦ fine_support L _ _ _⟩

variable [IsNoetherianRing R]

def lattice (L : RichDual M H τ) (E : Multiplier H τ η O) (C : SignedSource B τ) :
    B →* Point (coarseShape L η O) (value L η) :=
  (on_lattice L).representation C E

def reduced (L : RichDual M H τ) (E : Multiplier H τ η O) (C : SignedSource B τ) :
    B →* Point (fineShape L η O) (over L η (residue R)) :=
  (on_residue L).representation C E

theorem agreement :
    ((refinement L (η := η) (O := O)).extend (over L η (residue R))).comp (reduced L E C) =
    (Point.map (coarseShape L η O) (residue R) (ν := value L η) (μ := over L η (residue R))
      (fun _ ↦ rfl)).comp (lattice L E C) := by
  apply MonoidHom.ext
  intro g
  apply Point.ext
  · change ((on_residue L).representation C E g).tag =
      ((on_lattice L).representation C E g).tag
    rw [Realization.tag,Realization.tag]
  apply Units.ext
  change ((on_residue L).representation C E g).mat.val =
    (residue R).mapMatrix ((on_lattice L).representation C E g).mat.val
  rcases Int.units_eq_one_or (C.sign g) with h|h
  · rw [Realization.at_positive _ _ _ h,Realization.at_positive _ _ _ h]
    rfl
  rw [Realization.at_negative _ _ _ h,Realization.at_negative _ _ _ h,map_mul]
  have he : (residue R).mapMatrix (perm PairedModel.flip : Matrix (Rows ι O) (Rows ι O) R) = perm PairedModel.flip := by
    ext i j
    simp [perm,apply_ite (residue R)]
  rw [he]
  rfl

end Whole
end BUFM.Reduction

end
end


-- Positive.PairValues
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)

theorem tag_of (g : B) : (reduced L E C g).tag = (label L η (C.part g),C.sign g) :=
  Realization.tag E (on_residue L) C g

theorem sign_of (g : B) : (fineShape L η O).δ (reduced L E C g).tag = (C.sign g).val := by
  rw [tag_of]
  rfl

theorem reduction_at {g : B} (hg : C.sign g = 1) :
    (reduced L E C g).mat.val = reductionOf (matrix O M τ η) (C.part g) :=
  Realization.at_positive E (on_residue L) C hg

theorem at_involution {c : B} (hc : C.sign c = -1) (h : C.part c = 1) :
    (reduced L E C c).tag = signTag (Labels L η) ∧
    (fineShape L η O).π (reduced L E C c).tag = PairedModel.flip ∧ (reduced L E C c).mat.val = perm PairedModel.flip ∧
    over L η (residue R) (reduced L E C c).tag = 1 := by
  have he : reduced L E C c = (on_residue L (η := η) (O := O)).arch :=
    Realization.at_real E (on_residue L) C hc h
  rw [he]
  exact ⟨rfl,Realization.negative_action (on_residue L),rfl,map_one (Units.map _)⟩

variable [IsNoetherianRing R]

theorem shared_tag (g : B) : (lattice L E C g).tag = (reduced L E C g).tag :=
  (Realization.tag E (on_lattice L) C g).trans (tag_of L E C g).symm

theorem lattice_at {g : B} (hg : C.sign g = 1) :
    (lattice L E C g).mat.val = matrix O M τ η (C.part g) :=
  Realization.at_positive E (on_lattice L) C hg

end Whole
end BUFM.Reduction

end
end


-- Positive.LabelOpen
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)
open Filter Topology Transversal Avoidance
variable [TopologicalSpace G] [TopologicalSpace B] [IsTopologicalGroup B]

omit [IsDomain R] [Finite (ResidueField R)] [H.Normal] in
theorem first_digit (h : IsLocallyConstant (coeff (truncate R 1) M)) :
    IsLocallyConstant (reductionOf M) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h g] with x hx
  ext i j
  have hu := Ideal.Quotient.eq.mp (congrArg (fun Y ↦ Y i j) hx :
    truncate R 1 (M x i j) = truncate R 1 (M g i j))
  rw [pow_one] at hu
  exact Ideal.Quotient.eq.mpr hu

theorem label_lc (hm : IsLocallyConstant (reductionOf M)) (hη : IsLocallyConstant η) :
    IsLocallyConstant (label L η) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hm g,
    (IsLocallyConstant.iff_eventually_eq _).mp hη g] with x hx hu
  exact Subtype.ext (Prod.ext (L.special.factor hx) hu)

omit [IsTopologicalGroup B] in
theorem tags_lc (hm : IsLocallyConstant (reductionOf M)) (hη : IsLocallyConstant η)
    (hc : Continuous C.part) (hs : IsLocallyConstant C.sign) :
    IsLocallyConstant (Point.tags.comp (reduced L E C)) := by
  have ht : ⇑(Point.tags.comp (reduced L E C)) =
      fun g ↦ (label L η (C.part g),C.sign g) := funext (tag_of L E C)
  rw [ht]
  exact ((label_lc L hm hη).comp_continuous hc).prodMk hs

end Whole
end BUFM.Reduction

end
end


-- Positive.RetainedHalf
section






set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)
    [Subsingleton O] [Fintype (Cells (parts (O := O) (coarse M H)))]
    {n : ℕ}

include L E in
theorem choose_precision :
    ∃ n : ℕ, 1 ≤ n ∧ Retained (parts (coarse M H)) (subgroupValues M τ η O H) n := by
  let f := algebraMap R (FractionRing R)
  apply retain_minor f
  · intro g
    rw [← coarse_parts (O := O) (η := η) L]
    exact on_pos (mem_image g.property)
  intro X hX
  rw [one_smul]
  change X ∈ matrixSpan ((Transversal.coeff f (matrix O M τ η)).comp H.subtype)
  rw [Whole.generic_span L E (f := f) (IsFractionRing.injective _ _)]
  exact hX

variable {Δ : Type u} [Group Δ] {q : B →* Δ}

omit [Subsingleton O] in
theorem spreading (hd : Retained (parts (coarse M H)) (subgroupValues M τ η O H) n)
    (hh : PrecisionHit M H τ η O C q n) :
    ∃ b : Cells (parts (O := O) (coarse M H)) → B, (∀ i, q (b i) = 1) ∧
    basisDet (parts (coarse M H)) (fun i ↦ (lattice L E C (b i)).mat.val) ≠ 0 ∧
    Deep (basisDet (parts (coarse M H)) (fun i ↦ (lattice L E C (b i)).mat.val)) n := by
  let s := fun x : q.ker ↦ (lattice L E C x.val).mat.val
  have hs : Matched (subgroupValues M τ η O H) n s := by
    intro g
    obtain ⟨x,hx,hi,he⟩ := hh _ g.property
    refine ⟨⟨x,hx⟩,?_⟩
    unfold s
    rw [lattice_at L E C hi]
    exact he
  obtain ⟨c,hc⟩ := hd s hs
  exact ⟨fun i ↦ (c i).val,fun i ↦ (c i).property,hc⟩

end Whole
end BUFM.Reduction

end
end


-- Positive.LatticeOpen
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)
open Filter Topology Transversal Avoidance
variable [TopologicalSpace G] [TopologicalSpace B] [IsTopologicalGroup B]
variable [IsTopologicalGroup G] [IsNoetherianRing R]

theorem lattice_adic (hm : ∀ k, IsLocallyConstant (coeff (truncate R k) M))
    (hη : IsLocallyConstant η) (hτ : Continuous τ) (hc : Continuous C.part)
    (hs : IsLocallyConstant C.sign) : AdicPoints (lattice L E C) := by
  intro n
  have ha := tags_lc L E C (first_digit (hm 1)) hη hc hs
  have hu := (truncated_lc O n (hm n) hη hτ).comp_continuous hc
  apply Marked.lc_of_open
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ha 1,
    (IsLocallyConstant.iff_eventually_eq _).mp hs 1,
    (IsLocallyConstant.iff_eventually_eq _).mp hu 1] with x hx he hf
  rw [map_one] at he hx
  apply MonoidHom.mem_ker.mpr
  apply Point.ext
  · exact (shared_tag L E C x).trans hx
  apply Units.ext
  change (truncate R n).mapMatrix ((lattice L E C x).mat.val) = 1
  rw [lattice_at L E C he]
  change coeff (truncate R n) (matrix O M τ η) (C.part x) =
    coeff (truncate R n) (matrix O M τ η) (C.part 1) at hf
  rw [C.at_one,map_one] at hf
  exact hf

omit [IsTopologicalGroup G] [TopologicalSpace G] [IsTopologicalGroup B] in
theorem reduced_lc (h : AdicPoints (lattice L E C)) :
    IsLocallyConstant (reduced L E C) := by
  have hu := h.specialize (μ := over L η (residue R)) (residue R) (fun _ ↦ rfl)
  rw [← agreement] at hu
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hu g] with x hx
  exact (refinement L (η := η) (O := O)).injective hx

end Whole
end BUFM.Reduction

end
end


-- Positive.KeptPair
section




set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)
    {n p : ℕ} [Fact p.Prime]
    {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
    {j : G →* GK F} {V : FieldView F K}
    {χ : B →* ℤ_[p]ˣ} {β : GK K →* B}


omit [Finite (ResidueField R)] [H.Normal] in
theorem hit_part (hj : Function.Injective j)
    (hH : H = (epsilon F p).ker.comap j)
    (hb : ∀ y, C.sign (β y) = 1 ∧ j (C.part (β y)) = V.emb y ∧ χ (β y) = epsilon K p y)
    (hk : Kept p j (Transversal.coeff (truncate R n) (matrix O M τ η)) V)
    (g : G) (hg : g ∈ H) :
    ∃ x : B, C.sign x = 1 ∧ C.part x ∈ H ∧ χ x = 1 ∧
      (truncate R n).mapMatrix (matrix O M τ η (C.part x)) =
        (truncate R n).mapMatrix (matrix O M τ η g) := by
  obtain ⟨y,z,hz,he,hχ⟩ := hk g
  obtain ⟨hs,hjz,hχz⟩ := hb y
  rw [hH] at hg ⊢
  have h₁ : epsilon K p y = 1 := hχ.trans (MonoidHom.mem_ker.mp hg)
  refine ⟨β y,hs,?_,hχz.trans h₁,?_⟩
  · change epsilon F p (j (C.part (β y))) = 1
    rw [hjz,V.cyclotomic,h₁]
  rw [hj (hjz.trans hz.symm)]
  exact he

theorem hit_pair (hj : Function.Injective j)
    (hH : H = (epsilon F p).ker.comap j)
    (hb : ∀ y, C.sign (β y) = 1 ∧ j (C.part (β y)) = V.emb y ∧ χ (β y) = epsilon K p y)
    (hk : Kept p j (Transversal.coeff (truncate R n) (matrix O M τ η)) V) :
    PrecisionHit M H τ η O C (χ.prod (Point.tags.comp (reduced L E C))) n := by
  intro g hg
  obtain ⟨x,hs,hx,hχ,he⟩ := hit_part C hj hH hb hk g hg
  refine ⟨x,?_,hs,he⟩
  change (χ x,(reduced L E C x).tag) = (1,1)
  have hl := MonoidHom.mem_ker.mp (label_kernel L E.kernel hx)
  rw [hχ,tag_of,hs,hl]
  rfl

end Whole
end BUFM.Reduction

end
end


-- Positive.PairOld
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)

abbrev level (L : RichDual M H τ) (E : Multiplier H τ η O) (C : SignedSource B τ) (n : ℕ) :=
  (descend (maximalIdeal R) (coarseShape L η O) (value L η) n).comp (lattice L E C)

theorem level_entry {n : ℕ} {g : B} (hg : level L E C n g = 1)
    (i j : Rows ι O) : ((lattice L E C g).mat.val - 1) i j ∈ maximalIdeal R ^ n := by
  have hm : (truncate R n).mapMatrix ((lattice L E C g).mat.val) =
      (truncate R n).mapMatrix 1 := by
    rw [map_one]
    exact congrArg (fun x ↦ x.mat.val) hg
  exact Ideal.Quotient.eq.mp (congrArg (fun Y ↦ Y i j) hm)

theorem residual_of_level {n : ℕ} (hn : 1 ≤ n) {g : B} (hg : level L E C n g = 1) :
    reduced L E C g = 1 := by
  apply Point.ext
  · rw [← shared_tag]
    exact congrArg Point.tag hg
  apply Units.ext
  have he := DFunLike.congr_fun (agreement L E C) g
  have hu : (reduced L E C g).mat.val =
      (residue R).mapMatrix ((lattice L E C g).mat.val) :=
    congrArg (fun x ↦ x.mat.val) he
  rw [hu]
  change _ = (1 : Matrix _ _ _)
  rw [← map_one (residue R).mapMatrix]
  ext i j
  exact Ideal.Quotient.eq.mpr ((show maximalIdeal R ^ n ≤ maximalIdeal R from
    (Ideal.pow_le_pow_right hn).trans_eq (pow_one _)) (level_entry L E C hg i j))

theorem residual_of_one {g : B} (hg : lattice L E C g = 1) : reduced L E C g = 1 := by
  apply residual_of_level L E C (le_refl 1)
  rw [level,MonoidHom.comp_apply,hg,map_one]

end Whole
end BUFM.Reduction

end
end


-- Positive.PairAvoidance
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

open Transversal
variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F] {j : G →* GK F}
    [Fintype (Cells (parts (O := O) (coarse M H)))]

structure Lock (p : ℕ) [Fact p.Prime] (j : G →* GK F)
    (M : G →* Matrix ι ι R) (H : Subgroup G) (τ : G ≃* G) (η : G →* Rˣ)
    (O : Type u) [Fintype O] [DecidableEq O]
    [Fintype (Cells (parts (O := O) (coarse M H)))] where
  n : ℕ
  pos : 1 ≤ n
  reserve : Retained (parts (coarse M H)) (subgroupValues M τ η O H) n
  avoid : AlgebraicField F
  finite : FiniteDimensional F avoid
  normal : IsGalois F avoid
  kept : ∀ (K : Type u) [Field K] [NumberField K] [Algebra F K] (V : FieldView F K),
    V.subfield.fieldRange ⊓ avoid = ⊥ →
      Kept p j (coeff (truncate R n) (matrix O M τ η)) V

include L E in
theorem lock [Subsingleton O] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) [Fact p.Prime] (hj : IsOpenMap j)
    (hm : ∀ k, IsLocallyConstant (coeff (truncate R k) M))
    (hη : IsLocallyConstant η) (hτ : Continuous τ) :
    Nonempty (Lock p j M H τ η O) := by
  obtain ⟨n,hn,hd⟩ := choose_precision L E
  obtain ⟨A,ha,hg,hk⟩ := open_avoidance p hj (truncated_lc O n (hm n) hη hτ)
  exact ⟨⟨n,hn,hd,A,ha,hg,hk⟩⟩

end Whole
end BUFM.Reduction

end
end


-- Positive.PersistentPair
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] {V : FieldView F K} {j : G →* GK F} {β : GK K →* B}

omit [H.Normal] in
theorem restricted_image {A : Type*} [Monoid A] {r : G →* A}
    (hj : Function.Injective j) {w : GK K → G} (hw : ∀ y, j (w y) = V.emb y)
    (hr : ¬ (Set.range r).Finite) : ¬ (Set.range (r ∘ w)).Finite := by
  classical
  intro h
  haveI := V.finite
  let k : G → GK F ⧸ V.emb.range := fun g ↦ QuotientGroup.mk (j g)
  let f : G → Set.range k := Set.rangeFactorization k
  have hs : Function.Surjective f := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  obtain ⟨t,ht⟩ := hs.hasRightInverse
  apply hr
  refine (((Set.finite_range fun a ↦ r (t a)).prod h).image
    (fun x : A × A ↦ x.1 * x.2)).subset ?_
  rintro _ ⟨g,rfl⟩
  have he : k (t (f g)) = k g := congrArg Subtype.val (ht (f g))
  obtain ⟨y,hy⟩ := QuotientGroup.eq.mp he
  refine ⟨⟨r (t (f g)),r (w y)⟩,⟨Set.mem_range_self (f g),Set.mem_range_self y⟩,?_⟩
  change r _ * r _ = _
  rw [← map_mul]
  apply congrArg r
  apply hj
  rw [map_mul,hw,hy,mul_inv_cancel_left]

variable [IsNoetherianRing R]
include L in
theorem lattice_infinite (hj : Function.Injective j)
    (hb : ∀ y, C.sign (β y) = 1 ∧ j (C.part (β y)) = V.emb y) :
    ¬ (Set.range (fun y ↦ (lattice L E C (β y)).mat.val)).Finite := by
  intro h
  apply restricted_image (w := C.part ∘ β) hj (fun y ↦ (hb y).2)
    (infinite O τ η L.infinite)
  have hu : (matrix O M τ η) ∘ (C.part ∘ β) =
      fun y ↦ (lattice L E C (β y)).mat.val :=
    funext fun y ↦ (lattice_at L E C (hb y).1).symm
  rwa [hu]

end Whole
end BUFM.Reduction

end
end


-- Positive.SplitTags
section






set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

open Primes CompactSupport
variable {p : ℕ} [Fact p.Prime] {F K : Type u} [Field F] [Field K]
    [CharZero F] [CharZero K] [Algebra F K] {V : FieldView F K}
    {j : G →* GK F} {σ : GK K →* ℤˣ} {c : GK K} (S : SplitOver j τ V.emb σ c)

theorem split_joint (hH : H = (epsilon F p).ker.comap j) :
    Joint (cyclotomic K p) ((fineShape L η O).δ.comp (tag (reduced L E S.source)))
      (tag (reduced L E S.source)) := by
  intro x y he hd
  change (fineShape L η O).δ (reduced L E S.source x).tag =
    (fineShape L η O).δ (reduced L E S.source y).tag at hd
  rw [sign_of,sign_of] at hd
  have hs : σ x = σ y := Units.ext hd
  have hu : epsilon K p x = epsilon K p y := Units.ext he
  have hx : (S.part x)⁻¹ * S.part y ∈ H := by
    rw [hH,Subgroup.mem_comap,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,
      inv_mul_eq_one,S.value,S.value,V.cyclotomic,V.cyclotomic,map_mul,map_mul,hu,hs]
  have ha := MonoidHom.mem_ker.mp (label_kernel L E.kernel hx)
  rw [map_mul,map_inv,inv_mul_eq_one] at ha
  change (reduced L E S.source x).tag = (reduced L E S.source y).tag
  rw [tag_of,tag_of]
  exact Prod.ext ha hs

omit [CharZero F] [CharZero K] in
theorem split_real :
    (fineShape L η O).δ (tag (reduced L E S.source) c) = -1 := by
  change (fineShape L η O).δ (reduced L E S.source c).tag = -1
  rw [sign_of]
  exact congrArg Units.val S.negative

end Whole
end BUFM.Reduction

end
end


-- Positive.PairedFine
section







set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

open Primes CompactSupport Induction Transversal
variable {p : ℕ} [Fact p.Prime] {F A : Type u} [Field F] [Field A]
    [NumberField F] [NumberField A] [Algebra F A] {W : FieldView F A}
    {j : G →* GK F} {σ : GK A →* ℤˣ} {c : GK A}
    {T : Type u} {S : Set (Place A)} {X : Catalogue S T}

variable [Subsingleton O] (Z : SplitOver j τ W.emb σ (arch X))
    [Fintype (Cells (parts (O := O) (coarse M H)))] (D : Lock p j M H τ η O)

abbrev meets (L : RichDual M H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ (arch X)) (D : Lock p j M H τ η O) :=
  PrecisionHit M H τ η O Z.source (paired p (tag (reduced L E Z.source))) D.n

theorem point (hH : H = (epsilon F p).ker.comap j) 
    (hc : AdicPoints (lattice L E Z.source))
    (hr : ∀ v ∉ S, Unramified (lattice L E Z.source) v)
    (ho : ∀ i (x : X.oldGroup i), level L E Z.source D.n x.val = 1)
    (hs : ∀ i, σ (X.real.c i) = -1)
    (h₂ : p = 2 → ∀ g ∈ σ.ker, (p : ℤ_[p])^2 ∣ cyclotomic A p g - 1) :
    Ground X p (reduced L E Z.source) := by
  have hss : Z.source.sign (arch X) = -1 := Z.negative
  have ht : Z.source.part (arch X) = 1 := Z.real
  obtain ⟨_,hb,he,_⟩ := at_involution L E Z.source hss ht
  refine ⟨reduced_lc L E Z.source hc,fun v hv w hw g hg ↦
    residual_of_one L E Z.source (hr v hv w hw g hg),
    fun i x ↦ residual_of_level L E Z.source D.pos (ho i x),?_,
    (at_involution L E Z.source hss ht).2.2.2,
    split_joint L E Z hH,?_,fun _ _ ↦ (parts_equiv L.coarse_eq).symm,
    he.trans (congrArg Pattern.perm hb.symm),?_⟩
  · intro i
    rw [sign_of]
    exact congrArg Units.val (hs i)
  · intro hp
    exact signed_level ((X.real.lift X.real.arch).cyclo p) Z.negative
      (sign_of L E Z.source) (h₂ hp)
  rw [hb]
  intro i j hi hj
  obtain ⟨o,rfl⟩ := fixed hi
  obtain ⟨q,rfl⟩ := fixed hj
  rw [Subsingleton.elim o q]

omit [Subsingleton O] in
theorem meets_of_disjoint {K : Type u} [Field K] [NumberField K] [Algebra F K]
    {V : FieldView F K} {β : GK K →* GK A} (hH : H = (epsilon F p).ker.comap j)
    (hb : ∀ y, σ (β y) = 1 ∧ W.emb (β y) = V.emb y)
    (hd : V.subfield.fieldRange ⊓ D.avoid = ⊥) : meets L E Z D := by
  apply hit_pair L E Z.source (β := β) Z.faithful hH _ (D.kept K V hd)
  intro y
  have h := hb y
  refine ⟨h.1,(Z.pos h.1).trans h.2,?_⟩
  rw [← W.cyclotomic,h.2,V.cyclotomic]

end Whole
end BUFM.Reduction

end
end


-- Positive.LocalKernel
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)

open Avoidance
def Enclosed (P : IsolatingPrime U V) (N : OpenNormalSubgroup (GK F)) : Prop :=
  ∀ x ∈ N.toSubgroup, ∃ d ∈ P.H, P.χ d = 1 ∧ V.emb d = x

structure Small (P : IsolatingPrime U V) (T : Transversal e J)
    (j : G →* GK F) (O : Type u) [Fintype O] [DecidableEq O]
    (τ : G ≃* G) (η : G →* U.D.Dˣ) (k : ℕ) (N : OpenNormalSubgroup (GK F)) : Prop where
  encloses : Enclosed P N
  scalar : ∀ g, j g ∈ N.toSubgroup → η g = 1
  matrix : ∀ g, j g ∈ N.toSubgroup →
    coeff (truncate U.D.D k) (PairedModel.matrix O (P.model T) τ η) g = 1

theorem small [TopologicalSpace G] [IsTopologicalGroup G] (O : Type u)
    [Fintype O] [DecidableEq O] (hj : Topology.IsOpenEmbedding j)
    (he : IsOpenMap e) (ht : Continuous τ) (hη : IsLocallyConstant η) (k : ℕ) :
    ∃ N, Small P T j O τ η k N := by
  haveI := compact_galois (K := F)
  haveI : TotallyDisconnectedSpace (GK F) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  let f := coeff (truncate U.D.D k) (PairedModel.matrix O (P.model T) τ η)
  have hf : IsLocallyConstant f := truncated_lc O k (P.model_lc T he k) hη ht
  have ha : IsOpen (V.emb '' ((P.H : Set _) ∩ {d | P.χ d = 1})) :=
    V.open_embedding.isOpenMap _ (P.opened.inter (P.lc.isOpen_fiber 1))
  have hb : IsOpen (j '' ({g | η g = 1} ∩ {g | f g = 1})) :=
    hj.isOpenMap _ ((hη.isOpen_fiber 1).inter (hf.isOpen_fiber 1))
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    (ha.inter hb) ⟨⟨1,⟨P.H.one_mem,map_one _⟩,map_one _⟩,
      ⟨1,⟨map_one _,map_one _⟩,map_one _⟩⟩
  have hn (g : G) (hg : j g ∈ N.toSubgroup) : η g = 1 ∧ f g = 1 := by
    obtain ⟨x,hx,heq⟩ := (hN hg).2
    rwa [← hj.injective heq]
  refine ⟨N,?_,fun g h ↦ (hn g h).1,fun g h ↦ (hn g h).2⟩
  intro x hx
  obtain ⟨d,⟨hd,hu⟩,heq⟩ := (hN hx).1
  exact ⟨d,hd,hu,heq⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.LocalCosets
section


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

include hj hf hN in
omit [NumberField F] [Fintype J] [DecidableEq J] in
theorem local_shift (hg : j g ∈ N.toSubgroup) (i : J) :
    T.shift g i = i ∧ T.jump g i ∈ P.H ∧ P.χ (T.jump g i) = 1 ∧
      V.emb (T.jump g i) = (j (T.rep i))⁻¹ * j g * j (T.rep i) := by
  have he : (j (T.rep i))⁻¹ * j g * j (T.rep i) ∈ N.toSubgroup := by
    simpa only [inv_inv] using
      (inferInstance : N.toSubgroup.Normal).conj_mem _ hg (j (T.rep i))⁻¹
  obtain ⟨d,hd,hu,hv⟩ := hN _ he
  have ht : T.rep i * e d = g * T.rep i := by
    apply hj
    rw [map_mul,hf,hv,← mul_assoc,mul_inv_cancel_left,map_mul]
  have h : T.shift g i = i ∧ T.jump g i = d := T.unique ht
  rw [h.2]
  exact ⟨h.1,hd,hu,hv⟩

omit [NumberField F] in
theorem decomp_conj {t : GK F} (ht : t ∈ decomp w) (s : GK F) :
    s⁻¹*t*s ∈ decomp (w.comap (ringAt s)) := by
  intro a
  change applyInt s (applyInt (s⁻¹*t*s) a) ∈ w ↔ applyInt s a ∈ w
  rw [← apply_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,apply_mul]
  exact ht _

abbrev at_coset (V : FieldView F U.K) (j : G →* GK F) (T : Transversal e J)
    (w : RootIdeal F) (i : J) := V.transfer (w.comap (ringAt (j (T.rep i))))

include hj hf hN in
omit [NumberField F] [Fintype J] [DecidableEq J] in
theorem local_action (hg : j g ∈ N.toSubgroup) (hd : j g ∈ decomp w) (i : J) :
    T.jump g i ∈ localPart (at_coset V j T w i) P.H := by
  obtain ⟨_,ha,_,hb⟩ := P.local_shift T hj hf hN hg i
  exact ⟨V.stabilizes.mp (hb.symm ▸ decomp_conj hd _),ha⟩

include hj hf hN in
omit [NumberField F] [Fintype J] [DecidableEq J] in
theorem local_inertia (hg : j g ∈ N.toSubgroup) (hi : InertiaAt w (j g)) (i : J) :
    InertiaAt (at_coset V j T w i) (T.jump g i) := by
  apply V.inert.mp
  rw [(P.local_shift T hj hf hN hg i).2.2.2]
  exact move_inertia (s := j (T.rep i)) (fun _ ↦ Iff.rfl) hi

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.HalfAway
section


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

omit [NumberField F] [Fintype J] [DecidableEq J] [Fact p.Prime] in
theorem coset_prime (hw : Above w x) (j : G →* GK F) (V : FieldView F U.K) (i : J) :
    ∃ y, Above (at_coset V j T w i) y ∧ ((p : OK U.K) ∈ y.val ↔ (p : OK F) ∈ x.val) := by
  have ha := moved_above hw (j (T.rep i))
  obtain ⟨y,hy⟩ := V.transfer_above ha
  refine ⟨y,hy,?_⟩
  rw [above_nat hy p,above_nat ha p,← map_natCast V.integers p,V.transfer_iff]

include hj hf hN in
omit [NumberField F] [Fintype J] [DecidableEq J] in
theorem twist_local (hg : j g ∈ N.toSubgroup) (i : J) :
    P.twist (T.jump g i) = (U.r (T.jump g i)).val := by
  change (P.χ _).val • (U.r _).val = _
  rw [(P.local_shift T hj hf hN hg i).2.2.1,Units.val_one,one_smul]

include hj hf hN in
omit [NumberField F] in
theorem model_away (hw : Above w x) (hx : (p : OK F) ∉ x.val)
    (hg : j g ∈ N.toSubgroup) (hi : InertiaAt w (j g)) : P.model T g = 1 := by
  rw [← map_one (P.model T)]
  ext ⟨i,a⟩ ⟨k,b⟩
  obtain ⟨y,hy,hy'⟩ := coset_prime T hw j V k
  have hc : U.r (T.jump g k) = 1 := P.away y (mt hy'.mp hx) _ hy _
    (P.local_shift T hj hf hN hg k).2.1 (P.local_inertia T hj hf hN hg hi k)
  unfold model
  rw [induced_apply,induced_apply,(T.id_at k).1,(T.id_at k).2,
    (P.local_shift T hj hf hN hg k).1,P.twist_local T hj hf hN hg k,hc,map_one,Units.val_one]

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.LocalMotion
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

abbrev localSlice (j : G →* GK F) (N : OpenNormalSubgroup (GK F)) (w : RootIdeal F) :=
  (localPart w N.toSubgroup).comap j

abbrev inertSlice (j : G →* GK F) (w : RootIdeal F) := (inertia w).comap j

omit [NumberField F] in
theorem motion {s : G} (hs : s ∈ inertSlice j w) :
    Compatible (localSlice j N w) (inertSlice j w) s := by
  intro g hg
  have hi : j s ∈ inertia w := hs
  have hd : j s ∈ decomp w := inertia_le w hi
  have ha : j g ∈ decomp w := hg.1
  have hn : j g ∈ N.toSubgroup := hg.2
  constructor
  · rw [localSlice,Subgroup.mem_comap,map_mul,map_mul,map_inv]
    refine ⟨(decomp w).mul_mem ((decomp w).mul_mem ((decomp w).inv_mem hd) ha) hd,?_⟩
    simpa only [inv_inv] using (inferInstance : N.toSubgroup.Normal).conj_mem _ hn (j s)⁻¹
  rw [inertSlice,Subgroup.mem_comap,map_mul,map_mul,map_mul,map_inv,map_inv]
  have hc : InertiaAt w (j g * j s * (j g)⁻¹) := by
    have hh := move_inertia (l := w) (s := (j g)⁻¹) ((decomp w).inv_mem ha)
      (g := j s) hi
    rwa [inv_inv] at hh
  rw [mul_assoc,mul_assoc]
  exact (inertia w).mul_mem ((inertia w).inv_mem hi) (by rw [← mul_assoc];exact hc)

omit [NumberField F] in
theorem all_motions {H : Subgroup G} (hH : H = (epsilon F p).ker.comap j)
    (h : ∀ g : G, ∃ s ∈ inertSlice j w, epsilon F p (j s) = epsilon F p (j g)) :
    ∀ g : G, ∃ s, Compatible (localSlice j N w) (inertSlice j w) s ∧ g*s⁻¹ ∈ H := by
  intro g
  obtain ⟨s,hs,he⟩ := h g
  refine ⟨s,motion hs,?_⟩
  rw [hH,Subgroup.mem_comap,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,he,mul_inv_cancel]

omit [NumberField F] [Fintype J] [DecidableEq J] in
include hj hf hN in
theorem stationary : T.FixedOn (localSlice j N w) :=
  fun _ hg i ↦ (P.local_shift T hj hf hN hg.2 i).1

end IsolatingPrime
end BUFM.PositiveBG

end
end
