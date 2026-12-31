import CoreBatch00485
import CoreBatch00442
import BUFM.UniversalVariables
import CoreBatch00112
import CoreBatch00325


-- BUFM.RecordedAnchor
section



/-! # Trace and anchor coordinates at a recorded initial point -/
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
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

variable (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    {Ξ : Type u} {label : ι → Ξ} {α : Λ →+* D₁}

include z

omit [IsHausdorff (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] in
theorem Recorded.anchor (Hfull : ∀ x y, Q x y) (M : WeightMap W) (x : ι × ι) :
    u (read M (Patch.RawRing.frame x)) = 0 := by
  have hf : u (W.incl ((D.M.raw.Y i).mat.val x.1 x.2)) =
      (1 : Matrix ι ι Λ) x.1 x.2 := by
    have he := z.recorded (.inr (.inl (i,x.1,x.2)))
    have hv : e.π (D.M.raw.Y i).tag x.2 = x.2 := by
      rw [D.M.raw.tag,_root_.map_one]; rfl
    have ht : Q x.1 (e.π (D.M.raw.Y i).tag x.2) := by
      rw [hv]
      exact Hfull x.1 x.2
    rw [← D.M.raw.frame i x.1 x.2 ht]
    change (Y₁ i).mat.val x.1 x.2 = _ at he
    rw [z.equations.anchor,Point.mat_one,Units.val_one] at he
    exact he.symm
  rw [(read_coords M).frame,frameValue,_root_.map_sub,hf]
  simp only [Matrix.one_apply,apply_ite u,_root_.map_one,_root_.map_zero,sub_self]

include h in
theorem Recorded.trace (M : WeightMap W) (g : D.Even) :
    u (read M (Patch.RawRing.symbol g)) = (t₁ g.val).mat.val.trace := by
  rw [(read_coords M).trace,AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (z.matrix h g.val)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RecordedOpen
section



/-! # Testing the comparison open directly on matrices at the initial point -/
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
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

variable (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    {Ξ : Type u} {label : ι → Ξ} {α : Λ →+* D₁}

include z
omit [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ] in
theorem Recorded.separated (hw : X.distinctWeights (FullSpace.prescribed S₀ r B₀)) :
    W.separated (RingHom.ker u) := by
  rw [z.weights] at hw
  intro k x y hn
  refine Classical.byContradiction fun h' ↦ hn (hw k ?_)
  funext t
  have ht : W.weight ⟨k,x,t⟩ - W.weight ⟨k,y,t⟩ ∈ RingHom.ker u :=
    Classical.byContradiction fun hh ↦ h' ⟨t,hh⟩
  rw [RingHom.mem_ker,_root_.map_sub] at ht
  exact sub_eq_zero.mp ht

include h

theorem Recorded.disc [Fintype (Polar.Cells Q)] [IsDomain Λ]
    (hd : ∀ k : N.J, Discriminant.value (t₁ (N.words.m.frob k)).mat.val ≠ 0) :
    u W.disc ≠ 0 := by
  rw [Projection.disc,_root_.map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  rw [Discriminant.base_change,z.matrix h]
  exact hd k

theorem Recorded.minor [Fintype (Polar.Cells Q)] (ys : Polar.Cells Q → N.words.B.U) :
    u (basisDet Q (W.ambientMatrix ∘ ys)) =
      basisDet Q (fun a ↦ (t₁ (ys a)).mat.val) := by
  rw [basisDet,basisDet,RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦
    congrArg (fun H ↦ H i.val.1 i.val.2) (z.matrix h (ys j)))

theorem Recorded.close [Fintype (Polar.Cells Q)] (ys : Polar.Cells Q → N.words.B.U)
    (hy : ∀ a, N.base.q (N.run.v (ys a)) = 1)
    (hd : basisDet Q (fun a ↦ (t₁ (ys a)).mat.val) ≠ 0)
    (hc : ∀ (k : X.t) (x : L.oldGroup k) (j b : ι), ∃ a ∈ maximalIdeal Λ,
      ((r k x).val - 1) j b = basisDet Q (fun t ↦ (t₁ (ys t)).mat.val) ^ 8 * a) :
    W.CloseAtP u := by
  refine ⟨ys,hy,by rw [z.minor h]; exact hd,?_⟩
  intro k x j b
  have hm : u.mapMatrix (W.mat k x) = (r k x).val := z.at_local h k x
  rw [hm,z.minor h]
  exact hc _ _ _ _

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClosedWeights
section



/-! # Specialization at the closed point of the weight and marking base -/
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
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

variable (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    {Ξ : Type u} {label : ι → Ξ} {α : Λ →+* D₁}

include z

omit [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ] in
theorem Recorded.mark (k : N.J) (l : Fin (Fintype.card ι)) :
    u (W.markValue k l) = (g₀ k).coeff l := by
  rw [markValue,← D.M.raw.mark]
  exact (z.recorded (.inr (.inr (k,l)))).symm

theorem Recorded.closed (M : WeightMap W) (h₀ : maximalIdeal O ≤ RingHom.ker (u.comp W.base))
    (hg : ∀ k, g₀ k = 0) (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1) :
    maximalIdeal (N.WeightAlgebra X) ≤ RingHom.ker (u.comp M.hom) := by
  let c := MvPowerSeries.constantCoeff (N.Parameters X) O
  have he : u.comp M.hom = (u.comp W.base).comp c := by
    apply variables_ext
    · change (u.comp M.hom).comp (weightC N X) =
        ((u.comp W.base).comp c).comp (weightC N X)
      rw [RingHom.comp_assoc,M.coeff,RingHom.comp_assoc]
      apply RingHom.ext
      intro x
      simp [c,weightC]
    intro i
    have hzero : c (MvPowerSeries.X i) = 0 := MvPowerSeries.constantCoeff_X _
    rw [RingHom.comp_apply,RingHom.comp_apply,hzero,_root_.map_zero]
    rcases i with i|⟨k,l⟩
    · have hh : u (M.hom (wVar N X i)) = 1 := by
        rw [M.weight]
        exact (congrFun z.weights i).symm.trans (hw i)
      simpa only [wVar,_root_.map_add,_root_.map_one,add_eq_left] using hh
    · change u (M.hom (mVar N X k l)) = 0
      rw [M.mark,z.mark,hg,Polynomial.coeff_zero]
  rw [he]
  intro x hx
  exact h₀ (show c x ∈ maximalIdeal O from fun h ↦ hx (MvPowerSeries.isUnit_iff_constantCoeff.mpr h))

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TerminalBlocks
section





/-! # Matrix block conditions from the same minor as the coarse specialization -/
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
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

variable (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    {Ξ : Type u} {label : ι → Ξ} {α : Λ →+* D₁}


include z h
theorem Recorded.column (hl : ∀ i j, label i = label j ↔ P₁ i j)
    (g : D.Even) (x y w : ι) (hx : W.evalRep (α.comp u) g x y ≠ 0)
    (hw : W.evalRep (α.comp u) g w y ≠ 0) : label w = label x := by
  have hi (a : ι) (ha : W.evalRep (α.comp u) g a y ≠ 0) :
      label a = label (e₁.π (t₁ g.val).tag y) := by
    apply (hl _ _).mpr
    apply (t₁ g.val).ok
    intro hz
    rw [z.eval h] at ha
    exact ha ((congrArg α hz).trans (_root_.map_zero α))
  exact (hi w hw).trans (hi x hx).symm

set_option maxHeartbeats 2600000 in
theorem Recorded.units [Fintype (Polar.Cells P₁)] (ha : Function.Injective α)
    (ys : Polar.Cells P₁ → N.words.B.U) (hy : ∀ a, N.base.q (N.run.v (ys a)) = 1)
    (hd : basisDet P₁ (fun a ↦ (t₁ (ys a)).mat.val) ≠ 0) {x y : ι} (hp : P₁ x y) :
    stdBasisMatrix x y 1 ∈ matrixSpan (W.evalRep (α.comp u)) := by
  have ht (a) : (D.M.raw.t (ys a)).tag = 1 := by
    have hq : N.V.q (N.run.v (ys a)) = 1 := hy a
    rw [D.tag_formula,hq,_root_.map_one]
  apply Polar.block_units (a := α) (fun a ↦ (t₁ (ys a)).mat.val)
    (W.evalRep (α.comp u)) _ _ _ hp
  · intro a v w hnot
    by_contra hn
    have hu := (t₁ (ys a)).ok v w hn
    have hh : (t₁ (ys a)).tag = 1 :=
      (z.near.2.1 _).symm.trans ((D.tags _).symm.trans (ht a))
    rw [hh,_root_.map_one] at hu
    exact hnot hu
  · intro a
    exact ⟨D.pos (ys a) (ht a),(z.eval h α (D.pos (ys a) (ht a))).symm⟩
  exact fun he ↦ hd (ha (he.trans (_root_.map_zero α).symm))

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TerminalEvaluation
section



/-! # Specialization on the last representation using the coarse block determinant -/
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
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

variable (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    {Ξ : Type u} {label : ι → Ξ} {α : Λ →+* D₁}

include z h

theorem Recorded.last [Fintype (Polar.Cells P₁)] (M : WeightMap W)
    (h₀ : maximalIdeal O ≤ RingHom.ker (u.comp W.base))
    (hg : ∀ k, g₀ k = 0) (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (ha : Function.Injective α) (hl : ∀ i j, label i = label j ↔ P₁ i j)
    (ys : Polar.Cells P₁ → N.words.B.U) (hy : ∀ a, N.base.q (N.run.v (ys a)) = 1)
    (hd : basisDet P₁ (fun a ↦ (t₁ (ys a)).mat.val) ≠ 0) :
    LastBlock M (α.comp u) label := by
  refine ⟨?_,fun x y hx ↦ z.units h ha ys hy hd ((hl x y).mp hx),z.column h hl⟩
  intro x hx
  exact (congrArg α (RingHom.mem_ker.mp (z.closed M h₀ hg hw hx))).trans (_root_.map_zero α)

theorem Recorded.finite [Finite Z] (ha : Function.Injective α)
    (hf : (Set.range (W.evalRep (α.comp u))).Finite) :
    (Set.range t₁).Finite := by
  have hi : Function.Injective (α.mapMatrix : Matrix ι ι Λ →+* Matrix ι ι D₁) := by
    intro x y hh
    exact Matrix.ext fun i j ↦ ha (congrArg (fun M ↦ M i j) hh)
  refine tagged_finite t₁ hi hf ?_
  intro g hg
  have htag : (D.M.raw.t g).tag = 1 :=
    (D.tags g).trans ((z.near.2.1 g).trans hg)
  exact ⟨D.pos g htag,z.eval h α (D.pos g htag)⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
