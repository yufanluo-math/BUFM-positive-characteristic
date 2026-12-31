import CoreBatch00117
import CoreBatch00263
import BUFM.MinorPower
import BUFM.PositivePlan
import BUFM.FormalEndpoints
import CoreBatch00264
import CoreBatch00106


-- BUFM.CoarseRoute
section






/-! # The coarse path, without any uniqueness assertion off the spanning locus -/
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
variable {O Λ : Type u} [CommRing O] {X : FullSpace L p b ι O}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {i : T}
    [Fintype J] [DecidableEq J] {D : X.Division Q J}
    [Fintype (Polar.Cells Q)] [Finite Z]
namespace Marking

open Incidence Path
variable [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ} {r₀ : ℕ} {V : D.Chart Λ r₀}
    {Y : Division.Data V} [IsNoetherianRing (D.Ring V)]
    [IsNoetherianRing (MvPowerSeries N.coords (D.Ring V))]
    {M : Presentation N.words.B.w e (Polar.induced (D.base V) ω) N.run.seq.kernels N.words.m i}
    {q : MvPowerSeries N.coords (D.Ring V) →+* Λ}
    {E : N.Compatible (LocalDatum.old Y e (Polar.induced (D.base V) ω))}
local notation "𝔸" => MvPowerSeries N.coords (D.Ring V)
local notation "j₀" => MvPowerSeries.C N.coords (D.Ring V)


open IsDiscreteValuationRing

def NearBlock (N : Marking L p ρ C hS A) [IsNoetherianRing (MvPowerSeries N.coords (D.Ring V))]
    (U : X.Frames Λ)
    (M : Presentation N.words.B.w e (Polar.induced (D.base V) ω) N.run.seq.kernels N.words.m i)
    (q : MvPowerSeries N.coords (D.Ring V) →+* Λ) : Prop :=
  ∃ ys : Polar.Cells Q → N.words.B.U, (∀ z, N.base.q (N.run.v (ys z)) = 1) ∧
    q (M.raw.basisElement ys) ≠ 0 ∧
    ∀ (k : D.mov) (x : L.oldGroup k.val) (a b : ι), ∃ t ∈ maximalIdeal Λ,
      ((q.comp (MvPowerSeries.C N.coords (D.Ring V))).mapMatrix
        (Division.action V U k x).val - 1) a b = q (M.raw.basisElement ys) ^ 8 * t

set_option maxHeartbeats 1750000 in
theorem NearBlock.route (h : N.NearBlock U M q) (hi : M.ideal ≤ RingHom.ker q)
    (hM : M.AtResidual (LocalDatum.old Y e (Polar.induced (D.base V) ω)).values
      (E.bar.comp N.run.v))
    (W₀ : Primes.Ground L p ρ) (ht : Function.Surjective (tag ρ))
    (hH : N.G.dual.OnUnits) (hs : BlockSides e (Polar.induced (D.base V) ω) s)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p) :
    ∃ J₀ ∈ M.ideal.minimalPrimes, J₀ ≤ RingHom.ker q ∧
      ∃ f : 𝔸 →+* Λ, M.ideal ≤ RingHom.ker f ∧
        (f.comp j₀).comp (D.base V) = (q.comp j₀).comp (D.base V) ∧
        (∀ k j, Division.push V (f.comp j₀) k j = 1) ∧
        ∀ I : Ideal 𝔸, I.IsPrime → M.ideal ≤ I → I ≤ RingHom.ker f → J₀ ≤ I := by
  obtain ⟨hc,_,_,hloc,_⟩ := V.geometry (T × Polar.Cells Q) DP CA
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  haveI := hloc.2.1
  haveI := Division.characteristic V
  obtain ⟨plan⟩ := positive_plan E W₀ hH ht hs
  obtain ⟨ys,hy,hv,hc₀⟩ := h
  obtain ⟨ϖ,hp⟩ := exists_irreducible Λ
  haveI : IsAdicComplete (Path.ideal ϖ) Λ := by
    rw [Path.ideal,← hp.maximalIdeal_eq]
    infer_instance
  obtain ⟨a₁,v,hv'⟩ := eq_unit_mul_pow_irreducible hv hp
  obtain ⟨t,⟨b⟩,hb,_,ht⟩ := Division.contract V CA (U := U) (f := q.comp j₀)
    (m := a₁*4+1+a₁*4) (ϖ := ϖ) (by omega) (fun k x ↦ minor_power hp hv' (hc₀ k x))
  let x := Formal.spot hi (RingHom.ker_isPrime q)
  obtain ⟨f,hf,he,hmove,huniq⟩ := E.direct_route W₀ CA norm plan hloc
    (Division.dimension_eq DP CA V) hM (Formal.identity x) hy hp (Nat.lt_succ_self _) hi hv' b
  obtain ⟨J₀,hJ,hle,hu⟩ := Formal.endpoints hi hf hmove huniq
  exact ⟨J₀,hJ,hle,f,hf,by rw [he,hb],by rw [he]; exact ht,hu⟩

end Marking
end BUFM.Primes

end
end


-- BUFM.TriangleProduct
section



/-! # Ordinary factors over the residual coefficient field -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [Field A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


theorem field_chart [Finite A] [CharP A p] (D : X.Division Q J)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) :
    Nonempty (D.Chart A 0) := by
  haveI : Finite (ResidueField A) := Finite.of_surjective _ residue_surjective
  have hc : Coefficient p A := ⟨inferInstance,field_complete _,inferInstance,
    charP_of_injective_ringHom (residue A).injective p⟩
  have hn : NormalLocal A := ⟨inferInstance,inferInstance,inferInstance⟩
  exact Family.product DP CA hc hn
    (by rw [Nat.cast_zero]; exact Order.krullDim_eq_zero_of_unique) _ _

end Division
end FullSpace
end BUFM.Primes.Catalogue
end

noncomputable section
namespace BUFM.Primes.Marking
open Polar
universe u
variable {ι Z A B : Type u} [Group Z] [CommRing A] [CommRing B] {Q : ι → ι → Prop}
    {e : Symmetry Q Z} {s : ι → ℤ} {μ : Z →* Aˣ}

theorem BlockSides.push (h : BlockSides e μ s) (f : A →+* B) :
    BlockSides e (Polar.induced f μ) s := by
  refine ⟨h.constant,h.action,h.middle,fun i hi x ↦ ?_⟩
  rw [Polar.induced,MonoidHom.comp_apply,h.char i hi,map_one]

end BUFM.Primes.Marking

end
end


-- Positive.SliceTriangleProduct
section



/-! # Ordinary factors over the residual coefficient field -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [Field A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


theorem field_chart [Finite A] [CharP A p] (D : X.Slice Q)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) :
    Nonempty (D.Chart A 0) := by
  haveI : Finite (ResidueField A) := Finite.of_surjective _ residue_surjective
  have hc : Coefficient p A := ⟨inferInstance,field_complete _,inferInstance,
    charP_of_injective_ringHom (residue A).injective p⟩
  have hn : NormalLocal A := ⟨inferInstance,inferInstance,inferInstance⟩
  exact Sparse.Family.product DP CA hc hn
    (by rw [Nat.cast_zero]; exact Order.krullDim_eq_zero_of_unique) _ _

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.RankedHalves
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.FlagSum
open Matrix Pattern
universe u v
variable {ι : Type u} {R : Type v} [CommRing R] {P : ι → ι → Prop}
set_option maxHeartbeats 850000

variable [Fintype ι] [DecidableEq ι]
open Flags Ordinary

theorem ranked (l : ι → Bool) (b : Bool) (a : ι) (ha : l a = b)
    (d : ι → ℕ) (hd : d a = 0) :
    ∃ o : Index ι, (o a).val = 0 ∧
      (∀ i j, l i ≠ b → l j = b → o j < o i) ∧
      (∀ i j, l i = l j → d i < d j → o i < o j) := by
  let z := Finset.univ.sup d
  let w := fun i ↦ if i = a then 0 else if l i = b then d i + 1 else z + d i + 2
  obtain ⟨o,ho⟩ := Flags.ordered w
  have h (i) (hi : i ≠ a) : o a < o i := by
    apply ho
    simp [w,hi]
    split <;> omega
  refine ⟨o,?_,?_,?_⟩
  · have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
    obtain ⟨i,hi⟩ := o.surjective ⟨0,hp⟩
    obtain rfl : i = a := by
      by_contra hn
      have he := h i hn
      rw [hi] at he
      exact Nat.not_lt_zero _ he
    exact congrArg Fin.val hi
  · intro i j hi hj
    have hi' : i ≠ a := fun he ↦ hi (he ▸ ha)
    have he : d j ≤ z := Finset.le_sup (f := d) (Finset.mem_univ j)
    apply ho
    simp only [w,if_neg hi',if_neg hi,if_pos hj]
    split <;> omega
  intro i j he hu
  have hj : j ≠ a := by rintro rfl; omega
  by_cases hi : i = a
  · rw [hi]; exact h j hj
  apply ho
  simp only [w,if_neg hi,if_neg hj,he]
  split <;> omega
end BUFM.Reduction.FlagSum

end
end
