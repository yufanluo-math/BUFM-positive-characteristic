import OddHodgeSpecialization

/-! # Stable flags and the subobject criterion at split coefficient primes -/


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient
open Matrix Module IsLocalRing Reduction
open Dwork.Hecke Dwork.Fermat Dwork.Matching BUFM.Periods BUFM.Jacquet Primes
open scoped Classical
universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedSectionVars false
variable {E : Type u} [Field E] {G : Type u} [Group G] {n q p : ℕ} [Fact p.Prime]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι E} {D : Dwork.Numbers}
    {K : Type u} [Field K] [NumberField K] {V : Curves.Valuation.{u} p}
namespace FlagCriterion

theorem union_eq (E : Type u) [Field E] (A B : Finset (Fin n)) :
    coordinate E (A ∪ B) = coordinate E A ⊔ coordinate E B := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (sup_le (coordinate_le E Finset.subset_union_left) (coordinate_le E Finset.subset_union_right))
  rintro _ ⟨⟨i,hi⟩,rfl⟩
  rcases Finset.mem_union.mp hi with h|h
  · apply (le_sup_left : coordinate E A ≤ coordinate E A ⊔ coordinate E B)
    exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
  apply (le_sup_right : coordinate E B ≤ coordinate E A ⊔ coordinate E B)
  exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

theorem inter_dim (E : Type u) [Field E] (A B : Finset (Fin n)) :
    finrank E (coordinate E A ⊓ coordinate E B : Submodule E _) = (A ∩ B).card := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (coordinate E A) (coordinate E B)
  rw [← union_eq,dimension,dimension,dimension,← Finset.card_union_add_card_inter A B] at he
  exact Nat.add_left_cancel he

def suffix (E : Type u) [Field E] (n : ℕ) : Filtration E n where
  D b := coordinate E (indices n b)ᶜ
  mono := by
    intro a b hab
    apply coordinate_le
    intro i hi
    exact Finset.mem_compl.mpr fun h ↦
      Finset.mem_compl.mp hi (in_indices.mpr ((in_indices.mp h).trans_le hab))
  dim b := by
    rw [dimension,Finset.card_compl,Fintype.card_fin]
    by_cases h : b ≤ n
    · rw [length_indices h]
    have hn : indices n b = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ in_indices.mpr (by omega)
    rw [hn,Finset.card_univ,Fintype.card_fin]
    omega

end FlagCriterion
end BUFM.PositiveBG.AtCoefficient
end




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient
open Matrix Module IsLocalRing Reduction
open Dwork.Hecke Dwork.Fermat Dwork.Matching BUFM.Periods BUFM.Jacquet Primes
open scoped Classical
universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedSectionVars false
variable {E : Type u} [Field E] {G : Type u} [Group G] {n q p : ℕ} [Fact p.Prime]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι E} {D : Dwork.Numbers}
    {K : Type u} [Field K] [NumberField K] {V : Curves.Valuation.{u} p}
namespace FlagCriterion

theorem suffix_hodge (E : Type u) [Field E] (A : Finset (Fin n)) :
    (suffix E n).hodge A = ∑ i ∈ A, i.val := by
  have hd (b : ℕ) : (suffix E n).depth A (b+1) =
      ∑ i ∈ A, if b < i.val then 1 else 0 := by
    rw [Filtration.depth,suffix,inter_dim,← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_inter,Finset.mem_compl,in_indices,Finset.mem_filter]
    exact and_congr_right fun _ ↦ by omega
  unfold Filtration.hodge
  simp_rw [hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_boole,show ((Finset.range n).filter (fun b ↦ b < i.val)) =
      Finset.range i.val from ?_,Finset.card_range,Nat.cast_id]
  ext b
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem total_suffix (S : Type u) [Fintype S] {ν : Slope E q} {a : ℕ → E}
    (ha : Split n ν a) (A : Finset (Fin n)) :
    total (fun _ : S ↦ suffix E n) A = expected S ν a A := by
  simp only [Periods.total,suffix_hodge,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,expected,newton,
    Nat.cast_sum]
  apply congrArg ((Fintype.card S : ℚ) * ·)
  exact Finset.sum_congr rfl fun i _ ↦ (ha i.val i.isLt).2.symm

end FlagCriterion
end BUFM.PositiveBG.AtCoefficient
end




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient
open Matrix Module IsLocalRing Reduction
open Dwork.Hecke Dwork.Fermat Dwork.Matching BUFM.Periods BUFM.Jacquet Primes
open scoped Classical
universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedSectionVars false
variable {E : Type u} [Field E] {G : Type u} [Group G] {n q p : ℕ} [Fact p.Prime]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι E} {D : Dwork.Numbers}
    {K : Type u} [Field K] [NumberField K] {V : Curves.Valuation.{u} p}
namespace FlagCriterion

/-- The subobject data requested by CrystallineComparison can be
realized on a split filtered space once a stable full flag exists.
Only ranks, inclusions and stability are part of these data. -/
theorem comparison {ν : Slope E q} {a : ℕ → E}
    (ha : Split (Fintype.card ι) ν a) (U : FullFlag T) :
    Nonempty (CrystallineComparison (fun _ : PUnit.{u+1} ↦ suffix E (Fintype.card ι)) ν a T) := by
  refine ⟨{ weak := fun A ↦ (total_suffix _ ha A).le
            sub := fun A _ ↦ U.V A.card
            rank := fun A _ ↦ U.rank _ ((Finset.card_le_univ A).trans (Fintype.card_fin _).le)
            mono := fun _ _ B _ h ↦ U.mono _ _ (Finset.card_le_card h)
              ((Finset.card_le_univ B).trans (Fintype.card_fin _).le)
            u := fun _ ↦ 1
            stable := ?_ }⟩
  intro A h g x hx
  rw [Units.val_one,one_smul]
  exact U.stable _ ((Finset.card_le_univ A).trans (Fintype.card_fin _).le) g x hx

theorem certificate (e : ι ≃ Dwork.Index D.r) (ν : Slope E p)
    (κ : ℤ_[p] →+* E) (hκ : Function.Injective κ)
    {ξ : E} (hξ : IsPrimitiveRoot ξ D.m) (U : FullFlag T) :
    Nonempty (FermatCrystal p e T) := by
  let α := fun i ↦ (p:E) ^ hodgeAt (filtrationIndex (1:(ZMod D.m)ˣ)) (labels D e) i
  have hc : ∀ i, α i ≠ 0 := fun _ ↦ zpow_ne_zero _ ν.residue
  have hk : ∀ i, ν.val (α i) =
      hodgeAt (filtrationIndex (1:(ZMod D.m)ˣ)) (labels D e) i := fun _ ↦ slope_zpow ν _
  refine ⟨{ L := E, S := PUnit.{u+1}, base := PUnit.unit, κ := κ, inj := hκ
            f := fun _ ↦ RingHom.id _, over := fun _ _ ↦ rfl
            ζ := ξ, ξ := ξ, hz := hξ, hx := hξ
            χ := fun _ ↦ filtrationIndex 1
            indices := ?_
            q := p, ν := ν, α := α, nonzero := hc, lines := hk
            crystal := ?_ }⟩
  · intro s
    letI : Fact (1 < D.m) := ⟨lt_trans (by decide : 1 < 2) (CharacterPair.oddDegree D)⟩
    rw [filtrationIndex_twice,Units.val_one,ZMod.val_one,pow_one]
    rfl
  intro d hd
  exact ⟨_,comparison (ordered_slopes (hd PUnit.unit) hc hk) U⟩

end FlagCriterion
end BUFM.PositiveBG.AtCoefficient
end




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient
open Matrix Module IsLocalRing Reduction
open Dwork.Hecke Dwork.Fermat Dwork.Matching BUFM.Periods BUFM.Jacquet Primes
open scoped Classical
universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedSectionVars false
variable {E : Type u} [Field E] {G : Type u} [Group G] {n q p : ℕ} [Fact p.Prime]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι E} {D : Dwork.Numbers}
    {K : Type u} [Field K] [NumberField K] {V : Curves.Valuation.{u} p}
namespace FlagCriterion

open SinglePlace.Potential
section
variable {J : Type u} [Fintype J] [LinearOrder J] {r : G →* GL J E}

theorem flag (h : ByLines r) : Nonempty (FullFlag r) := by
  obtain ⟨U,h₀,_,hu,hc⟩ := h
  refine ⟨⟨U,?_,?_,hu⟩⟩
  · intro i hi
    induction i with
    | zero => rw [h₀,finrank_bot]
    | succ i ih =>
      obtain ⟨hs,hr⟩ := hc i hi
      have he := ((U i).submoduleOf (U (i+1))).finrank_quotient_add_finrank
      rw [hr,(Submodule.submoduleOfEquivOfLe hs).finrank_eq,ih (Nat.le_of_succ_le hi)] at he
      omega
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ h =>
    exact (h (Nat.le_of_succ_le hj)).trans (hc j hj).1

theorem crystal_iff (e : J ≃ Dwork.Index D.r) (ν : Slope E p)
    (κ : ℤ_[p] →+* E) (hκ : Function.Injective κ)
    {ξ : E} (hξ : IsPrimitiveRoot ξ D.m) (hs : D.m ∣ p-1) :
    Nonempty (FermatCrystal p e r) ↔ ByLines r :=
  ⟨fun ⟨C⟩ ↦ lines (C.flag hs).some, fun h ↦ certificate e ν κ hκ hξ (flag h).some⟩
end

end FlagCriterion
end BUFM.PositiveBG.AtCoefficient
end



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient
open Matrix Module IsLocalRing Reduction
open Dwork.Hecke Dwork.Fermat Dwork.Matching BUFM.Periods BUFM.Jacquet Primes
open scoped Classical
universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedSectionVars false
variable {E : Type u} [Field E] {G : Type u} [Group G] {n q p : ℕ} [Fact p.Prime]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι E} {D : Dwork.Numbers}
    {K : Type u} [Field K] [NumberField K] {V : Curves.Valuation.{u} p}
namespace FlagCriterion

open SinglePlace SinglePlace.Potential Coefficient OrderedFlag AuxiliaryPrime
open LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open Crystalline.Rational
variable [CharZero V.D] {J : Type u} [Fintype J] [LinearOrder J] (κ : ℤ_[p] →+* V.D)
    (r : GK K →* GL J V.D)

include κ in
theorem crystals_iff (e : J ≃ Dwork.Index D.r) (hs : D.m ∣ p-1) :
    Crystals p e (scalarExtension (base V) r) ↔ Completion.hasLines (base V) r := by
  obtain ⟨B⟩ := comparison_exists V.D
  have hx : (p : V.D) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu : ¬ IsUnit (p : V.D) := by
    have hh : (p : V.D) ∈ maximalIdeal V.D := by
      rw [← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero (ResidueField V.D) p]
    exact hh
  let c : ℤ_[p] →+* Closure V.D := (algebraMap V.D (Closure V.D)).comp κ
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Closure V.D) D.m
  rw [Completion.hasLines_iff]
  unfold Crystals LocalLines
  refine forall_congr' fun z ↦ forall_congr' fun w ↦ forall_congr' fun _ ↦ ?_
  exact crystal_iff e (B.slope hx hu) c (Coefficient.injective _) hξ hs

end FlagCriterion
end BUFM.PositiveBG.AtCoefficient
end



