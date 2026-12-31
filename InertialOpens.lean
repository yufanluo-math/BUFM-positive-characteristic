import MatrixInertia
import CoreBatch13109
import CoreBatch00715





/-! # Open subgroups of inertia and their algebraic fixed fields -/

noncomputable section
namespace BUFM.Sen.Concrete
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false
open BUFM.PositiveBG
open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial RationalSen
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.Sen BUFM.FixedField
open scoped Classical
attribute [local instance] cpBase
variable {p : ℕ} [hp : Fact p.Prime] {M : IntermediateField ℚ_[p] (A p)}

theorem compact_full (p : ℕ) [Fact p.Prime] : CompactSpace (subgroup p) :=
  isCompact_iff_compactSpace.mp (OverUnramified.closed p).isCompact

theorem compact (M : IntermediateField ℚ_[p] (A p)) [FiniteDimensional ℚ_[p] M] :
    CompactSpace (group M) := by
  apply isCompact_iff_compactSpace.mp
  exact ((OverUnramified.closed p).inter M.fixingSubgroup_isClosed).isCompact

def up (U : OpenSubgroup (group M)) : Subgroup (G p) :=
  U.toSubgroup.map (group M).subtype

theorem mem_up {U : OpenSubgroup (group M)} {g : group M} : g.val ∈ up U ↔ g ∈ U := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact (show v = g from Subtype.ext he) ▸ hv
  · exact fun hg ↦ ⟨_,hg,rfl⟩

variable [FiniteDimensional ℚ_[p] M]

def above (U : OpenSubgroup (group M)) : OpenSubgroup (subgroup p) where
  toSubgroup := (up U).comap (subgroup p).subtype
  isOpen' := by
    have h : IsOpen (U : Set (group M)) := U.isOpen
    obtain ⟨s,hs,he⟩ := isOpen_induced_iff.mp h
    have eq : (((up U).comap (subgroup p).subtype : Subgroup (subgroup p)) : Set (subgroup p)) =
        Subtype.val ⁻¹' (s ∩ M.fixingSubgroup) := by
      ext x
      change x.val ∈ up U ↔ x.val ∈ s ∧ x.val ∈ M.fixingSubgroup
      constructor
      · rintro ⟨g,hg,heq⟩
        change g.val = x.val at heq
        rw [← heq]
        exact ⟨show g ∈ Subtype.val ⁻¹' s by rw [he];exact hg,g.property.2⟩
      · rintro ⟨hx,hf⟩
        let g : group M := ⟨x.val,x.property,hf⟩
        exact (mem_up (g:=g)).mpr (by change g ∈ (U : Set (group M));rw [← he];exact hx)
    change IsOpen (((up U).comap (subgroup p).subtype : Subgroup (subgroup p)) : Set (subgroup p))
    rw [eq]
    exact (hs.inter M.fixingSubgroup_isOpen).preimage continuous_subtype_val

theorem closed_up (U : OpenSubgroup (group M)) : IsClosed (up U : Set (G p)) := by
  letI := compact M
  exact (U.isClosed.isCompact.image continuous_subtype_val).isClosed

abbrev field (U : OpenSubgroup (group M)) := IntermediateField.fixedField (up U)

theorem fixes (U : OpenSubgroup (group M)) : (field U).fixingSubgroup = up U :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_,closed_up U⟩

abbrev C (p : ℕ) [Fact p.Prime] := (standardCp p).C

def σ (g : group M) : C p ≃+* C p := operation (standardCp p) g.val

theorem detect (U : OpenSubgroup (group M)) (g : group M)
    (h : ∀ x ∈ invariants σ U, σ g x = x) : g ∈ U := by
  rw [← mem_up,← fixes,IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have hx : emb (standardCp p) z ∈ invariants σ U := by
    intro i hi
    exact (on_base _ i.val z).trans (congrArg (emb (standardCp p))
      ((IntermediateField.mem_fixedField_iff (up U) z).mp hz i.val (mem_up.mpr hi)))
  exact (emb (standardCp p)).injective ((on_base _ g.val _).symm.trans (h _ hx))

end BUFM.Sen.Concrete
end
