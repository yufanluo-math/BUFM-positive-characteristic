import Thm13Statement



/-! # Recovering the formulation with no restrictions at infinite primes

Including every infinite prime recovers the field defined by its finite
ramification indices. The two statements have the same mathematical scope.
-/

noncomputable section
namespace BUFM.Theorem13
open NumberField IsLocalRing Primes Primes.GaloisModel
open scoped PositiveBG.Boston
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 400000
universe u v

variable {K : Type u} [Field K] (T : Set (Place K))

def includeInfinity : Set (Prime K) := Sum.inl '' T ∪ Set.range Sum.inr

theorem includeInfinity_finite [NumberField K] (h : T.Finite) : (includeInfinity T).Finite :=
  (h.image _).union (Set.finite_range _)

@[simp] theorem finite_inclusion : finitePart (includeInfinity T) = T := by
  ext x
  simp [finitePart, includeInfinity]

theorem field_inclusion : extension (includeInfinity T) = maximal T := by
  refine le_antisymm ?_ ?_
  · simpa using extension_le (includeInfinity T)
  · apply sSup_le
    intro E h
    apply le_extension
    constructor
    · rw [finite_inclusion]
      exact h
    · intro φ _ hv
      exact (hv (Or.inr ⟨_,rfl⟩)).elim

theorem to_finite_primes (H : Statement.{u,v}) : GaloisModel.FiniteImage.{u,v} := by
  intro K _ _ U hU A _ _ _ _ _ hA hram n ρ hρ
  letI := (maximalIdeal A).adicTopology
  cases n with
  | zero =>
    haveI : Subsingleton (GLn 0 A) := by
      constructor
      intro g h
      apply Units.ext
      ext i
      exact Fin.elim0 i
    exact Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)
  | succ m =>
    let p := ringChar (ResidueField A)
    letI : Fact p.Prime := ⟨CharP.prime_ringChar _⟩
    have ha : away (includeInfinity U) p := by
      intro w hw
      apply hram w
      rw [←finite_inclusion U]
      exact hw
    have hall := H K p (includeInfinity U) (includeInfinity_finite U hU) ha A hA
      (m+1) (Nat.succ_pos _)
    unfold GKS at hall
    rw [field_inclusion] at hall
    exact hall ρ hρ

theorem iff_finite_primes : Statement.{u,v} ↔ GaloisModel.FiniteImage.{u,v} :=
  ⟨to_finite_primes, of_finite_primes⟩

#print axioms iff_finite_primes

end BUFM.Theorem13
end


