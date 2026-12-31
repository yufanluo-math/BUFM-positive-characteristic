import Packed743.B0038
import CoreBatch10424
import CoreBatch10450
import CoreBatch00351






/-! # Recovery of a filtration from the comparison over the period field -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 530000
namespace InvariantBasis
variable {k : Type v} [Field k] {K B V W E ι G H : Type u}
    [Field K] [CommRing B] [Algebra K B] [Algebra k B]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module k W]
    [Field E] [Algebra k E] [Fintype ι] [DecidableEq ι] [Group G] [Group H]

open Trivialization
variable {D L : Type u} [Field D] [Field L] [Algebra K L] [Algebra K D] [Algebra k D]
    {i : B →ₐ[K] D} {j : B →ₐ[k] D} {l : L →ₐ[K] D} {Λ : ℤ → Set D}
    {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {e : (B ⊗[K] V) ≃ₗ[B] (B ⊗[k] W)}

open TensorProduct.AlgebraTensorModule

variable {C : Type*} [Field C] [Algebra k C] [Algebra L C]
    (P : Symbols.Parameter k l Λ C)


variable {f : ℤ → Submodule L (L ⊗[K] V)}

include P in
theorem recover_step (hf : Antitone f) (x : L ⊗[K] V) (n : ℤ) :
    push l x ∈ periodStep l Λ f n ↔ x ∈ f n := by
  refine ⟨P.reflect hf,fun hx ↦ ?_⟩
  apply Submodule.subset_span
  exact ⟨n,1,by simp [P.filtration,P.O.one_mem],x,hx,one_smul _ _⟩

theorem recover_flag (hf : Antitone f)
    (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y)) :
    f = induced P d := by
  ext a x
  exact (recover_step P hf x a).symm.trans (hd a _)

include P in
theorem comparison_bounds [FiniteDimensional K V] [FiniteDimensional k W]
    (hf : Antitone f) (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y))
    (he : ∀ x, ∃ n, x ∈ Λ n) (hs : ∀ x, (∀ n, x ∈ Λ n) → x = 0) :
    (∃ a, f a = ⊤) ∧ (∃ b, f b = ⊥) := by
  rw [recover_flag P hf hd]
  exact induced_bounds P d he hs

end InvariantBasis
namespace Trivialization.Copies
variable {K L I : Type u} [Field K] [Field L] [Algebra K L] [Fintype I]

def fromCoordinates (K : Type u) [Field K] [Algebra K L] (A : Submodule L (I → L)) :
    Submodule L (L ⊗[K] (I → K)) := A.comap (vectors K L I).toLinearMap

theorem coordinates (A : Submodule L (I → L)) :
    flag (RingHom.id L) (fromCoordinates K A) = A := by
  have h : (fun x ↦ RingHom.id L ∘ vectors K L I x) ''
      ((fromCoordinates K A) : Set (L ⊗[K] (I → K))) = (A : Set (I → L)) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      refine ⟨(vectors K L I).symm x,?_,?_⟩
      · change vectors K L I ((vectors K L I).symm x) ∈ A
        rwa [LinearEquiv.apply_symm_apply]
      · exact (vectors K L I).apply_symm_apply x
  rw [flag,h,Submodule.span_eq]

theorem unique_coordinates (A : Submodule L (L ⊗[K] (I → K))) :
    fromCoordinates K (flag (RingHom.id L) A) = A := by
  have h : flag (RingHom.id L) A = A.map (vectors K L I).toLinearMap := by
    rw [flag,← Submodule.span_eq (A.map (vectors K L I).toLinearMap)]
    rfl
  rw [h,fromCoordinates]
  exact Submodule.comap_map_eq_of_injective (f:=(vectors K L I).toLinearMap)
    (vectors K L I).injective A

theorem fromCoordinates_anti {T : ℤ → Submodule L (I → L)} (ht : Antitone T) :
    Antitone (fun j ↦ fromCoordinates K (T j)) :=
  fun _ _ hij ↦ Submodule.comap_mono (ht hij)

end Trivialization.Copies
end BUFM.Periods.Weil.RationalDescent
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Comparison
variable (T : Comparison a B g)

theorem same_step (j : ℤ) (hj : B.d j = 0) : T.fil j = T.fil (j+1) := by
  refine le_antisymm ?_ (T.decreasing (by omega))
  intro x hx
  let y : T.fil j := ⟨x,hx⟩
  have hy : (nextPart T.fil j).mkQ y = 0 := by
    apply (T.graded j).injective
    rw [map_zero]
    apply Subtype.ext
    obtain ⟨v,hv⟩ := ((T.graded j) ((nextPart T.fil j).mkQ y)).property
    rw [← hv,hj,map_zero]
    exact Matrix.zero_mulVec v
  change y ∈ nextPart T.fil j
  exact (Submodule.Quotient.mk_eq_zero _).mp hy

theorem interval (i j : ℤ) (he : i ≤ j)
    (hz : ∀ a, i ≤ a → a < j → B.d a = 0) : T.fil i = T.fil j := by
  have h : j = i + ((j-i).toNat:ℤ) := by omega
  generalize (j-i).toNat = n at h
  subst j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (ih (by omega) (fun a ha hb ↦ hz a ha (by omega))).trans
      (T.same_step _ (hz _ (by omega) (by omega)))

theorem endpoints {h : ℕ}
    (hz : ∀ j, j < 0 ∨ (h:ℤ) < j → B.d j = 0)
    (hl : ∃ j, T.fil j = ⊤) (hu : ∃ j, T.fil j = ⊥) :
    T.fil 0 = ⊤ ∧ T.fil ((h:ℤ)+1) = ⊥ := by
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hu
  constructor
  · by_cases e : i ≤ 0
    · exact (T.interval i 0 e (fun x _ b ↦ hz x (.inl b))).symm.trans hi
    exact top_unique (hi ▸ T.decreasing (show 0 ≤ i by omega))
  · by_cases e : (h:ℤ)+1 ≤ j
    · exact (T.interval _ j e (fun x a _ ↦ hz x (.inr (by omega)))).trans hj
    exact bot_unique (hj ▸ T.decreasing (show j ≤ (h:ℤ)+1 by omega))
end Comparison
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end
