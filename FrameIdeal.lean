import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Quotient.Operations




/-! # Adding and deleting the entries of the first frame -/

noncomputable section
namespace BUFM.Patch.FirstFrame
open MvPolynomial
universe u v w
variable {G J : Type u} {S : Type v} [CommRing S]
   {R : Type w} [CommRing R] {A : Type*} [Ring A]
/-- Include only variables indexed by positive words. -/
def words (S : Type v) [CommRing S] (G J : Type u) :
    MvPolynomial G S →+* MvPolynomial (G ⊕ J) S :=
  (rename Sum.inl).toRingHom

def forget (S : Type v) [CommRing S] (G J : Type u) :
    MvPolynomial (G ⊕ J) S →+* MvPolynomial G S :=
  eval₂Hom C (Sum.elim X (fun _ ↦ 0))

@[simp] theorem words_C (s : S) : words S G J (C s) = C s := rename_C _ _

@[simp] theorem words_X (g : G) : words S G J (X g) = X (.inl g) := rename_X _ _

@[simp] theorem forget_C (s : S) : forget S G J (C s) = C s := eval₂Hom_C _ _ _

@[simp] theorem forget_word (g : G) : forget S G J (X (.inl g)) = X g :=
  eval₂Hom_X' _ _ _

@[simp] theorem forget_entry (i : J) : forget S G J (X (.inr i)) = 0 :=
  eval₂Hom_X' _ _ _

theorem retract (S : Type v) [CommRing S] (G J : Type u) :
    (forget S G J).comp (words S G J) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp

theorem erase {a : MvPolynomial (G ⊕ J) S →+* A}
    (h : ∀ i, a (X (.inr i)) = 0) :
    (a.comp (words S G J)).comp (forget S G J) = a := by
  apply MvPolynomial.ringHom_ext
  · intro s; simp
  rintro (g|i) <;> simp [h]

theorem kernel {a : MvPolynomial (G ⊕ J) S →+* A}
    (h : ∀ i, a (X (.inr i)) = 0) (j : MvPolynomial (G ⊕ J) S →+* R) :
    Ideal.map j (RingHom.ker a) =
      Ideal.map (j.comp (words S G J)) (RingHom.ker (a.comp (words S G J))) ⊔
      Ideal.span (Set.range (fun i : J ↦ j (X (.inr i)))) := by
  let K := Ideal.map (j.comp (words S G J)) (RingHom.ker (a.comp (words S G J)))
  let F := Ideal.span (Set.range (fun i : J ↦ j (X (.inr i))))
  let q := Ideal.Quotient.mk (K ⊔ F)
  have hf (i : J) : q (j (X (.inr i))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_right : F ≤ K ⊔ F) (Ideal.subset_span ⟨i,rfl⟩))
  have he := erase (a:=q.comp j) hf
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change j x ∈ K ⊔ F
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (q.comp j) x = 0
    rw [←he,RingHom.comp_apply]
    have hk : forget S G J x ∈ RingHom.ker (a.comp (words S G J)) := by
      rw [RingHom.mem_ker,←RingHom.comp_apply,erase h]
      exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_left : K ≤ K ⊔ F) (Ideal.mem_map_of_mem (j.comp (words S G J)) hk))
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro x hx
    exact Ideal.mem_map_of_mem j (show words S G J x ∈ RingHom.ker a from hx)
  rintro _ ⟨i,rfl⟩
  exact Ideal.mem_map_of_mem j (RingHom.mem_ker.mpr (h i))
end BUFM.Patch.FirstFrame
end
