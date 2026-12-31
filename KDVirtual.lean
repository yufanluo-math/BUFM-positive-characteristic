import CoreBatch10151




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Slice
variable {p : ℕ} {i : M →+ N} {q : N →+ L}

structure Parts (p : ℕ) (M : Type u) [AddCommGroup M] : Prop where
  left : Finite (tors p M)
  right : Finite (mod p M)

lemma finite_parts (p : ℕ) (M : Type u) [AddCommGroup M] [Finite M] : Parts p M :=
  ⟨inferInstance,inferInstance⟩

lemma exact_finite {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Finite X] [Finite Z] (f : X →+ Y) (g : Y →+ Z) (h : g.ker = f.range) : Finite Y := by
  haveI : Finite g.ker := by
    rw [h]
    exact Finite.of_surjective _ f.rangeRestrict_surjective
  exact finite_hom g

lemma Exact.middle (s : Exact A B C i q) (h : Parts p M) (l : Parts p L) : Parts p N := by
  haveI := h.left
  haveI := h.right
  haveI := l.left
  haveI := l.right
  exact ⟨exact_finite _ _ (s.mid_tor p),exact_finite _ _ (s.mid_rem p)⟩

lemma Exact.left_part (s : Exact A B C i q) (h : Parts p N) (l : Parts p L) : Parts p M := by
  haveI := h.left
  haveI := h.right
  haveI := l.left
  exact ⟨Finite.of_injective _ (tmap_inj p i s.inj),exact_finite _ _ (s.right_end p)⟩

lemma Exact.right_part (s : Exact A B C i q) (h : Parts p M) (l : Parts p N) : Parts p L := by
  haveI := h.right
  haveI := l.left
  haveI := l.right
  exact ⟨exact_finite _ _ (s.left_end p),Finite.of_surjective _ (rmap_surj p q s.sur)⟩

namespace Mass
variable (F : Mass G p)

def norm (A : Action G M) : ℚ := F.value (rem p A) / F.value (tor p A)

lemma norm_pos (A : Action G M) (h : Parts p M) : 0 < F.norm A := by
  haveI := h.left
  haveI := h.right
  exact div_pos (F.pos _ (mod_k p)) (F.pos _ (tors_k p))

private lemma ratio_aux {a b c x y z : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b*x*z = a*c*y) : y/b = x/a*(z/c) := by
  rw [div_mul_div_comm,div_eq_div_iff hb.ne' (mul_pos ha hc).ne']
  calc
    _ = a*c*y := by ac_rfl
    _ = b*x*z := h.symm
    _ = _ := by ac_rfl

lemma norm_exact (s : Exact A B C i q) (h : Parts p M) (l : Parts p L) :
    F.norm B = F.norm A * F.norm C := by
  haveI := h.left
  haveI := h.right
  haveI := l.left
  haveI := l.right
  haveI := (s.middle h l).left
  haveI := (s.middle h l).right
  exact ratio_aux (F.pos _ (tors_k p)) (F.pos _ (tors_k p)) (F.pos _ (tors_k p))
    (F.six (tmap_equiv p _ s.first) (tmap_equiv p _ s.last) (s.natural p)
      (rmap_equiv p _ s.first) (rmap_equiv p _ s.last) (tmap_inj p i s.inj) (s.mid_tor p)
      (s.left_end p) (s.right_end p) (s.mid_rem p) (rmap_surj p q s.sur)
      (tors_k p) (tors_k p) (mod_k p) (mod_k p))
end Mass
end BUFM.PositiveBG.Signed
end
