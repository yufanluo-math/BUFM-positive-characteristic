import Mathlib.Algebra.Field.ZMod
import KDValuation
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic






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

variable {p : ℕ} [Fact p.Prime] {i : M →+ N} {q : N →+ L}
variable {T : Type u} [AddCommGroup T]

private lemma split_over_field {k : Type} [Field k] [Module k N] [Module k L]
    (f : N →ₗ[k] L) (hf : Function.Surjective f) :
    ∃ r : L →+ N, ∀ l, f (r l) = l := by
  obtain ⟨r,hr⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨r.toAddMonoidHom, fun l => DFunLike.congr_fun hr l⟩

lemma split_right (s : Exact A B C i q) (h : Killed p N) :
    ∃ r : L →+ N, ∀ l, q (r l) = l := by
  letI : Module (ZMod p) N := AddCommGroup.zmodModule h
  letI : Module (ZMod p) L := AddCommGroup.zmodModule (s.last_killed h)
  have hs := s.sur
  rw [← AddMonoidHom.coe_toZModLinearMap p q] at hs
  obtain ⟨r,hr⟩ := split_over_field (q.toZModLinearMap p) hs
  exact ⟨r,fun l => by simpa using hr l⟩

lemma split_left (s : Exact A B C i q) (h : Killed p N) :
    ∃ r : N →+ M, ∀ m, r (i m) = m := by
  letI : Module (ZMod p) N := AddCommGroup.zmodModule h
  letI : Module (ZMod p) M := AddCommGroup.zmodModule (s.first_killed h)
  obtain ⟨r,hr⟩ := (i.toZModLinearMap p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr s.inj)
  exact ⟨r.toAddMonoidHom,fun m => by simpa using DFunLike.congr_fun hr m⟩

def post (T : Type u) [AddCommGroup T] (i : M →+ N) : (T →+ M) →+ (T →+ N) where
  toFun f := i.comp f
  map_zero' := AddMonoidHom.ext fun _ => map_zero i
  map_add' f g := AddMonoidHom.ext fun x => map_add i (f x) (g x)

lemma post_eq (D : Action G T) (he : LocalRank.Equivariant A B i) :
    LocalRank.Equivariant (dual D A) (dual D B) (post T i) :=
  fun g m => AddMonoidHom.ext fun x => he g _

lemma Exact.post (s : Exact A B C i q) (h : Killed p N) (D : Action G T) :
    Exact (dual D A) (dual D B) (dual D C) (Signed.post T i) (Signed.post T q) := by
  obtain ⟨r,hr⟩ := split_right s h
  obtain ⟨l,hl⟩ := split_left s h
  refine ⟨post_eq D s.first,post_eq D s.last,?_,?_,?_⟩
  · exact fun u v e => AddMonoidHom.ext fun x => s.inj (DFunLike.congr_fun e x)
  · exact fun u => ⟨r.comp u,AddMonoidHom.ext fun x => hr (u x)⟩
  · intro u
    constructor
    · intro hu
      refine ⟨l.comp u, AddMonoidHom.ext fun x => ?_⟩
      obtain ⟨m,hm⟩ := (s.exact (u x)).mp (DFunLike.congr_fun hu x)
      change i (l (u x)) = u x
      rw [← hm,hl]
    · rintro ⟨f,rfl⟩
      exact AddMonoidHom.ext fun x => s.zero _

lemma finite_maps [Finite M] [Finite T] : Finite (T →+ M) :=
  Finite.of_injective (fun f : T →+ M => (f : T → M)) DFunLike.coe_injective

lemma maps_killed (h : Killed p M) : Killed p (T →+ M) :=
  fun f => AddMonoidHom.ext fun x => h (f x)

def Mass.post (F : Mass G p) [Finite T] (D : Action G T) : Mass G p where
  value A := F.value (dual D A)
  pos := by
    intro M _ _ A h
    haveI := finite_maps (M:=M) (T:=T)
    exact F.pos _ (maps_killed h)
  add := by
    intro M N L _ _ _ _ _ _ A B C i q s h
    haveI := finite_maps (M:=M) (T:=T)
    haveI := finite_maps (M:=N) (T:=T)
    haveI := finite_maps (M:=L) (T:=T)
    exact F.add (s.post h D) (maps_killed h)
end BUFM.PositiveBG.Signed
end
