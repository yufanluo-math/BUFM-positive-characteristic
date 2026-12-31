import CoreBatch10887



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G F V W E : Type u} [Group G] [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup E] [Module F E]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F E}
open Function
def simpleRep (r : G →* Module.End F V) : Prop :=
  ∀ M : Submodule F V, Preserved r M → M = ⊥ ∨ M = ⊤

def HomSpace (r : G →* Module.End F V) (a : G →* Module.End F E) :=
  {p : V →ₗ[F] E // ∀ (g : G) (v : V), p (r g v) = a g (p v)}

def sumOf (r : G →* Module.End F V) (a : G →* Module.End F E) : Submodule F E :=
  ⨆ p : HomSpace r a, LinearMap.range p.val

theorem stable_range (p : HomSpace r a) : Preserved a (LinearMap.range p.val) := by
  rintro g _ ⟨v,rfl⟩
  exact ⟨_,p.property g v⟩

theorem stable_sumOf (r : G →* Module.End F V) (a : G →* Module.End F E) :
    Preserved a (sumOf r a) := by
  intro g
  suffices sumOf r a ≤ (sumOf r a).comap (a g) from fun _ h ↦ this h
  exact iSup_le fun p x h ↦ (le_iSup (fun q : HomSpace r a ↦ LinearMap.range q.val) p)
    (stable_range p g x h)

theorem stable_pull {N : Submodule F E} (p : HomSpace r a) (hs : Preserved a N) :
    Preserved r (N.comap p.val) := by
  intro g x hx
  change p.val _ ∈ N
  rw [p.property]
  exact hs g _ hx

theorem injects (p : HomSpace r a) (hr : simpleRep r) (hn : p.val ≠ 0) :
    Injective p.val := by
  rw [← LinearMap.ker_eq_bot]
  have hk : Preserved r (LinearMap.ker p.val) :=
    stable_pull p (N:=⊥) (by intro g x hx; rw [Submodule.mem_bot] at hx ⊢; rw [hx,map_zero])
  exact (hr _ hk).resolve_right fun h ↦ hn (LinearMap.ker_eq_top.mp h)

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G F V W E : Type u} [Group G] [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup E] [Module F E]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F E}
open Function
theorem disjoint_range {M N : Submodule F E}
    (hr : simpleRep r) (hM : Preserved a M) (hN : Preserved a N)
    (hd : Disjoint M N)
    (ha : ∀ p : HomSpace r a, LinearMap.range p.val ≤ M → p.val = 0)
    (p : HomSpace r a) : Disjoint M (LinearMap.range p.val ⊔ N) := by
  rw [Submodule.disjoint_def]
  intro x hx he
  obtain ⟨_,⟨v,rfl⟩,z,hz,hvz⟩ := Submodule.mem_sup.mp he
  have hv : v ∈ (M ⊔ N).comap p.val := by
    refine Submodule.mem_sup.mpr ⟨x,hx,-z,N.neg_mem hz,?_⟩
    rw [← hvz, add_neg_cancel_right]
  rcases hr _ (stable_pull p (hM.sup hN)) with h | h
  · rw [h,Submodule.mem_bot] at hv
    rw [hv, map_zero, zero_add] at hvz
    exact Submodule.disjoint_def.mp hd _ hx (hvz ▸ hz)
  have exists' : ∀ y, ∃ m ∈ M, p.val y - m ∈ N := by
    intro y
    have hy : y ∈ (M ⊔ N).comap p.val := by rw [h]; exact Submodule.mem_top
    obtain ⟨m,hm,n,hn,eq⟩ := Submodule.mem_sup.mp hy
    exact ⟨m,hm,by rw [← eq,add_sub_cancel_left]; exact hn⟩
  choose q hq hrq using exists'
  have uniq (y : V) {m : E} (hm : m ∈ M) (hn : p.val y - m ∈ N) : q y = m := by
    rw [← sub_eq_zero]
    apply Submodule.disjoint_def.mp hd _ (M.sub_mem (hq _) hm)
    simpa using N.sub_mem hn (hrq y)
  let w : HomSpace r a := ⟨{
    toFun := q
    map_add' y b := uniq _ (M.add_mem (hq _) (hq _)) (by
      rw [map_add,add_sub_add_comm]; exact N.add_mem (hrq _) (hrq _))
    map_smul' c y := uniq _ (M.smul_mem c (hq y)) (by
      rw [map_smul, RingHom.id_apply, ← smul_sub]; exact N.smul_mem _ (hrq _)) },
    fun g y ↦ uniq _ (hM g _ (hq y)) (by
      rw [p.property,← map_sub]; exact hN g _ (hrq _))⟩
  have hw : w.val = 0 := ha w (by rintro _ ⟨y,rfl⟩; exact hq _)
  have hv' : q v = 0 := LinearMap.congr_fun hw v
  have eq := uniq v hx (by rw [← hvz,sub_add_cancel_left]; exact N.neg_mem hz)
  exact eq.symm.trans hv'

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G F V W E : Type u} [Group G] [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup E] [Module F E]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F E}
open Function
theorem find_hom {M : Submodule F E} {x : E}
    (hr : simpleRep r) (hM : Preserved a M) (hx : x ∈ M) (hs : x ∈ sumOf r a)
    (hn : x ≠ 0) : ∃ p : HomSpace r a, LinearMap.range p.val ≤ M ∧ p.val ≠ 0 := by
  by_contra! ha
  have aux (s : Finset (HomSpace r a)) :
      Preserved a (⨆ i ∈ s, LinearMap.range i.val) ∧
      Disjoint M (⨆ i ∈ s, LinearMap.range i.val) := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      intro g z he
      rw [Submodule.mem_bot] at he ⊢
      rw [he,map_zero]
    | @insert i t _ ih =>
      rw [Finset.iSup_insert]
      exact ⟨(stable_range i).sup ih.1,disjoint_range hr hM ih.1 ih.2 ha i⟩
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hs
  exact hn (Submodule.disjoint_def.mp (aux s).2 x hx hs)

theorem overlap {x : E}
    (hr : simpleRep r) (hs : simpleRep s)
    (hx : x ∈ sumOf r a) (hy : x ∈ sumOf s a) (hn : x ≠ 0) :
    ∃ e : V ≃ₗ[F] W, ∀ g v, e (r g v) = s g (e v) := by
  obtain ⟨p,hp,hp'⟩ := find_hom hr (stable_sumOf s a) hy hx hn
  obtain ⟨y,hy,hy'⟩ := (Submodule.ne_bot_iff _).mp
    (mt LinearMap.range_eq_bot.mp hp')
  obtain ⟨q,hq,hq'⟩ := find_hom hs (stable_range p) hy (hp hy) hy'
  obtain ⟨z,hz,hz'⟩ := (Submodule.ne_bot_iff _).mp
    (mt LinearMap.range_eq_bot.mp hq')
  obtain ⟨w,rfl⟩ := hq hz
  have eq : LinearMap.range p.val = LinearMap.range q.val := by
    refine le_antisymm ?_ hq
    rcases hr _ (stable_pull p (stable_range q)) with h|h
    · have hw : w ∈ (LinearMap.range q.val).comap p.val := hz
      rw [h,Submodule.mem_bot] at hw
      exact (hz' (by rw [hw,map_zero])).elim
    · rintro _ ⟨v,rfl⟩
      show v ∈ (LinearMap.range q.val).comap p.val
      rw [h]; exact Submodule.mem_top
  let i := LinearEquiv.ofInjective p.val (injects p hr hp')
  let j := LinearEquiv.ofInjective q.val (injects q hs hq')
  let e := (i.trans (LinearEquiv.ofEq _ _ eq)).trans j.symm
  have lift (v : V) : q.val (e v) = p.val v :=
    congrArg Subtype.val (j.apply_symm_apply (LinearEquiv.ofEq _ _ eq (i v)))
  refine ⟨e, fun g v ↦ injects q hs hq' ?_⟩
  rw [lift,p.property,q.property,lift]

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G F V W E : Type u} [Group G] [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup E] [Module F E]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F E}
open Function
def rightReg (G F : Type u) [Group G] [Field F] : G →* End F (G → F) where
  toFun g := {
    toFun l := fun x ↦ l (x*g)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun l ↦ funext fun x ↦ congrArg l (mul_one x)
  map_mul' g h := LinearMap.ext fun l ↦ funext fun x ↦ congrArg l (mul_assoc x g h).symm

theorem matrix_coefficient (r : G →* End F V) (l : Module.Dual F V) (v : V) :
    (fun g ↦ l (r g v)) ∈ sumOf r (rightReg G F) := by
  let i : HomSpace r (rightReg G F) := ⟨{
    toFun v := fun g ↦ l (r g v)
    map_add' v w := funext fun g ↦ by simp
    map_smul' c v := funext fun g ↦ by simp },
    fun g w ↦ funext fun k ↦ by
      change l (r k (r g w)) = l (r (k*g) w)
      rw [map_mul]
      rfl⟩
  apply (le_iSup (fun q : HomSpace r (rightReg G F) ↦ LinearMap.range q.val) i)
  exact ⟨v,rfl⟩

theorem character_overlap (hr : simpleRep r) (hs : simpleRep s)
    {ι : Type v} [Fintype ι] (l : ι → Module.Dual F V) (v : ι → V)
    (m : ι → Module.Dual F W) (w : ι → W)
    (C : G → F) (h : C 1 ≠ 0)
    (hc : ∀ g, C g = ∑ i, l i (r g (v i)))
    (hd : ∀ g, C g = ∑ i, m i (s g (w i))) :
    ∃ e : V ≃ₗ[F] W, ∀ g v, e (r g v) = s g (e v) := by
  refine overlap (a:=rightReg G F) (x:=C) hr hs ?_ ?_ (fun e ↦ h (congrFun e 1))
  · rw [show C = ∑ i, fun g ↦ l i (r g (v i)) from funext fun g ↦ by
        simpa only [Finset.sum_apply] using hc g]
    exact Submodule.sum_mem _ fun i _ ↦ matrix_coefficient r (l i) (v i)
  · rw [show C = ∑ i, fun g ↦ m i (s g (w i)) from funext fun g ↦ by
        simpa only [Finset.sum_apply] using hd g]
    exact Submodule.sum_mem _ fun i _ ↦ matrix_coefficient s (m i) (w i)

end BUFM.Jacquet.Transpose
end

