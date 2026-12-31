import CoreBatch00230
import CoreBatch00229
import CoreBatch00231
import BUFM.IntegralModel
import CoreBatch00134


-- Positive.PanelSubgroup
section


/-! # A single two-dimensional block in the product group -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


variable {A B : ProductGroup L ι} {X : J → Element ι} {k : J} {a b : ι}
    {S : Levels P L ι}


namespace Levels

open RootBlock
variable [DecidableEq J]

def incl (L : J → Place.{u}) (k : J) (h : a ≠ b) :
    Block (L k).O →* ProductGroup L ι :=
  (MonoidHom.mulSingle (fun l ↦ (Matrix ι ι (L l).F)ˣ) k).comp ((L k).block h)

theorem same (h : a ≠ b) (g : Block (L k).O) :
    incl L k h g k = (L k).block h g := Pi.mulSingle_eq_same _ _

theorem away (h : a ≠ b) (g : Block (L k).O) {l : J} (hl : l ≠ k) :
    incl L k h g l = 1 := Pi.mulSingle_eq_of_ne hl _

theorem local_to_product (h : a ≠ b) (g : Block (L k).O)
    (u : (L k).ordinary ((L k).block h g)) : incl L k h g ∈ S.U := by
  apply (S.membership _).mpr
  intro l
  by_cases e : l = k
  · subst l
    rwa [same]
  rw [away _ _ e]
  exact (L l).ordinary_one

theorem swap_eq (L : J → Place.{u}) (k : J) (h : a ≠ b) :
    incl L k h (RootBlock.swap (L k).O) = monomials L (wall k a b) := by
  funext l
  change _ = (L l).mono (wall k a b l)
  by_cases hl : l = k
  · subst l
    rw [same,Place.block_swap,wall,Pi.mulSingle_eq_same]
  rw [away _ _ hl,wall,Pi.mulSingle_eq_of_ne hl,map_one]

def upper (S : Levels P L ι) (k : J) (h : a ≠ b) (r : (L k).O) : S.U :=
  ⟨incl L k h (n r),local_to_product _ _ (Place.n_ok _ _)⟩

def diag (S : Levels P L ι) (k : J) (h : a ≠ b) (r s : (L k).Oˣ) : S.U :=
  ⟨incl L k h (d r s),local_to_product _ _ (by rw [Place.block_torus];exact Place.torus_ok _ _)⟩

theorem upper_trivial (S : Levels P L ι) (h : a ≠ b) (r : (L k).O) :
    S.χ (S.upper k h r) = 1 := by
  funext z
  obtain ⟨l,i⟩ := z
  rw [S.read _ l i 1 (by
    change (incl _ _ _ _ _).val i i = _
    by_cases hl : l = k
    · subst l
      simp [same,Place.n_entry]
    simp [away _ _ hl])]
  rw [map_one,map_one]
  rfl

end Levels
end BUFM.Control.Panel

end
end


-- Positive.PanelDiagonal
section


/-! # Reading the two diagonal characters of the local block -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


variable {A B : ProductGroup L ι} {X : J → Element ι} {k : J} {a b : ι}
    {S : Levels P L ι}


namespace Levels

open RootBlock
variable [DecidableEq J]

def pair (k : J) (a b : ι) (r s : Component p j) (i : J × ι) : Component p j :=
  if i.1 = k then (if i.2 = a then r else if i.2 = b then s else 1) else 1

theorem diagonal (S : Levels P L ι) (h : a ≠ b) (r s : (L k).Oˣ) :
    S.χ (S.diag k h r s) =
      pair k a b (S.δ k ((L k).residueUnits r)) (S.δ k ((L k).residueUnits s)) := by
  funext z
  obtain ⟨l,i⟩ := z
  by_cases hl : l = k
  · subst l
    have t := S.read (S.diag k h r s) k i (Place.two a b r s i) (by
      change (incl L k h _ k).val i i = _
      rw [same,Place.block_torus,Place.torus_at])
    rw [t]
    by_cases hi : i = a
    · simp [pair,Place.two,hi]
    by_cases hj : i = b
    · subst i
      simp [pair,Place.two,h.symm]
    simp [pair,Place.two,hi,hj]
  rw [S.read _ l i 1 (by
    change (incl _ _ _ _ _).val i i = _
    simp [away _ _ hl])]
  simp [pair,hl]

theorem upper_inside (S : Levels P L ι) (h : a ≠ b) (r : (L k).O)
    (t : jump (X k) a b ≤ 0) :
    ∃ v : S.U, (S.upper k h r).val * monomials L X = monomials L X * v.val := by
  apply (across _ _).mpr
  intro l
  change (L l).shape _ (incl L k h (n r) l)
  by_cases hl : l = k
  · subst l
    rw [same]
    exact Place.n_inside _ _ t
  rw [away _ _ hl]
  exact Place.shape_one _ _

end Levels
end BUFM.Control.Panel

end
end


-- Positive.PanelRepresentatives
section


/-! # The common simple representatives at both precisions -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


variable {A B : ProductGroup L ι} {X : J → Element ι} {k : J} {a b : ι}
    {S : Levels P L ι}


namespace Levels

open RootBlock
variable [DecidableEq J]

theorem compare (e : Edge a b) (k : J) (A B : S.U) :
    (∃ v : S.U, A.val * monomials L (wall k a b) =
      B.val * monomials L (wall k a b) * v.val) ↔
    (L k).layer (depth a b + 1) (((B.val k)⁻¹ * A.val k).val a b) := by
  have g := across (B⁻¹*A) (wall k a b)
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_eq_iff_eq_mul] at g
  simp only [mul_assoc]
  rw [g]
  constructor
  · intro t
    have v := t k
    rw [wall,Pi.mulSingle_eq_same] at v
    exact (Place.shape_edge e (entries (B⁻¹*A) k)).mp v
  intro v l
  by_cases t : l = k
  · subst l
    rw [wall,Pi.mulSingle_eq_same]
    exact (Place.shape_edge e (entries (B⁻¹*A) k)).mpr v
  rw [wall,Pi.mulSingle_eq_of_ne t]
  exact Place.shape_zero (by simp) (entries (B⁻¹*A) l)

def common (S : Levels P L ι) (k : J) (e : Edge a b) :
    Common S.χ (monomials L (wall k a b)) (Option (L k).Kˣ) where
  c y := S.upper k e.ne ((L k).rep y)
  rep y := upper_trivial _ _ _
  cover A := by
    obtain ⟨y,hy⟩ := Place.n_choose e.ne (entries A k)
    refine ⟨y,(compare e k _ _).mpr ?_⟩
    change (L k).layer _ (((incl L k _ _ k)⁻¹ * A.val k).val a b)
    rwa [same]
  unique i j v h := by
    have t := (compare e k _ _).mp ⟨v,h⟩
    simp only [upper,same] at t
    exact Place.n_unique e.ne i j t
  σ := onUnits (wall k a b)
  normal := normal _

theorem common_none (S : Levels P L ι) (k : J) (e : Edge a b) :
    (S.common k e).c none = 1 := by
  apply Subtype.ext
  change incl L k e.ne (n 0) = 1
  rw [Place.n_zero,map_one]

end Levels
end BUFM.Control.Panel

end
end


-- Positive.PanelAtlas
section


/-! # The rank-one and affine operator identities from the local matrix levels -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


variable {A B : ProductGroup L ι} {X : J → Element ι} {k : J} {a b : ι}
    {S : Levels P L ι}


namespace Levels

open RootBlock
variable [DecidableEq J]

def character (S : Levels P L ι) (k : J) :
    (L k).Kˣ →* ULift.{u} (Component p j) :=
  MulEquiv.ulift.symm.toMonoidHom.comp (S.δ k)

def simple (S : Levels P L ι) (k : J) (e : Edge a b) :
    SimpleCoordinates (L k).O (S.common k e) (S.character k)
      (fun r s ↦ pair k a b r.down s.down) where
  incl := incl L k e.ne
  res := (L k).residueUnits
  lift := (L k).lift
  section_eq := (L k).lifted
  sign := (L k).minus
  swap_eq := swap_eq _ _ _
  upper := S.upper k e.ne
  diag := S.diag k e.ne
  upper_eq _ := rfl
  diag_eq _ _ := rfl
  trivial := S.upper_trivial e.ne
  read := S.diagonal e.ne
  base := S.common_none k e
  rep _ := rfl

variable [Fact p.Prime]

theorem chart (S : Levels P L ι) (k : J) (e : Edge a b) :
    Chart P S.χ (monomials L) k a b := by
  classical
  refine .localBlock (S.simple k e) (S.card k) ?_ ?_ ?_
  · exact (Nat.card_congr Equiv.ulift).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _))
  · exact MulEquiv.ulift.symm.surjective.comp (S.onto k)
  · intro X t y
    exact S.upper_inside e.ne ((L k).rep y) t

theorem atlas [Fintype J] (S : Levels P L ι) : Atlas P S.χ (monomials L) where
  normal := normal
  fix := S.fix
  zero _ := zero_length
  cross _ _ _ e _ := S.cross e
  chart k _ _ e := S.chart k e

end Levels
end BUFM.Control.Panel

end
end


-- Positive.KernelTest
section


/-! # Reduction from arbitrary kernel coset representatives to the orbit space -/
noncomputable section
namespace BUFM.Control
open Module Iwahori Diagonal Adeles
universe u v w
set_option maxHeartbeats 1200000

variable {F V Y W G D I : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Group W] [Group G] [CommGroup D] {N : Subgroup G} {χ : N →* D}
    {L : Length W} {T : W → Module.End F V} {p j : ℕ}

variable {r : G →* Module.End F V} {v : V} {s : G} {Q : Level G Y}
    {u : Module.End F (Y → F)} [Fintype I]

open Jacquet Common

omit [Fintype I] in
theorem inverse_action (hk : Kernel Q χ) (hs : Function.Surjective χ) :
    ∃ _ : MulAction D Y, ∀ a : N, ∀ z, Q.π (a.val⁻¹ • z) = χ a • Q.π z := by
  have k : Kernel Q χ⁻¹ := by
    intro a b
    simpa only [MonoidHom.inv_apply,inv_eq_one] using hk a b
  obtain ⟨m,h⟩ := k.action (inv_involutive.surjective.comp hs)
  refine ⟨m,fun a z ↦ ?_⟩
  simpa only [MonoidHom.inv_apply,map_inv,inv_inv] using (h a⁻¹ z).symm

def FixedKernel (χ : N →* D) (r : G →* Module.End F V) (v : V) :=
  ∀ a : N, χ a = 1 → r a.val v = v

theorem positive_eq {B : Type u} [Fintype B]
    (R : OrdinaryReps (kernelGroup χ) s I) (T : OrdinaryReps (kernelGroup χ) s B)
    (fix : FixedKernel χ r v) :
    positiveSum r R v = positiveSum r T v := by
  obtain ⟨e,b,hb⟩ := R.reindex T
  simp only [positiveSum,LinearMap.sum_apply]
  apply Fintype.sum_equiv e
  intro i
  rw [hb,map_mul,Module.End.mul_apply]
  obtain ⟨a,ha,e'⟩ := (b i).prop
  rw [← e']
  exact congrArg (r (T.line (e i))) (fix a ha)

theorem kernel_test (h : Kernel Q χ) {n : ℕ} {σ : Equiv.Perm D}
    (e : OnCoset χ Q.π s n σ u) (hi : Function.Injective u)
    (R : OrdinaryReps (kernelGroup χ) s I) (fix : FixedKernel χ r v)
    (hz : positiveSum r R v = 0) : v = 0 := by
  obtain ⟨B,b,C,_,_,hC⟩ := e
  exact test_coefficient h hC hi fix ((positive_eq C.below R fix).trans hz)


end BUFM.Control

end
end


-- Positive.PromoteCosets
section


/-! # Comparing the upper and Iwahori coset representatives by their indices -/
noncomputable section
namespace BUFM.Control
open Module Iwahori Diagonal Adeles
universe u v w
set_option maxHeartbeats 1200000

variable {F V Y W G D I : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Group W] [Group G] [CommGroup D] {N : Subgroup G} {χ : N →* D}
    {L : Length W} {T : W → Module.End F V} {p j : ℕ}

variable {B K : Type u} [Group K] {U : Subgroup K} [Fintype I] [Fintype B]
    {s : G} {t : K} {f : K →* G}

omit [Fintype I] [Fintype B] in
theorem same_line (R : OrdinaryReps U t I) (e : f t = s)
    (h : ∀ a b : U, ∀ v : N, f a.val * s = f b.val * s * v.val →
      ∃ w : U, a.val * t = b.val * t * w.val)
    (i j : I) (v : N) (he : f (R.line i) = f (R.line j) * v.val) : i = j := by
  simp only [OrdinaryReps.line,map_mul,e] at he
  obtain ⟨w,hw⟩ := h _ _ v he
  exact R.unique _ _ w hw

theorem promote (R : OrdinaryReps U t I) (T : OrdinaryReps N s B)
    (e : f t = s) (c : Fintype.card I = Fintype.card B)
    (incl : ∀ a : U, f a.val ∈ N)
    (h : ∀ a b : U, ∀ v : N, f a.val * s = f b.val * s * v.val →
      ∃ w : U, a.val * t = b.val * t * w.val) :
    ∃ E : OrdinaryReps N s I, ∀ i, E.line i = f (R.line i) := by
  let a (i : I) : N := ⟨_,incl (R.c i)⟩
  have eq (i : I) : (a i).val * s = f (R.line i) := by rw [OrdinaryReps.line,map_mul,e]
  choose g v hg using fun i ↦ T.cover (a i)
  have hv (i : I) : f (R.line i) = T.line (g i) * (v i).val := (eq i).symm.trans (hg i)
  have hi : Function.Injective g := by
    intro i j he
    apply same_line R e h i j ((v j)⁻¹ * v i)
    rw [hv,hv,he,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left]
  have hs := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,c⟩).2
  refine ⟨⟨a,?_,?_⟩,eq⟩
  · intro u
    obtain ⟨b,d,hd⟩ := T.cover u
    obtain ⟨i,rfl⟩ := hs b
    exact ⟨i,(v i)⁻¹*d,by rw [hg,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,
      mul_inv_cancel_left,hd]⟩
  · intro i j u he
    rw [eq,eq] at he
    exact same_line R e h i j u he

end BUFM.Control

end
end


-- Positive.AtlasRegular
section



/-! # Regularity on kernel invariants in every characteristic zero representation -/
noncomputable section
namespace BUFM.Control
open Module Iwahori Diagonal Adeles
universe u v w
set_option maxHeartbeats 1200000

variable {F V Y W G D I : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Group W] [Group G] [CommGroup D] {N : Subgroup G} {χ : N →* D}
    {L : Length W} {T : W → Module.End F V} {p j : ℕ}

open Iwahori.Alcove Common Jacquet
variable {J ι : Type u} [Fintype J] [DecidableEq J] [Fintype ι] [LinearOrder ι]
    {D₀ : N →* GroupOf (J × ι) (p^(2*j))} {m : (J → Element ι) →* G}
    {P : Parameters J F p j} {r : G →* Module.End F V} {v : V} [Fact p.Prime]
    [CharZero F] {X : J → Element ι}

theorem Panel.Atlas.regular [Fintype I] (A : Atlas P D₀ m) (hj : 0 < j)
    (R : OrdinaryReps (kernelGroup D₀) (m X) I)
    (h : FixedKernel D₀ r v) (hv : positiveSum r R v = 0) : v = 0 := by
  let Q := cosets G D₀.ker
  have hk : Kernel Q D₀ := Kernel.of_by (cosets_by G D₀.ker)
  obtain ⟨d,hd⟩ := inverse_action hk A.onto
  have hi := (A.action hk hd).regular hj (A.coordinates hk hd).roots X
  exact kernel_test hk ((A.action hk hd).reps X) hi R h hv

variable {B : Type u} [AddCommGroup B] [Module F B] {e : B →ₗ[F] V}

theorem Panel.Atlas.unit [Fintype I] [FiniteDimensional F B] (A : Atlas P D₀ m)
    (hj : 0 < j) (R : OrdinaryReps (kernelGroup D₀) (m X) I)
    (hi : Function.Injective e) (hf : ∀ x, FixedKernel D₀ r (e x))
    (a : Module.End F B) (ha : ∀ x, positiveSum r R (e x) = e (a x)) : IsUnit a := by
  apply (Module.End.isUnit_iff a).mpr
  suffices hin : Function.Injective a from ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩
  apply (injective_iff_map_eq_zero a).mpr
  intro x hx
  have hz := A.regular hj R (hf x) (by rw [ha,hx,map_zero])
  exact hi (hz.trans e.map_zero.symm)

end BUFM.Control

end
end


-- Positive.FlagPivots
section


/-! # The first intersection with a new step determines the pivot -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000

variable {ι K V : Type u} [LinearOrder ι] [Field K] [AddCommGroup V] [Module K V]
    {a b : Basis ι K V} {x y : V} {i j l : ι}

variable [Fintype ι] {f g : ι → Submodule K V}

omit [Fintype ι] in
theorem step.ne (hx : step f i x) : x ≠ 0 := fun h ↦ hx.2 (h.symm ▸ (earlier f i).zero_mem)

omit [Fintype ι] in
theorem step.move (hx : step (flag b) i x) (hy : y ∈ earlier (flag b) i) (c : K) :
    step (flag b) i (x - c • y) := by
  have t := (earlier (flag b) i).smul_mem c hy
  refine ⟨(flag b i).sub_mem hx.1 (early_le b _ t),?_⟩
  intro u
  exact hx.2 (by simpa only [sub_add_cancel] using (earlier (flag b) i).add_mem u t)

omit [Fintype ι] in
theorem step.exists (b : Basis ι K V) (hx : x ≠ 0) : ∃ i, step (flag b) i x := by
  have h : (b.repr x).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty,Ne,Finsupp.support_eq_empty]
    exact fun t ↦ hx (b.repr.injective (t.trans (map_zero _).symm))
  obtain ⟨k,hk,m⟩ := (b.repr x).support.exists_max_image id h
  exact ⟨k,on_step.mpr ⟨at_most.mpr (fun t e ↦ m t (Finsupp.mem_support_iff.mpr e)),
    Finsupp.mem_support_iff.mp hk⟩⟩

def Pivot (f g : ι → Submodule K V) (j i : ι) : Prop :=
  (∃ x, x ∈ f i ∧ step g j x) ∧ ∀ l, (∃ x, x ∈ f l ∧ step g j x) → i ≤ l

omit [Fintype ι] in
theorem Pivot.unique {i' : ι} (h : Pivot f g j i) (h' : Pivot f g j i') :
    i = i' := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

theorem pivot_exists (a b : Basis ι K V) (j : ι) : ∃ i, Pivot (flag a) (flag b) j i := by
  classical
  let s := univ.filter fun i ↦ ∃ x, x ∈ flag a i ∧ step (flag b) j x
  obtain ⟨l,hl⟩ := step.exists a (self_step b j).ne
  obtain ⟨i,hi,h⟩ := s.exists_min_image id ⟨l,mem_filter.mpr
    ⟨mem_univ _,b j,hl.1,self_step b j⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun k t ↦ h k (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

omit [Fintype ι] in
theorem Pivot.not_earlier (h : Pivot (flag a) g j i) (hx : step g j x) :
    x ∉ earlier (flag a) i := by
  intro t
  obtain ⟨k,hk⟩ := step.exists a hx.ne
  exact not_lt_of_ge (h.2 k ⟨_,hk.1,hx⟩) (before.mp t _ (on_step.mp hk).2)

omit [Fintype ι] in
theorem Pivot.realize (h : Pivot (flag a) g j i) :
    ∃ x, step (flag a) i x ∧ step g j x := by
  obtain ⟨x,hx,hy⟩ := h.1
  exact ⟨x,⟨hx,h.not_earlier hy⟩,hy⟩

omit [Fintype ι] in
theorem Pivot.distinct (h : Pivot (flag a) (flag b) j i)
    (h' : Pivot (flag a) (flag b) l i) (t : j < l) : False := by
  obtain ⟨x,hx,hb⟩ := h.realize
  obtain ⟨y,hy,hc⟩ := h'.realize
  obtain ⟨c,e⟩ := subtract_column hy.1 hx
  have d : x ∈ earlier (flag b) l :=
    (show flag b j ≤ earlier (flag b) l from
      le_iSup₂ (f:=fun j (_ : j < l) ↦ flag b j) j t) hb.1
  exact h'.not_earlier (hc.move d c) e

end BUFM.Control.Positions

end
end


-- Positive.FlagElimination
section


/-! # Changing a flag basis by triangular column operations -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000

variable {ι K V : Type u} [LinearOrder ι] [Field K] [AddCommGroup V] [Module K V]
    {a b : Basis ι K V} {x y : V} {i j l : ι}

variable [Fintype ι] {f g : ι → Submodule K V}

variable {v : ι → V}

theorem initial_span (h : ∀ i, step (flag b) i (v i)) (i : ι) :
    span K (v '' Set.Iic i) = flag b i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact flag_le b hj (h j).1
    intro x hx
    obtain ⟨c,hc⟩ := subtract_column hx (h i)
    have t : earlier (flag b) i ≤ span K (v '' Set.Iic i) := by
      apply iSup₂_le
      intro j hj
      rw [← ih j hj]
      exact span_mono (Set.image_mono fun _ g ↦ le_trans g (le_of_lt hj))
    have u := (span K (v '' Set.Iic i)).smul_mem c (subset_span ⟨i,le_rfl,rfl⟩)
    simpa only [sub_add_cancel] using (span K (v '' Set.Iic i)).add_mem (t hc) u

theorem spans (h : ∀ i, step (flag b) i (v i)) :
    ⊤ ≤ span K (Set.range v) := by
  rw [← b.span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have t := (self_step b i).1
  rw [← initial_span h] at t
  exact span_mono (Set.image_subset_range _ _) t

def adapted (h : ∀ i, step (flag b) i (v i)) : Basis ι K V :=
  basisOfTopLeSpanOfCardEqFinrank v (spans h) (finrank_eq_card_basis b).symm

@[simp] theorem adapted_coe (h : ∀ i, step (flag b) i (v i)) : ⇑(adapted h) = v :=
  coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

theorem same_flag (h : ∀ i, step (flag b) i (v i)) : flag (adapted h) = flag b := by
  funext i
  rw [flag,adapted_coe,initial_span h]

end BUFM.Control.Positions

end
end


-- Positive.FlagPermutation
section


/-! # A basis simultaneously adapted to two flags and the resulting permutation -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000

variable {ι K V : Type u} [LinearOrder ι] [Field K] [AddCommGroup V] [Module K V]
    {a b : Basis ι K V} {x y : V} {i j l : ι}

variable [Fintype ι] {f g : ι → Submodule K V}

def Together (f g : ι → Submodule K V) (σ : Equiv.Perm ι) : Prop :=
  ∃ c : Basis ι K V, flag c = f ∧ flag (c.reindex σ.symm) = g

theorem pivot_permutation (a b : Basis ι K V) :
    ∃ σ : Equiv.Perm ι, ∀ i, Pivot (flag a) (flag b) i (σ i) := by
  choose s hs using pivot_exists a b
  have hi : Function.Injective s := by
    intro i j h
    have e : Pivot (flag a) (flag b) j (s i) := h.symm ▸ hs j
    exact le_antisymm (le_of_not_gt (e.distinct (hs i))) (le_of_not_gt ((hs i).distinct e))
  exact ⟨Equiv.ofBijective s ⟨hi,Finite.surjective_of_injective hi⟩,hs⟩

theorem together (a b : Basis ι K V) :
    ∃ σ, Together (flag a) (flag b) σ := by
  obtain ⟨σ,hσ⟩ := pivot_permutation a b
  choose v ha hb using fun i ↦ (hσ i).realize
  have e (i : ι) : step (flag a) i ((v ∘ σ.symm) i) := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using ha (σ.symm i)
  have t : (adapted e).reindex σ.symm = adapted hb := by
    apply DFunLike.coe_injective
    change ⇑((adapted e).reindex σ.symm) = ⇑(adapted hb)
    rw [Basis.coe_reindex,adapted_coe,adapted_coe]
    funext i
    simp
  exact ⟨σ,adapted e,same_flag e,t.symm ▸ same_flag hb⟩

omit [Fintype ι] in
theorem Together.pivot {σ : Equiv.Perm ι} (h : Together f g σ) (j : ι) :
    Pivot f g j (σ j) := by
  obtain ⟨b,rfl,rfl⟩ := h
  refine ⟨⟨_,?_,self_step _ j⟩,?_⟩
  · rw [Basis.reindex_apply,Equiv.symm_symm]
    exact (self_step b (σ j)).1
  rintro l ⟨x,hx,t⟩
  have h := (on_step.mp t).2
  rw [Basis.repr_reindex_apply,Equiv.symm_symm] at h
  exact at_most.mp hx _ h

omit [Fintype ι] in
theorem Together.unique {σ τ : Equiv.Perm ι} (h : Together f g σ) (k : Together f g τ) :
    σ = τ := Equiv.ext fun i ↦ (h.pivot i).unique (k.pivot i)

end BUFM.Control.Positions

end
end


-- Positive.FlagTransport
section


/-! # Relative position under simultaneous changes of basis -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000

variable {ι K V : Type u} [LinearOrder ι] [Field K] [AddCommGroup V] [Module K V]
    {a b : Basis ι K V} {x y : V} {i j l : ι}

variable {f g : ι → Submodule K V} {σ : Equiv.Perm ι}

theorem map_flag {c : Basis ι K V} {v : V →ₗ[K] V} (h : ∀ i, v (b i) = c i) (i : ι) :
    (flag b i).map v = flag c i := by
  rw [flag,flag,map_span,← Set.image_comp,show v ∘ b = c from funext h]

theorem Together.move (h : Together f g σ) (u : V ≃ₗ[K] V) :
    Together (fun i ↦ (f i).map u.toLinearMap) (fun i ↦ (g i).map u.toLinearMap) σ := by
  obtain ⟨b,rfl,rfl⟩ := h
  refine ⟨b.map u,?_,?_⟩
  · exact funext fun i ↦ (map_flag (fun j ↦ (b.map_apply u j).symm) i).symm
  funext i
  symm
  apply map_flag
  intro j
  simp [Basis.reindex_apply]

omit [LinearOrder ι] in
theorem basis_transform (b c : Basis ι K V) :
    ∃ u : V ≃ₗ[K] V, ∀ i, u (b i) = c i :=
  ⟨b.equiv c (Equiv.refl _),fun i ↦ b.equiv_apply i c (Equiv.refl _)⟩

theorem Together.orbit (h : Together (flag b) f σ) :
    ∃ u : V ≃ₗ[K] V, (∀ i, (flag b i).map u.toLinearMap = flag b i) ∧
      ∀ i, (flag (b.reindex σ.symm) i).map u.toLinearMap = f i := by
  obtain ⟨c,ec,ed⟩ := h
  obtain ⟨u,hu⟩ := basis_transform b c
  refine ⟨u,fun i ↦ (map_flag (v:=u.toLinearMap) hu i).trans (congrFun ec i),?_⟩
  intro i
  rw [← ed]
  apply map_flag
  intro j
  simp [Basis.reindex_apply,hu]

variable {H : Type u} [Group H]

def linearAction (r : H →* Module.End K V) (g : H) : V ≃ₗ[K] V :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (r.toHomUnits g)

theorem linearAction_val (r : H →* Module.End K V) (g : H) :
    (linearAction r g).toLinearMap = r g := rfl

end BUFM.Control.Positions

end
end


-- Positive.ResidueFlags
section



/-! # Action on the product of the complete flag varieties -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000


open Patch
variable {G J H ι : Type u} [Group G] [Group H] [LinearOrder ι] [Fintype ι]
    {K : J → Type u} [∀ j, Field (K j)]
    {r : ∀ j, H →* Module.End (K j) (ι → K j)}

@[ext] structure Variety (r : ∀ j, H →* Module.End (K j) (ι → K j)) where
  chain : ∀ j, ι → Submodule (K j) (ι → K j)
  is_flag : ∃ b : AllBases K ι, chain = initialFlag b

namespace Variety

omit [Fintype ι] in
theorem injective (r : ∀ j, H →* Module.End (K j) (ι → K j)) :
    Function.Injective (chain (r:=r)) := fun _ _ ↦ Variety.ext

instance [Fintype J] [∀ j, Fintype (K j)] : Fintype (Variety r) :=
  letI := Finite.of_injective _ (injective r)
  Fintype.ofFinite _

def fromBasis (r : ∀ j, H →* Module.End (K j) (ι → K j)) (b : AllBases K ι) :
    Variety r := ⟨_,b,rfl⟩

def standard (r : ∀ j, H →* Module.End (K j) (ι → K j)) : Variety r :=
  fromBasis r fun j ↦ Pi.basisFun (K j) ι

def move (h : H) (z : Variety r) : Variety r where
  chain j i := (z.chain j i).map (r j h)
  is_flag := by
    obtain ⟨b,hb⟩ := z.is_flag
    refine ⟨fun j ↦ (b j).map (linearAction (r j) h),?_⟩
    funext j i
    rw [hb]
    exact map_flag (b:=b j) (c:=(b j).map (linearAction (r j) h))
      (v:=r j h) (fun l ↦ (Basis.map_apply (b j) (linearAction (r j) h) l).symm) i

instance : MulAction H (Variety r) where
  smul := move
  one_smul z := by
    apply Variety.ext
    funext j i
    change (z.chain j i).map (r j 1) = _
    rw [map_one,Module.End.one_eq_id,Submodule.map_id]
  mul_smul a b z := by
    apply Variety.ext
    funext j i
    change (z.chain j i).map (r j (a*b)) =
      ((z.chain j i).map (r j b)).map (r j a)
    rw [map_mul,Module.End.mul_eq_comp,Submodule.map_comp]

omit [Fintype ι] in
theorem action (h : H) (z : Variety r) (j : J) (i : ι) :
    (h • z).chain j i = (z.chain j i).map (r j h) := rfl

def restrict (U : Subgroup H) :
    FlagAction (fun j ↦ (r j).comp U.subtype) (Variety r) where
  flag := chain
  complete b := ⟨fromBasis r b,rfl⟩
  injective := injective r
  action _ _ _ _ := rfl

end Variety

end BUFM.Control.Positions

end
end


-- Positive.RelativePosition
section


/-! # The simultaneous relative position of two residue flags -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000


open Patch
variable {G J H ι : Type u} [Group G] [Group H] [LinearOrder ι] [Fintype ι]
    {K : J → Type u} [∀ j, Field (K j)]
    {r : ∀ j, H →* Module.End (K j) (ι → K j)}

namespace Variety
variable {z y : Variety r} {σ : WeylGroup J ι}

theorem exists_position (z y : Variety r) :
    ∃ σ : WeylGroup J ι, ∀ j, Together (z.chain j) (y.chain j) (σ j) := by
  obtain ⟨a,ha⟩ := z.is_flag
  obtain ⟨b,hb⟩ := y.is_flag
  rw [ha,hb]
  exact Classical.skolem.mp (fun j ↦ together (a j) (b j))

def relative (z y : Variety r) : WeylGroup J ι := Classical.choose (exists_position z y)

theorem simultaneous (z y : Variety r) (j : J) :
    Together (z.chain j) (y.chain j) (relative z y j) :=
  Classical.choose_spec (exists_position z y) j

theorem equal (h : ∀ j, Together (z.chain j) (y.chain j) (σ j)) : relative z y = σ :=
  funext fun j ↦ (simultaneous _ _ _).unique (h j)

theorem stable (g : H) (z y : Variety r) : relative (g • z) (g • y) = relative z y :=
  equal fun j ↦ (simultaneous z y j).move (linearAction (r j) g)

def Lifts (r : ∀ j, H →* Module.End (K j) (ι → K j)) : Prop :=
  ∀ u : ∀ j, (ι → K j) ≃ₗ[K j] (ι → K j), ∃ h : H, ∀ j, r j h = (u j).toLinearMap

def Permutes (r : ∀ j, H →* Module.End (K j) (ι → K j)) (h : H)
    (σ : WeylGroup J ι) : Prop :=
  ∀ j i, (r j h) (Pi.basisFun (K j) ι i) = Pi.basisFun (K j) ι (σ j i)

theorem transitive (h : Lifts r) (z : Variety r) : ∃ g : H, g • standard r = z := by
  obtain ⟨b,hb⟩ := z.is_flag
  choose u hu using fun j ↦ basis_transform (Pi.basisFun (K j) ι) (b j)
  obtain ⟨g,hg⟩ := h u
  refine ⟨g,Variety.ext ?_⟩
  funext j i
  rw [action,hb,hg]
  exact map_flag (v:=(u j).toLinearMap) (hu j) i

theorem permuted {h : H} (e : Permutes r h σ) (j : J) :
    (h • standard r).chain j = flag ((Pi.basisFun (K j) ι).reindex (σ j).symm) := by
  funext i
  rw [action]
  apply map_flag (b:=Pi.basisFun (K j) ι)
  intro l
  rw [e,Basis.reindex_apply,Equiv.symm_symm]

theorem relative_perm {h : H} (e : Permutes r h σ) :
    relative (standard r) (h • standard r) = σ :=
  equal fun j ↦ ⟨Pi.basisFun (K j) ι,rfl,(permuted e j).symm⟩

end Variety
end BUFM.Control.Positions

end
end


-- Positive.PositionOrbit
section



/-! # The stabilizer orbit of a relative position -/
noncomputable section
namespace BUFM.Control.Positions
open Module Submodule Finset
universe u v w
set_option maxHeartbeats 260000


open Patch
variable {G J H ι : Type u} [Group G] [Group H] [LinearOrder ι] [Fintype ι]
    {K : J → Type u} [∀ j, Field (K j)]
    {r : ∀ j, H →* Module.End (K j) (ι → K j)}

namespace Variety
variable {z y : Variety r} {σ : WeylGroup J ι}

theorem orbit (u : Lifts r) {h : H} (e : Permutes r h σ) (z : Variety r) :
    relative (standard r) z = σ ↔
      ∃ g : H, g • standard r = standard r ∧ (g*h) • standard r = z := by
  constructor
  · intro t
    have w (j : J) : Together (flag (Pi.basisFun (K j) ι)) (z.chain j) (σ j) := by
      rw [← t]
      exact simultaneous (standard r) z j
    choose f hf hf' using fun j ↦ (w j).orbit
    obtain ⟨g,hg⟩ := u f
    refine ⟨g,Variety.ext ?_,Variety.ext ?_⟩
    · funext j i
      rw [action,hg]
      exact hf j i
    funext j i
    rw [mul_smul,action,permuted e,hg]
    exact hf' j i
  · rintro ⟨g,hg,rfl⟩
    rw [mul_smul,← relative_perm e]
    exact (congrArg (fun y ↦ relative y (g • h • standard r)) hg.symm).trans
      (stable _ _ _)

theorem cell {U B : Subgroup G} {r : ∀ j, B →* Module.End (K j) (ι → K j)}
    (u : Lifts r) {h : B} (e : Permutes r h σ) (l : U ≤ B)
    (v : ∀ g : B, g • standard r = standard r ↔ g.val ∈ U) :
    Cell U B (standard r) h (fun z ↦ relative (standard r) z = σ) :=
  ⟨l,v,orbit u e⟩

end Variety
end BUFM.Control.Positions

end
end


-- Positive.HyperspecialEntry
section



/-! # Reduction of the integral lattice and the upper triangular criterion -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

variable {A B : (Matrix ι ι P.F)ˣ}

open Positions
variable {D : Matrix ι ι P.O}

omit [Fintype ι] in
theorem unit_iff (d : P.O) : P.unitEntry d.val ↔ P.red d ≠ 0 := by
  constructor
  · rintro ⟨a,ha⟩
    rw [show d = a.val from Subtype.ext ha]
    exact (P.residueUnits a).ne_zero
  intro e
  obtain ⟨a,t⟩ := P.unit d e
  exact ⟨a,congrArg Subtype.val t.symm⟩

theorem invertible (h : IsUnit (P.red.mapMatrix D)) : IsUnit D := by
  rw [isUnit_iff_isUnit_det] at *
  apply P.unit
  rw [RingHom.map_det]
  exact h.ne_zero

theorem integral_matrix (ha : P.ordinary A) :
    ∃ D : Matrix ι ι P.O, P.O.subtype.mapMatrix D = A.val := by
  have h (i j : ι) : A.val i j ∈ P.O := by
    rw [← layer_plain]
    exact layer_mono (by unfold Iwahori.Alcove.depth;split <;> decide) (ha.2 _ _)
  exact ⟨Matrix.of fun i j ↦ ⟨_,h i j⟩,rfl⟩

theorem diag_nonzero (h : (P.red.mapMatrix D).BlockTriangular id) :
    IsUnit (P.red.mapMatrix D) ↔ ∀ i, P.red (D i i) ≠ 0 := by
  rw [isUnit_iff_isUnit_det,det_of_upperTriangular h,isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,true_implies]
  rfl

theorem upper_iff (h : P.O.subtype.mapMatrix D = A.val) :
    P.ordinary A ↔ (P.red.mapMatrix D).BlockTriangular id ∧ IsUnit D := by
  have e (i j : ι) : A.val i j = (D i j).val := congrArg (fun M ↦ M i j) h.symm
  constructor
  · intro t
    have u : (P.red.mapMatrix D).BlockTriangular id := by
      intro i j hj
      change j < i at hj
      change P.red (D i j) = 0
      rw [P.kernel]
      simpa only [layer,e,Iwahori.Alcove.depth,if_pos hj,zpow_one] using t.2 i j
    refine ⟨u,invertible ((diag_nonzero u).mpr fun i ↦ (unit_iff _).mp ?_)⟩
    rw [← e]
    exact t.1 _
  rintro ⟨u,v⟩
  constructor
  · intro i
    rw [e,unit_iff]
    exact (diag_nonzero u).mp (v.map P.red.mapMatrix) i
  intro i j
  rw [e,Iwahori.Alcove.depth]
  split
  · rename_i hj
    have t : P.red (D i j) = 0 := u hj
    simpa only [layer,zpow_one] using (P.kernel _).mp t
  rw [layer_plain]
  exact (D i j).property

end Place
end BUFM.Control.Panel

end
end


-- Positive.HyperspecialReduction
section


/-! # The compact subgroup and its surjective residue action -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

variable {A B : (Matrix ι ι P.F)ˣ}

open Positions
variable {D : Matrix ι ι P.O}

def embedGL (P : Place.{u}) : (Matrix ι ι P.O)ˣ →* (Matrix ι ι P.F)ˣ :=
  Units.map P.O.subtype.mapMatrix.toMonoidHom

def redGL (P : Place.{u}) : (Matrix ι ι P.O)ˣ →* (Matrix ι ι P.K)ˣ :=
  Units.map P.red.mapMatrix.toMonoidHom

theorem embedded (P : Place.{u}) : Function.Injective (P.embedGL (ι:=ι)) := by
  intro A B h
  apply Units.ext
  exact Matrix.map_injective (f:=P.O.subtype) Subtype.val_injective
    (congrArg Units.val h)

theorem red_onto (P : Place.{u}) : Function.Surjective (P.redGL (ι:=ι)) := by
  intro A
  choose D hD using fun i j ↦ P.onto (A.val i j)
  let B : Matrix ι ι P.O := Matrix.of D
  have h : P.red.mapMatrix B = A.val := Matrix.ext hD
  obtain ⟨v,rfl⟩ := invertible (D:=B) (by rw [h];exact A.isUnit)
  exact ⟨v,Units.ext h⟩

def hyp (P : Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :=
  (P.embedGL (ι:=ι)).range

def integralEquiv (P : Place.{u}) :
    (Matrix ι ι P.O)ˣ ≃* P.hyp ι :=
  MulEquiv.ofBijective P.embedGL.rangeRestrict
    ⟨fun _ _ h ↦ P.embedded (congrArg Subtype.val h),P.embedGL.rangeRestrict_surjective⟩

def reduction (P : Place.{u}) : P.hyp ι →* (Matrix ι ι P.K)ˣ :=
  P.redGL.comp P.integralEquiv.symm.toMonoidHom

theorem reduce_onto (P : Place.{u}) : Function.Surjective (P.reduction (ι:=ι)) :=
  P.red_onto.comp P.integralEquiv.symm.surjective

theorem include_ordinary (ha : P.ordinary A) : A ∈ P.hyp ι := by
  obtain ⟨D,h⟩ := integral_matrix ha
  obtain ⟨v,rfl⟩ := ((upper_iff h).mp ha).2
  exact ⟨v,Units.ext h⟩

theorem reduction_entry (g : P.hyp ι) (i j : ι) (r : P.O)
    (h : g.val.val i j = r.val) : (P.reduction g).val i j = P.red r := by
  obtain ⟨D,rfl⟩ := P.integralEquiv.surjective g
  change (P.redGL (P.integralEquiv.symm (P.integralEquiv D))).val i j = _
  rw [MulEquiv.symm_apply_apply]
  exact congrArg P.red (show D.val i j = r from Subtype.ext h)

theorem reduction_criterion (g : P.hyp ι) :
    P.ordinary g.val ↔ (P.reduction g).val.BlockTriangular id := by
  obtain ⟨D,rfl⟩ := P.integralEquiv.surjective g
  change P.ordinary (P.embedGL D) ↔
    (P.redGL (P.integralEquiv.symm (P.integralEquiv D))).val.BlockTriangular id
  rw [MulEquiv.symm_apply_apply,upper_iff (A:=P.embedGL D) (P:=P) (D:=D.val) rfl,
    and_iff_left D.isUnit]
  rfl

end Place
end BUFM.Control.Panel

end
end
