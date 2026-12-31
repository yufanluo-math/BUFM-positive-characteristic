import CoreBatch00243
import BUFM.Cosets
import BUFM.UnitDirections
import BUFM.AbelianTorsion


-- Positive.SphericalCells
section


/-! # Counting the cells in the minuscule spherical operator -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Fintype k]
    {F : Type w} [Field F] {w : Fˣ} {J : Finset ι} {j : ℕ}

def free (J : Finset ι) := (J ×ˢ Jᶜ).filter (fun p ↦ p.1 < p.2)

theorem mem_free {x y : ι} : (x,y) ∈ free J ↔ (x ∈ J ∧ y ∉ J) ∧ x < y := by
  simp [free]

def exponent (J : Finset ι) : ℤ :=
  ((J.card * (Fintype.card ι-J.card) : ℕ) : ℤ) - 2*(free J).card

abbrev Places (ι : Type u) [Fintype ι] (j : ℕ) := ↥((univ : Finset ι).powersetCard j)
abbrev Digits (k : Type v) (J : Finset ι) := ↥(free J) → k
abbrev Chart (ι : Type u) [Fintype ι] [LinearOrder ι] (k : Type v) (j : ℕ) :=
  Σ J : Places ι j, Digits k J.val

omit [LinearOrder ι] in
theorem size (D : Places ι j) : D.val.card = j :=
  (mem_powersetCard.mp D.property).2

theorem count (k : Type v) [Fintype k] (J : Finset ι) :
    Fintype.card (Digits k J) = (Fintype.card k)^(free J).card := by
  rw [Fintype.card_fun,Fintype.card_coe]

theorem cancel (hq : w.val ^ 2 = (Fintype.card k : F)) (D : Places ι j) :
    (Fintype.card (Digits k D.val) : F) * w.val ^ exponent D.val =
      w.val ^ (j*(Fintype.card ι-j)) := by
  rw [count,Nat.cast_pow,← hq,← pow_mul,← zpow_natCast,← zpow_add₀ w.ne_zero,
    exponent,size,Nat.cast_mul, Nat.cast_ofNat,add_sub_cancel, zpow_natCast]

def value (w : Fˣ) (z : ι → F) (J : Finset ι) :=
  w.val ^ exponent J * ∏ i ∈ J, z i

theorem normalized (hq : w.val ^ 2 = (Fintype.card k : F)) (z : ι → F) (j : ℕ) :
    ∑ a : Chart ι k j, value w z a.1.val = sphericalValues w z j := by
  rw [Fintype.sum_sigma,sphericalValues,esymm_map_val,Finset.mul_sum]
  rw [Finset.sum_subtype _ (p:=fun J ↦ J ∈ (univ : Finset ι).powersetCard j)
    (fun _ ↦ Iff.rfl)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,value,← mul_assoc,cancel hq]

end BUFM.Isobaric.Chamber

end
end


-- Positive.PivotRestriction
section


/-! # Pivot coordinates of a subspace of the residue space -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

def Leading (x : ι → k) (i : ι) : Prop := x i ≠ 0 ∧ ∀ l, i < l → x l = 0

theorem leading_of_ne {α : Type*} [Fintype α] [LinearOrder α] {y : α → k}
    (hy : y ≠ 0) : ∃ i, Leading y i := by
  classical
  have : ∃ i, y i ≠ 0 := by simpa [funext_iff] using hy
  let s := univ.filter (fun i ↦ y i ≠ 0)
  have h : s.Nonempty := by simpa [s,Finset.Nonempty] using this
  refine ⟨s.max' h,(mem_filter.mp (s.max'_mem h)).2,fun l hl ↦ ?_⟩
  by_contra hn
  exact (not_le.mpr hl) (s.le_max' l (mem_filter.mpr ⟨mem_univ _,hn⟩))

def pivots (V : Submodule k (ι → k)) : Finset ι := by
  classical
  exact univ.filter (fun i ↦ ∃ x ∈ V, Leading x i)

theorem at_pivot : i ∈ pivots V ↔ ∃ x ∈ V, Leading x i := by
  classical
  simp only [pivots,mem_filter,mem_univ,true_and]

def coordinates (V : Submodule k (ι → k)) : V →ₗ[k] (↥(pivots V) → k) :=
  (LinearMap.funLeft k k Subtype.val).comp V.subtype

theorem determined (V : Submodule k (ι → k)) : Function.Injective (coordinates V) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra h
  obtain ⟨i,hi⟩ := leading_of_ne (show v.val ≠ 0 from fun h' ↦ h (Subtype.ext h'))
  exact hi.1 (congrFun hv ⟨i,at_pivot.mpr ⟨v.val,v.property,hi⟩⟩)

theorem solve_leading {i : ↥(pivots V)} {y : ↥(pivots V) → k} (h : Leading y i) :
    ∃ x, coordinates V x = y := by
  induction i using WellFoundedLT.induction generalizing y with
  | ind i ih =>
    obtain ⟨v,hv,h₀,h₁⟩ := at_pivot.mp i.property
    let t : V := (y i / v i.val) • (⟨v,hv⟩ : V)
    let r := y - coordinates V t
    have zero (l : ↥(pivots V)) (hl : i ≤ l) : r l = 0 := by
      change y l - y i / v i.val * v l.val = 0
      rcases hl.eq_or_lt with e|e
      · rw [← e,div_mul_cancel₀ _ h₀,sub_self]
      rw [h.2 _ e,h₁ _ e,mul_zero,sub_self]
    by_cases he : r = 0
    · exact ⟨t,(sub_eq_zero.mp he).symm⟩
    obtain ⟨l,hl⟩ := leading_of_ne he
    obtain ⟨x,hx⟩ := ih l (lt_of_not_ge (fun H ↦ hl.1 (zero _ H))) hl
    exact ⟨x+t,by rw [map_add,hx,sub_add_cancel]⟩

theorem onto (V : Submodule k (ι → k)) : Function.Surjective (coordinates V) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0,(map_zero _).trans hy.symm⟩
  obtain ⟨i,hi⟩ := leading_of_ne hy
  exact solve_leading hi

def identify (V : Submodule k (ι → k)) : V ≃ₗ[k] (↥(pivots V) → k) :=
  LinearEquiv.ofBijective (coordinates V) ⟨determined V,onto V⟩

theorem dimension (V : Submodule k (ι → k)) : Module.finrank k V = (pivots V).card := by
  rw [(identify V).finrank_eq,Module.finrank_pi,Fintype.card_coe]

end BUFM.Isobaric.Chamber

end
end


-- Positive.EchelonGraph
section


/-! # Reduced columns and graphs over the free coordinates -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

variable {z z' : Digits k J}

def entry (z : Digits k J) : Matrix ι ι k :=
  Matrix.of (fun i l ↦ if h : (i,l) ∈ free J then z ⟨(i,l),h⟩ else 0)

theorem entry_free (z : Digits k J) (h : (i,l) ∈ free J) :
    entry z i l = z ⟨(i,l),h⟩ := dif_pos h

theorem entry_of_nonzero (h : entry z i l ≠ 0) : (i ∈ J ∧ l ∉ J) ∧ i < l := by
  by_contra hn
  exact h (dif_neg (mt mem_free.mp hn))

def graph (z : Digits k J) : Submodule k (ι → k) where
  carrier := {x | ∀ i ∈ J, x i = (entry z *ᵥ x) i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,mulVec_add,Pi.add_apply]
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply,hx i hi,mulVec_smul,Pi.smul_apply]

def column (z : Digits k J) (l : ι) : ι → k := fun i ↦ entry z i l + (Pi.single l 1 : ι → k) i

theorem on_fixed (z : Digits k J) (l : ι) (hi : i ∉ J) :
    column z l i = if i = l then 1 else 0 := by
  have h : entry z i l = 0 := by
    by_contra he
    exact hi (entry_of_nonzero he).1.1
  rw [column,h,zero_add,Pi.single_apply]

theorem read_column (z z' : Digits k J) (l i : ι) :
    (entry z *ᵥ column z' l) i = entry z i l := by
  rw [mulVec,dotProduct,Finset.sum_eq_single l]
  · by_cases h : l ∈ J
    · have e : entry z i l = 0 := by
        by_contra he
        exact (entry_of_nonzero he).1.2 h
      rw [e,zero_mul]
    rw [on_fixed _ _ h,if_pos rfl,mul_one]
  · intro a _ ha
    by_cases h : entry z i a = 0
    · rw [h,zero_mul]
    rw [on_fixed _ _ (entry_of_nonzero h).1.2,if_neg ha,mul_zero]
  simp

theorem column_mem (z : Digits k J) (hl : l ∉ J) : column z l ∈ graph z := by
  intro i hi
  rw [read_column,column,Pi.single_apply,if_neg (show i ≠ l from fun e ↦ hl (e ▸ hi)),add_zero]

end BUFM.Isobaric.Chamber

end
end


-- Positive.EchelonPivots
section


/-! # The intrinsic pivot set and uniqueness of free coordinates -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

variable {z z' : Digits k J}

theorem graph_pivots (z : Digits k J) : pivots (graph z) = Jᶜ := by
  ext l
  rw [at_pivot,mem_compl]
  constructor
  · rintro ⟨x,hx,h₀,h₁⟩ hl
    apply h₀
    rw [hx l hl,mulVec,dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases he : entry z l i = 0
    · rw [he,zero_mul]
    rw [h₁ _ (entry_of_nonzero he).2,mul_zero]
  intro hl
  refine ⟨column z l,column_mem z hl,by rw [on_fixed z _ hl,if_pos rfl];exact one_ne_zero,
    fun i hi ↦ ?_⟩
  have e : entry z i l = 0 := by
    by_contra he
    exact (not_lt.mpr hi.le) (entry_of_nonzero he).2
  rw [column,e,zero_add,Pi.single_apply,if_neg hi.ne']

theorem graph_dim (z : Digits k J) : Module.finrank k (graph z) = Jᶜ.card := by
  rw [dimension,graph_pivots]

theorem same_graph (h : graph z = graph z') : z = z' := by
  funext ⟨⟨i,l⟩,ha⟩
  obtain ⟨⟨hi,hl⟩,hlt⟩ := mem_free.mp ha
  have hm := column_mem z' hl
  rw [← h] at hm
  have he := hm i hi
  rw [read_column,column,Pi.single_apply,if_neg hlt.ne,add_zero,entry_free z ha,
    entry_free z' ha] at he
  exact he.symm

def plane (a : Chart ι k j) := graph a.2

theorem unique : Function.Injective (plane (ι:=ι) (k:=k) (j:=j)) := by
  rintro ⟨J,z⟩ ⟨J',z'⟩ h
  change graph z = graph z' at h
  have e := congrArg pivots h
  rw [graph_pivots,graph_pivots] at e
  have : J = J' := Subtype.ext (compl_injective e)
  subst J'
  rw [same_graph h]

end BUFM.Isobaric.Chamber

end
end


-- Positive.EchelonBasis
section


/-! # Reduced pivot vectors by triangular elimination -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

variable {z z' : Digits k J}

def unitColumn (V : Submodule k (ι → k)) (l : ↥(pivots V)) : V :=
  (identify V).symm (Pi.single l 1)

theorem unit_read (V : Submodule k (ι → k)) (l : ↥(pivots V)) (hi : i ∈ pivots V) :
    (unitColumn V l).val i = if i = l.val then 1 else 0 := by
  have e := congrFun ((identify V).apply_symm_apply (Pi.single l 1)) ⟨i,hi⟩
  simp only [Pi.single_apply,Subtype.ext_iff] at e
  exact e

theorem unit_leads (V : Submodule k (ι → k)) (l : ↥(pivots V)) :
    Leading (unitColumn V l).val l.val := by
  have hn : (unitColumn V l).val l.val ≠ 0 := by rw [unit_read V _ l.property];simp
  obtain ⟨i,hi⟩ := leading_of_ne (show (unitColumn V l).val ≠ 0 from fun e ↦ hn (congrFun e _))
  have he : i = l.val := by
    by_contra h
    apply hi.1
    rw [unit_read V l (at_pivot.mpr ⟨_,(unitColumn V l).property,hi⟩), if_neg h]
  exact he ▸ hi

def readDigits (V : Submodule k (ι → k)) : Digits k (pivots V)ᶜ :=
  fun a ↦ (unitColumn V ⟨a.val.2,by simpa using (mem_free.mp a.property).1.2⟩).val a.val.1

theorem reduced (V : Submodule k (ι → k)) (l : ↥(pivots V)) :
    column (readDigits V) l.val = (unitColumn V l).val := by
  ext i
  by_cases h : i ∈ pivots V
  · rw [unit_read V _ h,on_fixed _ _ (by simpa using h)]
  have hn : i ≠ l.val := fun e ↦ h (e.symm ▸ l.property)
  rw [column,Pi.single_apply,if_neg hn,add_zero]
  rcases lt_or_gt_of_ne hn with hi|hi
  · rw [entry_free _ (mem_free.mpr ⟨⟨mem_compl.mpr h,by simp [l.property]⟩,hi⟩)]
    rfl
  rw [(unit_leads V l).2 i hi]
  by_contra he
  exact (not_lt.mpr hi.le) (entry_of_nonzero he).2

end BUFM.Isobaric.Chamber

end
end


-- Positive.EchelonChart
section


/-! # Coordinates for every residue subspace of fixed codimension -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

variable {z z' : Digits k J}

theorem cover (V : Submodule k (ι → k)) : graph (readDigits V) = V := by
  have h : (⊤ : Submodule k (↥(pivots V) → k)) ≤ (graph (readDigits V)).comap
      (V.subtype.comp (identify V).symm.toLinearMap) := by
    rw [← (Pi.basisFun k ↥(pivots V)).span_eq,Submodule.span_le]
    rintro x ⟨l,rfl⟩
    rw [Pi.basisFun_apply]
    change (unitColumn V l).val ∈ graph (readDigits V)
    rw [← reduced]
    exact column_mem _ (by simp)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    obtain ⟨y,hy⟩ := (identify V).symm.surjective ⟨x,hx⟩
    have hm : ((identify V).symm y).val ∈ graph (readDigits V) := h (show y ∈ (⊤ : Submodule k (↥(pivots V) → k)) from Submodule.mem_top)
    rwa [hy] at hm
  rw [graph_dim,compl_compl,dimension]

theorem exists_plane (h : Module.finrank k V + j = Fintype.card ι) :
    ∃ a : Chart ι k j, plane a = V := by
  have he : (pivots V)ᶜ.card = j := by
    rw [card_compl,← dimension,← h,Nat.add_sub_cancel_left]
  exact ⟨⟨⟨_,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩,readDigits V⟩,cover V⟩

def cells (ι : Type u) [Fintype ι] [LinearOrder ι] (k : Type v) [Field k] (j : ℕ) :
    Chart ι k j ≃ {V : Submodule k (ι → k) // Module.finrank k V + j = Fintype.card ι} :=
  Equiv.ofBijective (fun a ↦ ⟨plane a,by
    rw [plane,graph_dim]
    have h := a.1.val.card_compl_add_card
    rw [size] at h
    exact h⟩)
    ⟨fun _ _ e ↦ unique (congrArg Subtype.val e),fun V ↦
      (exists_plane V.property).imp fun _ e ↦ Subtype.ext e⟩

end BUFM.Isobaric.Chamber

end
end


-- Positive.EchelonTransport
section


/-! # Linear transformations of residue planes -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

variable {z z' : Digits k J}

variable {I : Finset ι} {g h : GL ι k} {W : Submodule k (ι → k)}

def move (g : GL ι k) (V : Submodule k (ι → k)) := V.map (toLin' g.val)

theorem move_one (V : Submodule k (ι → k)) : move 1 V = V := by
  rw [move,Units.val_one,toLin'_one,Submodule.map_id]

theorem move_mul (g h : GL ι k) (V : Submodule k (ι → k)) :
    move (g*h) V = move g (move h V) := by
  rw [move,Units.val_mul,toLin'_mul,Submodule.map_comp]
  rfl

theorem move_inv (g : GL ι k) : move g⁻¹ V = W ↔ V = move g W := by
  constructor
  · rintro rfl
    rw [← move_mul,mul_inv_cancel,move_one]
  rintro rfl
  rw [← move_mul,inv_mul_cancel,move_one]

theorem move_dim (g : GL ι k) (V : Submodule k (ι → k)) :
    Module.finrank k (move g V) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (toLin' g.val)
    (mulVec_injective_iff_isUnit.mpr g.isUnit) V).finrank_eq.symm

def flat (k : Type v) [Field k] (J : Finset ι) := graph (0 : Digits k J)

theorem mem_flat : x ∈ flat k J ↔ ∀ i ∈ J, x i = 0 := by
  have he : entry (0 : Digits k J) = 0 := by
    ext i l
    simp [entry]
  change (∀ i ∈ J, x i = (entry _ *ᵥ x) i) ↔ _
  rw [he,Matrix.zero_mulVec]
  rfl

theorem move_le : move g (flat k I) ≤ flat k J ↔
    ∀ i ∈ J, ∀ l ∉ I, g.val i l = 0 := by
  rw [move,Submodule.map_le_iff_le_comap]
  constructor
  · intro hm i hi l hl
    have hh : (Pi.single l 1 : ι → k) ∈ flat k I :=
      mem_flat.mpr fun a ha ↦ by rw [Pi.single_apply,if_neg (fun h : a = l ↦ hl (h ▸ ha))]
    have e := mem_flat.mp (Submodule.mem_comap.mp (hm hh)) i hi
    rw [toLin'_apply,mulVec_single_one,transpose_apply] at e
    exact e
  intro he x hx
  apply Submodule.mem_comap.mpr
  refine mem_flat.mpr fun i hi ↦ ?_
  rw [toLin'_apply,mulVec,dotProduct]
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l ∈ I
  · rw [mem_flat.mp hx _ hl,mul_zero]
  rw [he i hi l hl,zero_mul]

end BUFM.Isobaric.Chamber

end
end


-- Positive.GraphTranslation
section


/-! # Shears of the coordinate plane and the two containment tests -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

variable {z z' : Digits k J}

variable {I : Finset ι} {g h : GL ι k} {W : Submodule k (ι → k)}

theorem move_eq : move g V = W ↔ move g V ≤ W ∧ move g⁻¹ W ≤ V := by
  constructor
  · intro h
    exact ⟨h.le,((move_inv g).mpr h.symm).le⟩
  rintro ⟨h,h'⟩
  apply le_antisymm h
  have hm : move g (move g⁻¹ W) ≤ move g V := Submodule.map_mono h'
  rwa [← move_mul,mul_inv_cancel,move_one] at hm

theorem square_zero (z : Digits k J) : entry z * entry z = 0 := by
  ext i l
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases h : entry z i a = 0
  · rw [h,zero_mul]
  have he : entry z a l = 0 := by
    by_contra hn
    exact (entry_of_nonzero h).1.2 (entry_of_nonzero hn).1.1
  rw [he,mul_zero]

theorem shear_graph (h : g.val = 1 + entry z) : move g (flat k J) = graph z := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [move,Submodule.map_le_iff_le_comap]
    intro x hx
    apply Submodule.mem_comap.mpr
    intro i hi
    rw [toLin'_apply,h,add_mulVec,one_mulVec,Pi.add_apply,mem_flat.mp hx _ hi,zero_add,
      mulVec_add,mulVec_mulVec,square_zero,zero_mulVec,add_zero]
  rw [move_dim,flat,graph_dim,graph_dim]

end BUFM.Isobaric.Chamber

end
end


-- Positive.FlatOrbit
section



/-! # The action on coordinate subspaces -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Field k]
    {J : Finset ι} {i l : ι} {j : ℕ} {V : Submodule k (ι → k)} {x : ι → k}

variable {z z' : Digits k J}

variable {I : Finset ι} {g h : GL ι k} {W : Submodule k (ι → k)}

theorem flat_transitive (k : Type v) [Field k] (h : I.card = J.card) :
    ∃ g : GL ι k, move g (flat k I) = flat k J := by
  let e : ↥J ≃ ↥I := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,h])
  let s := Equiv.extendSubtype e
  refine ⟨⟨Pattern.perm s.symm,Pattern.perm s,Pattern.perm_reverse s.symm,
    Pattern.perm_reverse s⟩,Submodule.eq_of_le_of_finrank_eq (move_le.mpr ?_) ?_⟩
  · intro i hi l hl
    have hh : i ≠ s.symm l := by
      intro he
      exact hl ((show s i = l from s.eq_symm_apply.mp he) ▸ e.extendSubtype_mem i hi)
    exact if_neg hh
  rw [move_dim,flat,flat,graph_dim,graph_dim,card_compl,card_compl,h]

end BUFM.Isobaric.Chamber

end
end


-- Positive.MinusculeModulus
section


/-! # The Borel modulus and the number of free digits -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Fintype k]
    {F : Type w} [Field F] {w : Fˣ} {J : Finset ι} {j : ℕ}

def orderSum (o : ι → ℤ) : ℤ :=
  ∑ i, ∑ l, if i < l then o l - o i else 0

def mask (J : Finset ι) (i : ι) : ℤ := if i ∈ J then 1 else 0

def cross (J : Finset ι) (i l : ι) : ℤ :=
  if i ∈ J ∧ l ∉ J then 1 - 2 * (if i < l then 1 else 0) else 0

omit [Fintype ι] in
theorem oriented (J : Finset ι) (i l : ι) :
    (if i < l then mask J l - mask J i else 0) =
    (if i < l then cross J i l else 0) + (if i < l then cross J l i else 0) := by
  by_cases h : i < l
  · by_cases hi : i ∈ J <;> by_cases hl : l ∈ J <;>
      simp [mask,cross,h,hi,hl,not_lt.mpr h.le]
  simp [h]

theorem sum_oriented (J : Finset ι) :
    orderSum (mask J) = ∑ i, ∑ l, cross J i l := by
  simp_rw [orderSum,oriented,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i l ↦ if i < l then cross J l i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases lt_trichotomy i l with h|rfl|h
  · simp [h,not_lt.mpr h.le]
  · simp [cross]
  simp [h,not_lt.mpr h.le]

theorem count_oriented (J : Finset ι) : orderSum (mask J) = exponent J := by
  rw [sum_oriented,← Finset.sum_product' (f:=cross J)]
  have h : (∑ p ∈ (univ : Finset ι) ×ˢ univ, cross J p.1 p.2) =
      ∑ p ∈ J ×ˢ Jᶜ, (1 - 2 * (if p.1 < p.2 then 1 else 0) : ℤ) := by
    simp only [cross,← Finset.sum_filter]
    congr 1
    ext p
    simp
  rw [h,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,Finset.sum_boole,Finset.card_product,card_compl]
  rfl

end BUFM.Isobaric.Chamber

end
end


-- Positive.FreeLetters
section


/-! # The free characters in a local presentation -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C : Type u} [Group G] [TopologicalSpace G]
    {A : AtP p G} [CommGroup C] [Finite C]

abbrev FreeLetters (A : AtP p G) := {i : Letters A.H // i ≠ A.rel.torsion}

omit [Fact p.Prime] in
theorem letters_count (A : AtP p G) :
    Fintype.card A.FreeLetters = Fintype.card (Option (Fin A.D)) := by
  change Fintype.card {i : Letters A.H // ¬ i = A.rel.torsion} = _
  rw [Fintype.card_subtype_compl]
  simp [Letters,D]
  omega

omit [Fact p.Prime] in
theorem on_letters (A : AtP p G) (hc : IsPGroup p C) (y : A.FreeLetters → C) :
    ∃ f : A.Δ →* C, IsLocallyConstant f ∧ f A.tor = 1 ∧
      ∀ i : A.FreeLetters, f (A.x i.val) = y i := by
  let z (i : Letters A.H) := if h : i ≠ A.rel.torsion then y ⟨i,h⟩ else 1
  have hz : z A.rel.torsion = 1 := dif_neg (not_not.mpr rfl)
  obtain ⟨f,hf,he⟩ := A.pres.lift hc z (A.rel.word_diag z hz fun _ _ ↦ mul_comm _ _)
  refine ⟨f,hf,(he _).trans hz,?_⟩
  intro i
  rw [he]
  exact dif_pos i.property

end BUFM.Ordinary.AtP

end
end


-- Positive.UnitUniqueness
section


/-! # Uniqueness from free units and the unramified direction -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C : Type u} [Group G] [TopologicalSpace G]
    {A : AtP p G} [CommGroup C] [Finite C]

namespace UnitGroup
variable (S : A.UnitGroup)

omit [Finite C] in
theorem root_trivial {f : A.Δ →* C} (hc : IsPGroup p C)
    (hf : IsLocallyConstant f) (ht : f A.tor = 1) :
    f (A.pr (S.lift S.root)) = 1 := by
  obtain ⟨a,ha⟩ := S.torsion
  exact A.pres.vanish hf (fun i ↦ hc _) ht (ha.push A.pro.onto.continuous)

theorem unique_finite {f g : A.Δ →* C} (hc : IsPGroup p C)
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (hf' : f A.tor = 1) (hg' : g A.tor = 1)
    (hz : f A.z = g A.z)
    (hu : ∀ i, f (A.pr (S.atUnit i)) = g (A.pr (S.atUnit i))) : f = g := by
  apply Marked.determined A.cyclic hf hg
  rintro ⟨i,hi|rfl⟩
  · obtain ⟨x,rfl⟩ := A.pro.onto.surjective i
    exact S.total (f := f.comp A.pr) (h := g.comp A.pr)
      (hf.comp_continuous A.pro.onto.continuous)
      (hg.comp_continuous A.pro.onto.continuous) (fun _ ↦ hc _) (fun _ ↦ hc _)
      ((S.root_trivial hc hf hf').trans (S.root_trivial hc hg hg').symm) hu x hi
  exact hz

end UnitGroup

end BUFM.Ordinary.AtP

end
end


-- Positive.PrescribeUnits
section


/-! # All finite primary values occur in the free unit directions -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C : Type u} [Group G] [TopologicalSpace G]
    {A : AtP p G} [CommGroup C] [Finite C]

namespace UnitGroup
variable (S : A.UnitGroup)

/-- Values on the free coordinates may be prescribed simultaneously
even if the original unit lifts have a torsion component. -/
theorem prescribe (hc : IsPGroup p C) (z : C) (u : Fin A.D → C) :
    ∃ f : A.Δ →* C, IsLocallyConstant f ∧ f A.tor = 1 ∧ f A.z = z ∧
      ∀ i, f (A.pr (S.atUnit i)) = u i := by
  classical
  letI := Fintype.ofFinite C
  choose f hf ht hy using A.on_letters hc
  let e (y : A.FreeLetters → C) (i : Option (Fin A.D)) :=
    f y (i.elim A.z (fun k ↦ A.pr (S.atUnit k)))
  have he : Function.Injective e := by
    intro y y' h
    have eq := S.unique_finite hc (hf y) (hf y') (ht y) (ht y')
      (congrFun h none) (fun i ↦ congrFun h (some i))
    funext i
    rw [← hy y i,eq,hy]
  have hb : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨he,?_⟩
    rw [Fintype.card_fun,Fintype.card_fun,letters_count]
  obtain ⟨y,hy⟩ := hb.surjective (fun i ↦ i.elim z u)
  exact ⟨f y,hf y,ht y,congrFun hy none,fun i ↦ congrFun hy (some i)⟩

end UnitGroup

end BUFM.Ordinary.AtP

end
end


-- Positive.FreeReciprocity
section


/-! # Descent through the free part of local reciprocity -/
noncomputable section
namespace BUFM.Ordinary
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C : Type u} [Group G] [TopologicalSpace G]
    {A : AtP p G} [CommGroup C] [Finite C]

variable {I T E : Type u} [Group I] [CommGroup T] [CommGroup E] {σ : I →* G}
    (B : Reciprocity p σ T E)

abbrev Reciprocity.projection : G →* E := (MonoidHom.snd T E).comp B.ab

omit [Fact p.Prime] in
theorem Reciprocity.ker_torsion (ht : IsPGroup p T)
    {x : G} (hx : B.projection x = 1) :
    ∃ n : ℕ, TorsionClass p n x := by
  obtain ⟨n,hn⟩ := ht (B.ab x).1
  have he : B.ab (x^(p^n)) = B.ab 1 := by
    rw [map_pow,map_one]
    change (B.ab x).2 = 1 at hx
    exact Prod.ext hn (show (B.ab x).2 ^ p^n = 1 by rw [hx,one_pow])
  refine ⟨n,?_⟩
  intro F _ _ hp f hf
  rw [← map_pow,B.universal _ _ he hp f hf,map_one]

omit [Fact p.Prime] [Finite C] in
theorem Reciprocity.factors_free (ht : IsPGroup p T)
    (ho : Function.Surjective B.ab) (f : G →* C)
    (h : ∀ n x, TorsionClass p n x → f x = 1) :
    ∃ g : E →* C, g.comp B.projection = f := by
  have s : Function.Surjective B.projection := by
    intro y
    obtain ⟨x,hx⟩ := ho (1,y)
    exact ⟨x,congrArg Prod.snd hx⟩
  have hk : B.projection.ker ≤ f.ker := by
    intro x hx
    obtain ⟨n,hn⟩ := B.ker_torsion ht (MonoidHom.mem_ker.mp hx)
    exact MonoidHom.mem_ker.mpr (h _ _ hn)
  let e := MonoidHom.liftOfSurjective (G₃ := C) B.projection s
  exact ⟨e ⟨f,hk⟩,congrArg Subtype.val (e.symm_apply_apply ⟨f,hk⟩)⟩

end BUFM.Ordinary

end
end


-- Positive.FreePrescriptions
section



/-! # Finite diamond coordinates on the arithmetic abelianization -/
noncomputable section
namespace BUFM.Ordinary
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C : Type u} [Group G] [TopologicalSpace G]
    {A : AtP p G} [CommGroup C] [Finite C]

variable {I T E : Type u} [Group I] [CommGroup T] [CommGroup E] {σ : I →* G}
    (B : Reciprocity p σ T E)

namespace AtP.UnitGroup
variable (S : A.UnitGroup)


def Normalized (A : AtP p G) (B : Reciprocity p σ T E) (g : E →* C) : Prop :=
  ∃ f : A.Δ →* C, IsLocallyConstant f ∧ f A.tor = 1 ∧ f A.z = 1 ∧
    g.comp B.projection = f.comp A.pr

theorem prescribe_free (ht : IsPGroup p T) (ho : Function.Surjective B.ab)
    (hc : IsPGroup p C) (u : Fin A.D → C) :
    ∃ g : E →* C, Normalized A B g ∧ IsLocallyConstant (g.comp B.projection) ∧
      ∀ i, g (B.projection (S.atUnit i)) = u i := by
  obtain ⟨f,hf,hf₀,hz,hf'⟩ := S.prescribe hc 1 u
  have kills : ∀ n x, TorsionClass p n x → (f.comp A.pr) x = 1 := by
    intro n x hx
    exact A.pres.vanish hf (fun i ↦ hc _) hf₀ (hx.push A.pro.onto.continuous)
  obtain ⟨g,hg⟩ := B.factors_free ht ho _ kills
  refine ⟨g,⟨f,hf,hf₀,hz,hg⟩,by rw [hg]; exact hf.comp_continuous A.pro.onto.continuous,?_⟩
  intro i
  exact (DFunLike.congr_fun hg (S.atUnit i)).trans (hf' i)

end AtP.UnitGroup

end BUFM.Ordinary

end
end


-- Positive.ChangeCoordinates
section


/-! # Naturality of the finite quotients after fixing the unramified coordinate -/
noncomputable section
namespace BUFM.Ordinary
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C : Type u} [Group G] [TopologicalSpace G]
    {A : AtP p G} [CommGroup C] [Finite C]

variable {I T E : Type u} [Group I] [CommGroup T] [CommGroup E] {σ : I →* G}
    (B : Reciprocity p σ T E)

namespace AtP.UnitGroup
variable (S : A.UnitGroup) {F : Type u} [CommGroup F] [Finite F]

omit [Finite C] in
theorem change_coordinates {g : E →* C} {h : E →* F}
    (ho : Function.Surjective B.ab) (hp : IsPGroup p F)
    (hg : Normalized A B g) (hh : Normalized A B h) (r : C →* F)
    (he : ∀ i, r (g (B.projection (S.atUnit i))) = h (B.projection (S.atUnit i))) :
    r.comp g = h := by
  obtain ⟨f,hf,ht,hz,e⟩ := hg
  obtain ⟨d,hd,ht',hz',e'⟩ := hh
  have eq : r.comp f = d := by
    apply S.unique_finite hp (hf.comp r) hd _ ht'
    · rw [MonoidHom.comp_apply,hz,hz',map_one]
    · intro i
      have hi := he i
      change r ((g.comp B.projection) (S.atUnit i)) = (h.comp B.projection) (S.atUnit i) at hi
      rw [e,e'] at hi
      exact hi
    · rw [MonoidHom.comp_apply,ht,map_one]
  ext y
  obtain ⟨x,hx⟩ := ho (1,y)
  have hy : B.projection x = y := congrArg Prod.snd hx
  rw [← hy]
  change r ((g.comp B.projection) x) = (h.comp B.projection) x
  rw [e,e',← eq]
  rfl

end AtP.UnitGroup

end BUFM.Ordinary

end
end
