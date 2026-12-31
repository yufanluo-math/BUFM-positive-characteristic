import CoreBatch00345
import CoreBatch00351
import CoreBatch00340
import BUFM.ClassTrace
import CoreBatch00350
import CoreBatch00282
import CoreBatch00280
import CoreBatch00287


-- Positive.ReindexFilteredFrame
section



/-! # A change of Frobenius coordinates and a compatible splitting of the filtration -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Graded
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
open Bundle
variable {E I J W H : Type u} [Field E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] [CommGroup H] [Fintype H]
    {r : H →* Matrix W W E} {b : I → (H →* Eˣ)} {χ : H →* Eˣ} {c : E}
set_option maxHeartbeats 2800000

def reorder {P : Matrix W W E} (F : Frame P I) (d : I ≃ J) : Frame P J where
  U := F.U.submatrix id d.symm
  L := F.L.submatrix d.symm id
  ul := by rw [submatrix_mul_equiv,F.ul,submatrix_id_id]
  lu := by
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id,F.lu,submatrix_one_equiv]

omit [DecidableEq W] in
theorem reorder_eigen {P : Matrix W W E} (F : Frame P I) (d : I ≃ J)
    {Φ : Matrix W W E} {a : I → E} (h : Φ * F.U = F.U * diagonal a) :
    Φ * (reorder F d).U = (reorder F d).U * diagonal (a ∘ d.symm) := by
  change Φ * F.U.submatrix id d.symm = F.U.submatrix id d.symm * _
  rw [restrict_columns,h,← submatrix_diagonal_equiv,submatrix_mul_equiv]

def inDegrees (Y : Eigenframe r (RingHom.id E) b)
    (hc : c * (Fintype.card H : E) = 1) (F : Frame (part r χ c) J) :
    Frame (mask E (fun i ↦ b i = χ)) J where
  U := Y.L * F.U
  L := F.L * Y.U
  ul := by
    have he : part r χ c * Y.U = Y.U * mask E (fun i ↦ b i = χ) := Y.projector χ hc
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Y.L,F.ul,Matrix.mul_assoc,he,
      ← Matrix.mul_assoc,Y.lu,Matrix.one_mul]
  lu := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc F.L,Y.ul,Matrix.mul_one,F.lu]

end BUFM.Dwork.DualPair.Integral.Graded

end
end


-- Positive.TraceOfLocalSum
section




/-! # The compact trace from the right end of the localization sequence -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}

def DetectsThree (t : ClassTrace D S) : Prop :=
  ∀ a : thirdCycles D S, t.inv a = 0 → qThree D S a = 0

theorem kills_three (t : ClassTrace D S) {a : thirdCycles D S} (h : qThree D S a = 0) :
    t.inv a = 0 := by
  obtain ⟨f,hf,z,hz,he⟩ := (zero_iff a).mp h
  have hc := a.property
  rw [he] at hc
  exact (congrArg t.inv (Subtype.ext he : a = ⟨_,hc⟩)).trans (t.boundaries f z hf hz hc)

def trace_of_map (r : HCThree D S →+ Circle) : ClassTrace D S where
  inv := r.comp (qThree D S)
  boundaries f z hf hz ht := by
    have h : qThree D S ⟨_,ht⟩ = 0 := (zero_iff _).mpr ⟨f,hf,z,hz,rfl⟩
    rw [AddMonoidHom.comp_apply,h,map_zero]

/-- Exactness at the direct sum of local degree two groups makes the induced
map on compact degree three both well defined and injective. -/
theorem trace_of_sum [IsTopologicalGroup G] (hd : IsLocallyConstant D)
    (hi : DegreeThreeInjective D S) (l : LTwo D S →+ Circle)
    (h : l.ker = (locTwo D S).range) :
    ∃ t : ClassTrace D S, DetectsThree t ∧
      ∀ z : LZTwo D S, t.inv (includeTwo D S z) = l (localTwo D S z) := by
  have hs := last_surjective hd hi
  have he : (connectTwo D S).ker = l.ker := (local_two_exact D S).trans h.symm
  let r := (connectTwo D S).liftOfSurjective hs ⟨l,he.le⟩
  have hr (x) : r (connectTwo D S x) = l x := by simp [r]
  have hinj : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨x,rfl⟩ := hs c
    rw [hr] at hc
    exact he.ge hc
  refine ⟨trace_of_map r,fun a ha ↦ hinj (ha.trans (map_zero r).symm),fun z ↦ ?_⟩
  change r (qThree D S (includeTwo D S z)) = _
  rw [← connectTwo_apply,hr]

end BUFM.CompactSupport.Segment

end
end


-- Positive.LocalSumAtOnePlace
section



/-! # Recovery of each local invariant from the trace built by summation -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type u} [Field K] {p b : ℕ}
    {D : Type u} [Group D] [TopologicalSpace D] {l : D →* GK K} {E : Action D (Mu K p b)}

variable {G V : Type u} [Group G] [TopologicalSpace G] [Fintype V] {S : Places G V}
    [Fact p.Prime] {ε : G →* ℤ_[p]} {i : ∀ v, S.D v →* GK K}

theorem induces {t : ClassTrace (Tate K ε b) S}
    (h : ∀ v, Compatible ((Tate K ε b).comp (S.i v)) (i v)) (φ : ∀ v, Invariant (i v))
    (ht : ∀ z, t.inv (includeTwo _ S z) =
      localSum (S:=S) (i:=i) (T:=Tate K ε b) h φ (localTwo _ S z)) (v : V) :
    Induced t v (i v) (φ v) := by
  classical
  intro hv y hy
  let T := Tate K ε b
  let z : LZTwo T S := Pi.single v (⟨y,hy⟩ : ZTwo (T.comp (S.i v)))
  have eq : (⟨_,local_third hy⟩ : thirdCycles T S) = includeTwo T S z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change Pi.single v y = fun u ↦ (z u).val
    funext u
    by_cases he : u = v
    · subst u
      simp only [z,Pi.single_eq_same]
    simp only [z,Pi.single_eq_of_ne he]
    rfl
  rw [ClassTrace.atPlace,eq,ht,localSum_value h φ,Finset.sum_eq_single v]
  · have hz : z v = ⟨y,hy⟩ := Pi.single_eq_same _ _
    rw [hz]
  · intro u _ hu
    have hz : z u = 0 := Pi.single_eq_of_ne hu _
    rw [hz]
    exact (congrArg (φ u) (map_zero (qTwo (algebraic (i u))))).trans (map_zero _)
  exact fun hh ↦ False.elim (hh (Finset.mem_univ v))

end BUFM.Primes.NormSymbol

end
end


-- Positive.ProjectionOfPathChange
section


/-! # Compressing a change of paths to a direct summand -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

namespace Frame
variable {P : Matrix V V O} (F : Frame P ι) {M A B : Matrix V V O}

def onMatrix (M : Matrix V V O) := F.L * M * F.U

omit [DecidableEq V] in
theorem product (A : Matrix V V O) (hB : B * P = P * B) :
    F.onMatrix A * F.onMatrix B = F.onMatrix (A*B) := by
  rw [onMatrix,onMatrix,onMatrix,Matrix.mul_assoc _ F.U,← Matrix.mul_assoc F.U,
    ← Matrix.mul_assoc F.U,F.ul,← hB,Matrix.mul_assoc B,Parts.fix_left]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [Fintype ι] in
theorem inverse_commutes (S : GL V O) (h : S.val * P = P * S.val) :
    S.inv * P = P * S.inv := by
  have he := congrArg (fun M ↦ S.inv * M * S.inv) h
  simp only [← Matrix.mul_assoc,S.inv_val,Matrix.one_mul] at he
  rw [Matrix.mul_assoc _ S.val,S.val_inv,Matrix.mul_one] at he
  exact he.symm

def onUnit (S : GL V O) (h : S.val * P = P * S.val) : GL ι O where
  val := F.onMatrix S.val
  inv := F.onMatrix S.inv
  val_inv := by rw [F.product _ (inverse_commutes S h),S.val_inv,onMatrix,Matrix.mul_one,F.lu]
  inv_val := by rw [F.product _ h,S.inv_val,onMatrix,Matrix.mul_one,F.lu]

theorem change (S : GL V O) (h : S.val * P = P * S.val)
    (hB : B * P = P * B) (he : S.val * B = A * S.val) :
    (F.onUnit S h).val * F.onMatrix B = F.onMatrix A * (F.onUnit S h).val := by
  change F.onMatrix S.val * _ = _ * F.onMatrix S.val
  rw [F.product _ hB,F.product _ h,he]

end Frame

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.MapsBetweenSimpleParts
section


/-! # Nonzero maps between simple local components -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000
variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G) {E : Submodule F V}


theorem intrinsic (h : SimplePart r D) (B : Submodule F D)
    (hb : Preserved h.2.1.subaction B) : B = ⊥ ∨ B = ⊤ := by
  have hs : Preserved r (B.map D.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨h.2.1.subaction g x,hb g _ hx,rfl⟩
  have hi := Submodule.map_injective_of_injective D.subtype_injective
  rcases h.2.2 _ (Submodule.map_subtype_le D B) hs with hh|hh
  · left;apply hi;rwa [Submodule.map_bot]
  · right;apply hi;rwa [Submodule.map_subtype_top]

theorem compare (h : SimplePart r D) (k : SimplePart r E)
    (f : D →ₗ[F] E) (he : ∀ g x, f (h.2.1.subaction g x) = k.2.1.subaction g (f x))
    (hn : ∃ x, f x ≠ 0) : Function.Bijective f := by
  obtain ⟨x,hx⟩ := hn
  have hk : Preserved h.2.1.subaction (ker f) := by
    intro g y hy
    rw [mem_ker,he,mem_ker.mp hy,map_zero]
  have hr : Preserved k.2.1.subaction (range f) := by
    rintro g _ ⟨y,rfl⟩
    exact ⟨_,he g y⟩
  constructor
  · apply ker_eq_bot.mp
    exact (intrinsic h _ hk).resolve_right (fun ht ↦
      hx (mem_ker.mp (show x ∈ ker f from ht.symm ▸ Submodule.mem_top)))
  · apply range_eq_top.mp
    exact (intrinsic k _ hr).resolve_left (fun hb ↦
      hx (Submodule.mem_bot _ |>.mp (hb ▸ (show f x ∈ range f from ⟨x,rfl⟩))))

end Selector
end BUFM.Jacquet

end
end


-- Positive.IsomorphicLocalParts
section



/-! # All simple summands at a direct factor are isomorphic -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000
variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G) {E : Submodule F V}


theorem between (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hd : SimplePart (R.comp e.inl) D) (he : SimplePart (R.comp e.inl) E) :
    ∃ f : D →ₗ[F] E, Function.Bijective f ∧
      ∀ g v, f (hd.2.1.subaction g v) = he.2.1.subaction g (f v) := by
  obtain ⟨φ,hφ,hs⟩ := e.projections hi he
  obtain ⟨x,hx,h₀⟩ := (Submodule.ne_bot_iff _).mp hd.1
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hs x) h₀)
  let f := (φ i).comp D.subtype
  have hf (g) (v) : f (hd.2.1.subaction g v) = he.2.1.subaction g (f v) := hφ i g v.val
  exact ⟨f,compare hd he f hf ⟨⟨x,hx⟩,hi⟩,hf⟩

theorem fixed_by_projection {K : Subgroup G}
    (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (h : FixSpace ((R.comp e.inl).comp K.subtype) ≠ ⊥)
    (hd : SimplePart (R.comp e.inl) D) :
    FixSpace (F:=F) (V:=↥D) (hd.2.1.subaction.comp K.subtype) ≠ ⊥ := by
  obtain ⟨φ,hφ,hs⟩ := e.projections hi hd
  obtain ⟨x,hx,h₀⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hs x) h₀)
  refine (Submodule.ne_bot_iff _).mpr ⟨φ i x,fun g ↦ ?_,hi⟩
  exact (hφ i g.val x).symm.trans (congrArg (φ i) (hx g))

end Selector
end BUFM.Jacquet

end
end


-- Positive.LocalCopiesAtVector
section


/-! # Matching vectors in a family of copies of an irreducible representation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

def Simple (r : G →* Module.End F W) : Prop :=
  ∀ D, Preserved r D → D = ⊥ ∨ D = ⊤

def ScalarEnd (r : G →* Module.End F W) : Prop :=
  ∀ P : W →ₗ[F] W, (∀ g x, P (r g x) = r g (P x)) → ∃ c : F, ∀ x, P x = c • x

structure Model (F G : Type u) [Field F] [Group G] where
  W : Type u
  [add : AddCommGroup W]
  [mod : Module F W]
  r : G →* Module.End F W
  irreducible : Simple r
  scalar : ScalarEnd r
  w : W
  nonzero : w ≠ 0

attribute [instance] Model.add Model.mod

namespace Model
variable (T : Model F G)

def HomTo (s : G →* Module.End F V) : Submodule F (T.W →ₗ[F] V) where
  carrier := {f | ∀ g x, f (T.r g x) = s g (f x)}
  zero_mem' := fun g _ ↦ (map_zero (s g)).symm
  add_mem' := by
    intro f h hf hh g x
    change f _ + h _ = s g (f x + h x)
    rw [hf,hh,map_add]
  smul_mem' := by
    intro c f hf g x
    change c • f _ = s g (c • f x)
    rw [hf,map_smul]

def lines (s : G →* Module.End F V) : Submodule F V :=
  (T.HomTo s).map (LinearMap.applyₗ (R := F) T.w)

theorem line_iff {x : V} :
    x ∈ T.lines s ↔ ∃ f : T.W →ₗ[F] V, (∀ g y, f (T.r g y) = s g (f y)) ∧ f T.w = x := Iff.rfl

theorem stable {b : V →ₗ[F] V} (h : ∀ g x, b (s g x) = s g (b x)) {x : V}
    (hx : x ∈ T.lines s) : b x ∈ T.lines s := by
  obtain ⟨f,hf,rfl⟩ := T.line_iff.mp hx
  exact T.line_iff.mpr ⟨b.comp f,fun g z ↦ (congrArg b (hf _ _)).trans (h _ _),rfl⟩

end Model

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.CopiesFromOneFactor
section


/-! # Generating copies and separating projections from any direct factor -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

namespace Model
variable {T : Model F G}

/-- A single copy in an irreducible representation of a larger group.
The inclusion of the factor is part of a direct product decomposition. -/
def Appears (T : Model F G) (s : G →* Module.End F V) : Prop :=
  ∃ f : T.W →ₗ[F] V, Function.Injective f ∧ ∀ g y, f (T.r g y) = s g (f y)

theorem injective_of_nonzero {f : T.W →ₗ[F] V} (hf : ∀ g y, f (T.r g y) = s g (f y))
    {w : T.W} (hw : f w ≠ 0) : Function.Injective f := by
  have hp : Preserved T.r (ker f) := by
    intro g x hx
    rw [mem_ker,hf,mem_ker.mp hx,map_zero]
  apply ker_eq_bot.mp
  exact (T.irreducible _ hp).resolve_right fun h ↦ hw (mem_ker.mp (h.symm ▸ Submodule.mem_top))

theorem copies (e : Selector H G) (hR : Simple R) (h : T.Appears (R.comp e.inl)) :
    Nonempty (Copies T.r (R.comp e.inl)) := by
  obtain ⟨f,hi,hf⟩ := h
  refine ⟨⟨H,fun t ↦ (R (e.side t)).comp f,?_,?_⟩⟩
  · intro t g x
    rw [comp_apply,hf,comp_apply]
    exact DFunLike.congr_fun ((e.commute g t).map R).eq.symm _
  apply top_unique
  have hn : range f ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨_,mem_range_self f T.w,fun he ↦ T.nonzero (hi (he.trans (map_zero _).symm))⟩
  rw [← Selector.span_orbits hR hn]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,⟨_,x,rfl⟩,rfl⟩
  refine Submodule.subset_span ⟨g,T.r (e.out g) x,?_⟩
  rw [comp_apply,hf]
  change R (e.side g) (R (e.inl (e.out g)) (f x)) = R g (f x)
  rw [← Module.End.mul_apply,← map_mul,e.factor]

theorem separate (e : Selector H G) (hR : Simple R) (h : T.Appears (R.comp e.inl))
    (x : V) (hx : ∀ f : V →ₗ[F] T.W, (∀ g y, f (R (e.inl g) y) = T.r g (f y)) → f x = 0) :
    x = 0 := by
  obtain ⟨C⟩ := copies e hR h
  obtain ⟨f,hi,hf⟩ := h
  obtain ⟨D,hc,hd⟩ := (Preserved.range_of_map hf).supplement C T.irreducible
  obtain ⟨p,hp,he⟩ := Preserved.retract hf hi hc hd
  exact e.separate hR he ⟨_,(hp T.w).symm ▸ T.nonzero⟩ x
    (fun y ↦ hx _ (e.retractAt_map he y))

end Model

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.MatchOnSubspaces
section


/-! # A distinguished local vector occurs in every nonzero invariant subspace -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

namespace Model
variable {T : Model F G}

theorem on_subspace (C : Copies T.r s) (hD : Preserved s D) (hn : D ≠ ⊥) :
    ∃ x ∈ D, x ∈ T.lines s ∧ x ≠ 0 := by
  have h₁ (g) (x : D) : D.subtype (hD.subaction g x) = s g (D.subtype x) := rfl
  obtain ⟨Y⟩ := C.subrepresentation T.irreducible D.subtype_injective h₁
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  have ha : ∃ i w, Y.map i w ≠ 0 := by
    by_contra! hh
    have h : Submodule.span F {v | ∃ i y, Y.map i y = v} ≤ (⊥ : Submodule F D) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,w,rfl⟩
      exact (Submodule.mem_bot _).mpr (hh i w)
    rw [Y.gen] at h
    exact hne (congrArg Subtype.val ((Submodule.mem_bot _).mp (h
      (show (⟨x,hx⟩ : D) ∈ (⊤ : Submodule F D) from Submodule.mem_top))))
  obtain ⟨i,w,hw⟩ := ha
  have hi := injective_of_nonzero (Y.intertwine i) hw
  refine ⟨_,(Y.map i T.w).prop,T.line_iff.mpr
    ⟨D.subtype.comp (Y.map i),fun g y ↦ congrArg D.subtype (Y.intertwine _ g y),rfl⟩,?_⟩
  exact fun h ↦ T.nonzero (hi ((Subtype.ext h).trans (map_zero _).symm))

theorem cyclic (T : Model F G) : Submodule.span F (Set.range (fun g ↦ T.r g T.w)) = ⊤ := by
  let A := Set.range (fun g ↦ T.r g T.w)
  have hs : Preserved T.r (Submodule.span F A) := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*u,by simp only [map_mul,Module.End.mul_apply]⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  refine (T.irreducible _ hs).resolve_left ?_
  intro h
  have hw : T.w ∈ Submodule.span F A := Submodule.subset_span ⟨1,by simp only [map_one,Module.End.one_apply]⟩
  exact T.nonzero ((Submodule.mem_bot _).mp (h ▸ hw))

end Model

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.SimultaneousLocalVectors
section


/-! # Simultaneous choices at finitely many commuting direct factors -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

variable {I : Type u} {U : I → Type u} [∀ i, Group (U i)]
    {q : (∀ i, U i) →* H} {P : ∀ i, Model F (U i)}

/-- A product inside a larger group, and the simple local modules present
in the restriction of an irreducible representation. -/
structure Factors (R : H →* Module.End F V) (q : (∀ i, U i) →* H)
    (P : ∀ i, Model F (U i)) where
  localPart : ∀ i, Selector H (U i)
  into : ∀ i, ∀ z : U i, ∃ g, q g = (localPart i).inl z ∧
    ∀ j, j ≠ i → g j = 1
  out : ∀ i g, (localPart i).out (q g) = g i
  simple : Simple R
  occurs : ∀ i, (P i).Appears (R.comp (localPart i).inl)

namespace Factors
variable (A : Factors R q P)

def together (D : Submodule F V) (S : Finset I) :=
  D ⊓ ⨅ i ∈ S, (P i).lines (R.comp (A.localPart i).inl)

theorem mem (S : Finset I) (x : V) : x ∈ A.together D S ↔
    x ∈ D ∧ ∀ i ∈ S, x ∈ (P i).lines (R.comp (A.localPart i).inl) := by
  simp only [together,Submodule.mem_inf,Submodule.mem_iInf]

theorem preserved (hD : Preserved (R.comp q) D) {S : Finset I} {i : I} (hi : i ∉ S) :
    Preserved (R.comp (A.localPart i).inl) (A.together D S) := by
  intro z x hx
  obtain ⟨g,hg,h₀⟩ := A.into i z
  obtain ⟨hd,hx'⟩ := (A.mem _ _).mp hx
  rw [MonoidHom.comp_apply,← hg,A.mem]
  refine ⟨hD g _ hd,fun j hj ↦ (P j).stable ?_ (hx' j hj)⟩
  intro t v
  have he := (A.localPart j).apart t (q g) ((A.out j g).trans
    (h₀ j (by rintro rfl; contradiction)))
  exact DFunLike.congr_fun (he.map R).eq.symm v

theorem nonzero (hD : Preserved (R.comp q) D) (hne : D ≠ ⊥) (S : Finset I) :
    A.together D S ≠ ⊥ := by
  induction S using Finset.induction_on with
  | empty => simpa [together] using hne
  | @insert i S hi ih =>
    obtain ⟨C⟩ := Model.copies _ A.simple (A.occurs i)
    obtain ⟨x,hx,h₁,h₂⟩ := Model.on_subspace C (A.preserved hD hi) ih
    obtain ⟨hd,hx'⟩ := (A.mem _ _).mp hx
    refine (Submodule.ne_bot_iff _).mpr ⟨x,(A.mem _ _).mpr ⟨hd,?_⟩,h₂⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact h₁
    · exact hx' _ h

end Factors

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.ContractOneLocalFactor
section


/-! # Testing a relation by contracting one irreducible factor -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

namespace Model
variable {T : Model F G}

variable {e : Selector H G} {x : V}

theorem coefficient (hx : x ∈ T.lines (R.comp e.inl))
    {f : V →ₗ[F] T.W} (hf : ∀ g y, f (R (e.inl g) y) = T.r g (f y))
    (ψ : Dual F T.W) (h : H) :
    ψ (f (R h x)) • T.w = ψ (T.r (e.out h) T.w) • f (R (e.side h) x) := by
  obtain ⟨i,hi,rfl⟩ := T.line_iff.mp hx
  have hi' (z) (y) : i (T.r z y) = R (e.inl z) (i y) := hi z y
  have hr (z) (y) : R (e.side h) (R (e.inl z) y) = R (e.inl z) (R (e.side h) y) :=
    DFunLike.congr_fun ((e.commute z h).map R).eq.symm y
  let P := f.comp ((R (e.side h)).comp i)
  have he (g) (y) : P (T.r g y) = T.r g (P y) := by
    simp only [P,comp_apply,hi',hr,hf]
  obtain ⟨c,hc⟩ := T.scalar P he
  have hd (y) : f (R (e.side h) (i y)) = c • y := hc y
  have ht : f (R h (i T.w)) = c • T.r (e.out h) T.w := by
    rw [← hd,hi',← Module.End.mul_apply,← map_mul,e.factor]
  rw [ht,map_smul,smul_eq_mul,hd,smul_smul,mul_comm]

theorem contract {J : Type u} (hR : Simple R) (h : T.Appears (R.comp e.inl))
    (hx : x ∈ T.lines (R.comp e.inl)) (S : Finset J) (c : J → F) (g : J → H) :
    (∑ j ∈ S, c j • R (g j) x) = 0 ↔
      ∀ ψ : Dual F T.W, (∑ j ∈ S, (c j * ψ (T.r (e.out (g j)) T.w)) • R (e.side (g j)) x) = 0 := by
  have he (ψ : Dual F T.W) (f : V →ₗ[F] T.W)
      (hf : ∀ g y, f (R (e.inl g) y) = T.r g (f y)) :
      ψ (f (∑ j ∈ S, c j • R (g j) x)) • T.w =
      f (∑ j ∈ S, (c j * ψ (T.r (e.out (g j)) T.w)) • R (e.side (g j)) x) := by
    rw [map_sum,map_sum,Finset.sum_smul,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul,map_smul,smul_eq_mul,mul_smul,coefficient hx hf,mul_smul]
  constructor
  · intro h₁ ψ
    apply separate e hR h
    intro f hf
    rw [← he ψ f hf,h₁,map_zero,map_zero,zero_smul]
  intro h₁
  apply separate e hR h
  intro f hf
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro ψ
  have hn := he ψ f hf
  rw [h₁,map_zero] at hn
  exact (smul_eq_zero.mp hn).resolve_right T.nonzero

end Model

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.RemoveLocalCoordinate
section


/-! # Removing one coordinate from an orbit relation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

variable {I : Type u} {U : I → Type u} [∀ i, Group (U i)]
    {q : (∀ i, U i) →* H} {P : ∀ i, Model F (U i)}

namespace Factors
variable (A : Factors R q P) {x : V} {J : Type u}

theorem remove (i : I) (g : ∀ i, U i) :
    (A.localPart i).side (q g) = q (Function.update g i 1) := by
  obtain ⟨b,hb,ho⟩ := A.into i (g i)
  have hi : b i = g i := by rw [← A.out i b,hb,(A.localPart i).left]
  rw [Selector.side,A.out,← hb,← map_inv,← map_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [ho j hj,hj]

def Matches (x : V) := ∀ i, x ∈ (P i).lines (R.comp (A.localPart i).inl)

theorem find_match [Fintype I] (hD : Preserved (R.comp q) D) (hne : D ≠ ⊥) :
    ∃ x ∈ D, x ≠ 0 ∧ A.Matches x := by
  obtain ⟨x,hx,h₀⟩ := (Submodule.ne_bot_iff _).mp (A.nonzero hD hne univ)
  obtain ⟨hd,h⟩ := (A.mem _ _).mp hx
  exact ⟨x,hd,h₀,fun i ↦ h i (mem_univ _)⟩

theorem step (hx : A.Matches x) (i : I) (S : Finset J) (c : J → F) (g : J → ∀ i, U i) :
    (∑ j ∈ S, c j • R (q (g j)) x) = 0 ↔
      ∀ ψ : Dual F (P i).W, (∑ j ∈ S, (c j * ψ ((P i).r (g j i) (P i).w)) •
        R (q (Function.update (g j) i 1)) x) = 0 := by
  simpa only [A.out,A.remove,Function.comp_apply] using
    Model.contract A.simple (A.occurs i) (hx i) S c (q ∘ g)

end Factors

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.TestOrbitRelations
section


/-! # All product matrix coefficients detect the orbit relations -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

variable {I : Type u} {U : I → Type u} [∀ i, Group (U i)]
    {q : (∀ i, U i) →* H} {P : ∀ i, Model F (U i)}

namespace Factors
variable (A : Factors R q P) {x : V} {J : Type u}

def tests (P : ∀ i, Model F (U i)) (B : Finset I) (S : Finset J) (c : J → F)
    (g : J → ∀ i, U i) : Prop :=
  ∀ l : ∀ i, Dual F (P i).W,
    ∑ j ∈ S, c j * ∏ i ∈ B, l i ((P i).r (g j i) (P i).w) = 0

theorem tests_insert {B : Finset I} {i : I} (hi : i ∉ B) (S : Finset J)
    (c : J → F) (g : J → ∀ i, U i) : tests P (insert i B) S c g ↔
    ∀ ψ : Dual F (P i).W, tests P B S
      (fun j ↦ c j * ψ ((P i).r (g j i) (P i).w)) (fun j ↦ Function.update (g j) i 1) := by
  have he (ψ : Dual F (P i).W) (l : ∀ i, Dual F (P i).W) (j : J) :
      c j * (∏ k ∈ insert i B, Function.update l i ψ k ((P k).r (g j k) (P k).w)) =
      c j * ψ ((P i).r (g j i) (P i).w) *
        ∏ k ∈ B, l k ((P k).r (Function.update (g j) i 1 k) (P k).w) := by
    rw [prod_insert hi,Function.update_self,← mul_assoc]
    congr 1
    apply prod_congr rfl
    intro k hk
    have hn : k ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne hn,Function.update_of_ne hn]
  constructor
  · intro h ψ l
    exact (sum_congr rfl (fun j _ ↦ (he ψ l j).symm)).trans (h _)
  intro h l
  have hd : Function.update l i (l i) = l := Function.update_eq_self i l
  have H := sum_congr (s₁ := S) rfl (fun j _ ↦ he (l i) l j)
  rw [hd] at H
  exact H.trans (h (l i) l)

theorem criterion (hx : A.Matches x) (hn : x ≠ 0) (B : Finset I) (S : Finset J)
    (c : J → F) (g : J → ∀ i, U i) (hg : ∀ j i, i ∉ B → g j i = 1) :
    (∑ j ∈ S, c j • R (q (g j)) x) = 0 ↔ tests P B S c g := by
  induction B using Finset.induction_on generalizing c g with
  | empty =>
    have h (j) : g j = 1 := funext fun i ↦ hg j i (by simp)
    simp only [h,map_one,Module.End.one_apply,← sum_smul,smul_eq_zero,hn,or_false,tests,prod_empty,mul_one]
    exact ⟨fun h _ ↦ h,fun h ↦ h 0⟩
  | @insert i B hi ih =>
    rw [A.step hx i,tests_insert hi S c g]
    apply forall_congr'
    intro ψ
    apply ih
    intro j k hk
    by_cases h : k = i
    · subst k; exact Function.update_self _ _ _
    · rw [Function.update_of_ne h]; exact hg _ _ (by simp [hk,h])

end Factors

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.IntertwineOrbits
section


/-! # An equivariant injection from equality of cyclic orbit relations -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

theorem image_of_relations {f : Z →ₗ[F] V} {g : Z →ₗ[F] W} (hf : range f = ⊤)
    (he : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ i : V →ₗ[F] W, Function.Injective i ∧ ∀ x, i (f x) = g x := by
  obtain ⟨t,ht⟩ := exists_rightInverse_of_surjective f hf
  have h (x) : f (t x) = x := LinearMap.congr_fun ht x
  refine ⟨g.comp t,ker_eq_bot.mp (eq_bot_iff.mpr ?_),?_⟩
  · intro x hx
    exact (Submodule.mem_bot _).mpr ((h x).symm.trans ((he _).mpr (mem_ker.mp hx)))
  intro x
  apply sub_eq_zero.mp
  rw [comp_apply,← map_sub,← he,map_sub,h,sub_self]

theorem map_family {I : Type u} {a : I → V} {b : I → W}
    (ha : Submodule.span F (Set.range a) = ⊤)
    (he : ∀ (S : Finset I) (c : I → F), (∑ j ∈ S, c j • a j) = 0 ↔ (∑ j ∈ S, c j • b j) = 0) :
    ∃ i : V →ₗ[F] W, Function.Injective i ∧ ∀ j, i (a j) = b j := by
  obtain ⟨i,hi,he'⟩ := image_of_relations
    (f := Finsupp.linearCombination F a) (g := Finsupp.linearCombination F b)
    ((Finsupp.range_linearCombination _).trans ha) (fun x ↦ he x.support x)
  refine ⟨i,hi,fun j ↦ ?_⟩
  simpa only [Finsupp.linearCombination_single,one_smul] using he' (Finsupp.single j 1)

def Cyclic (s : G →* Module.End F V) (x : V) :=
  Submodule.span F (Set.range (fun g ↦ s g x)) = ⊤

theorem orbit_map {x : V} {y : W} (hx : Cyclic s x)
    (he : ∀ (S : Finset G) (c : G → F), (∑ g ∈ S, c g • s g x) = 0 ↔
      (∑ g ∈ S, c g • r g y) = 0) :
    ∃ i : V →ₗ[F] W, Function.Injective i ∧ ∀ g z, i (s g z) = r g (i z) := by
  obtain ⟨i,hi,hh⟩ := map_family (b := fun g ↦ r g y) hx he
  refine ⟨i,hi,?_⟩
  intro g z
  have hz : z ∈ Submodule.span F (Set.range (fun g ↦ s g x)) := by rw [show _ = ⊤ from hx]; trivial
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨h,rfl⟩ := hw
    change i (s g (s h x)) = r g (i (s h x))
    rw [hh,← Module.End.mul_apply,← map_mul,hh,map_mul]
    rfl
  | zero => simp only [map_zero]
  | add x y _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul c x _ hx => rw [map_smul,map_smul,map_smul,map_smul,hx]

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.EmbedProductOrbit
section


/-! # From isomorphic local constituents to a copy in any product subrepresentation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

variable {I : Type u} {U : I → Type u} [∀ i, Group (U i)]
    {q : (∀ i, U i) →* H} {P : ∀ i, Model F (U i)}

variable [Fintype I] {r₀ : (∀ i, U i) →* Module.End F W}

/-- Matrix coefficients on a cyclic vector describe a tensor product
without any choice of parenthesization or enumeration of the factors. -/
def ProductOrbit (P : ∀ i, Model F (U i)) (r : (∀ i, U i) →* Module.End F W) : Prop :=
  ∃ y, Cyclic r y ∧ ∀ (S : Finset (∀ i, U i)) (c : (∀ i, U i) → F),
    (∑ g ∈ S, c g • r g y) = 0 ↔ Factors.tests P univ S c _root_.id

theorem Factors.embedding (A : Factors R q P) (h : ProductOrbit P r₀)
    (hD : Preserved (R.comp q) D) (hn : D ≠ ⊥) :
    ∃ i : W →ₗ[F] D, Function.Injective i ∧ ∀ g z, i (r₀ g z) = hD.subaction g (i z) := by
  obtain ⟨x,hx,h₁,h₂⟩ := A.find_match hD hn
  obtain ⟨y,hy,h₃⟩ := h
  refine orbit_map (y := (⟨x,hx⟩ : D)) hy ?_
  intro S c
  rw [h₃,← A.criterion h₂ h₁ _ S c _root_.id (by simp)]
  rw [← D.subtype_injective.eq_iff]
  rw [map_sum,map_zero]
  simp only [map_smul]
  rfl

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.MultilinearRelations
section


/-! # Linear relations in a multilinear image -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

variable {I : Type u} {U : I → Type u} [∀ i, Group (U i)]
    {q : (∀ i, U i) →* H} {P : ∀ i, Model F (U i)}

variable [Fintype I] {E : I → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]

theorem multilinear_tests {J : Type v} (a : MultilinearMap F E W) (S : Finset J)
    (c : J → F) (x : J → ∀ i, E i)
    (h : ∀ l : ∀ i, Dual F (E i), ∑ j ∈ S, c j * ∏ i, l i (x j i) = 0) :
    ∑ j ∈ S, c j • a (x j) = 0 := by
  let b := fun i ↦ Module.Free.chooseBasis F (E i)
  let t := fun i ↦ S.biUnion fun j ↦ ((b i).repr (x j i)).support
  have h₁ (j : J) (hj : j ∈ S) (i : I) :
      x j i = ∑ k ∈ t i, (b i).coord k (x j i) • b i k := by
    have hsub : ((b i).repr (x j i)).support ⊆ t i :=
      fun k hk ↦ mem_biUnion.mpr ⟨j,hj,hk⟩
    rw [← sum_subset hsub (by
      intro k _ hk
      rw [Basis.coord_apply,Finsupp.not_mem_support_iff.mp hk,zero_smul])]
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Basis.coord_apply] using
      ((b i).linearCombination_repr (x j i)).symm
  have h₂ (j : J) (hj : j ∈ S) :
      c j • a (x j) = ∑ k ∈ Fintype.piFinset t,
        (c j * ∏ i, (b i).coord (k i) (x j i)) • a (fun i ↦ b i (k i)) := by
    conv_lhs => rw [funext (h₁ j hj)]
    rw [a.map_sum_finset (fun i k ↦ (b i).coord k (x j i) • b i k) t,Finset.smul_sum]
    apply sum_congr rfl
    intro k _
    rw [a.map_smul_univ (fun i ↦ (b i).coord (k i) (x j i)) (fun i ↦ b i (k i)),mul_smul]
  rw [sum_congr rfl h₂,sum_comm]
  apply sum_eq_zero
  intro k _
  rw [← Finset.sum_smul,h (fun i ↦ (b i).coord (k i)),zero_smul]

end ProductFactor
end BUFM.Jacquet

end
end
