import CoreBatch18127
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex


-- RedDConnection
section


/-! # Well-definedness of the Mayer–Vietoris boundary -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

theorem cut_support (k : ℕ) {c : Chain X n} (h : c ∈ supported A n) :
    cut k n c ∈ supported A n := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨_,(cut_chain k _ t).symm⟩

theorem Connects.unique {x : GroupAt (K ∩ L) (n+1)} {y z : GroupAt (K ∪ L) n}
    (r : Connects K L x y) (s : Connects K L x z) (hk : IsClosed K) (hl : IsClosed L) :
    y = z := by
  obtain ⟨c,u,v,hc,gu,ec,hu,hv,rfl,rfl⟩ := r
  obtain ⟨b,p,q,hb,gp,eb,hp,hq,f,rfl⟩ := s
  have e := (same hc hb).mp f.symm
  obtain ⟨_,⟨w,rfl⟩,a,ha,t⟩ := AddSubgroup.mem_sup.mp e
  rw [Set.compl_inter] at ha
  obtain ⟨k,g⟩ := cut_union hk.isOpen_compl hl.isOpen_compl ha
  obtain ⟨i,hi,j,hj,l⟩ := AddSubgroup.mem_sup.mp g
  have de := congrArg (boundary (n+1)) t
  rw [map_add,square,zero_add,map_sub,ec,eb] at de
  have de' := congrArg (boundary (n+1)) l
  rw [map_add,cut_boundary,de,map_sub,map_add,map_add] at de'
  have gi : cut k (n+1) (u-p) - boundary (n+1) i ∈ supported (K ∪ L)ᶜ (n+1) := by
    rw [Set.compl_union]
    apply meet
    · exact (supported _ _).sub_mem (cut_support k ((supported _ _).sub_mem hu hp))
        (support_edge hi)
    rw [map_sub,show cut k (n+1) u - cut k (n+1) p - boundary (n+1) i =
        boundary (n+1) j - (cut k (n+1) v - cut k (n+1) q) by
          rw [show boundary (n+1) i = _ from eq_sub_iff_add_eq.mpr de']
          abel,←map_sub]
    exact (supported _ _).sub_mem (support_edge hj) (cut_support k
      ((supported _ _).sub_mem hv hq))
  have f' := (nulls _ _).add_mem (trivial_support gi) (trivial_bdy _ i)
  rw [sub_add_cancel] at f'
  have gp' : Good (K ∪ L)ᶜ (u-p) := by
    rw [Good,map_sub]
    exact (supported _ _).sub_mem gu gp
  have ee := (nulls _ _).sub_mem f' (cut_rel k gp')
  rw [sub_sub_cancel] at ee
  exact (same gu gp).mpr ee
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDSquare
section


/-! # Compatibility of the connecting maps with cap product -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

theorem boundary_formula (z : cycles X d) (k : ℕ) (h : p+1+q=d)
    (g : p+(q+1)=d) {r s : Form X (p+1)} (e : diff a = r+s) :
    boundary (q+1) (evaluate z g a k) =
      (-sign p) • evaluate z h r k + (-sign p) • evaluate z h s k := by
  have u := cap_boundary g a (cut k (d+1) z.val)
  have f : a.comp (boundary p) = r+s := e
  rw [cycle_cut,map_zero,f,eq_comm,add_eq_zero_iff_eq_neg] at u
  have t := congrArg (fun c ↦ (-sign p) • c) u
  simp only [neg_smul,smul_neg,smul_smul,neg_mul,sign_sq,one_smul,neg_neg] at t
  rw [←smul_add]
  unfold evaluate
  rw [←show capChain (lastStep h) (r+s) _ =
      capChain (lastStep h) r (cut k (d+1) z.val) +
      capChain (lastStep h) s (cut k (d+1) z.val) from
      map_add (capAt _ (cut k (d+1) z.val)) r s,neg_smul]
  exact t.symm

theorem cap_connects (z : cycles X d) (h : p+1+q=d) (g : p+(q+1)=d)
    (hk : IsClosed K) (hl : IsClosed L) (ha : Cocycle (K ∩ L) a)
    {r s : Form X (p+1)} (e : diff a = r+s) (hr : Vanish K r) (hs : Vanish L s) :
    Connects K L (dual z g (hk.inter hl) ha)
      ((-sign p) • dual z h (hk.union hl) (boundary_union e hr hs)) := by
  obtain ⟨k,⟨b,hb⟩,⟨u,hu⟩,v,w⟩ := ((emits z g (hk.inter hl) ha).and
    ((emits z h (hk.union hl) (boundary_union e hr hs)).and
      ((tiny_cut (hr.covers hk) z.val).and (tiny_cut (hs.covers hl) z.val)))).exists
  obtain ⟨f,hf⟩ := box_smul (-sign p) u rfl
  exact ⟨_,_,_,b,f,boundary_formula z k h g e,
    (supported _ _).zsmul_mem (cap_support _ _ v) _,
    (supported _ _).zsmul_mem (cap_support _ _ w) _,hb,hf.trans (congrArg _ hu)⟩

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDDuality
section


/-! # Local duality and gluing modulo exact germs -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

structure Duality (z : cycles X d) (K : Set X) : Prop where
  closed : IsClosed K
  onto : ∀ {p q : ℕ} (h : p+q=d) (x : GroupAt K q),
    ∃ a : Form X p, ∃ ha : Cocycle K a, dual z h closed ha = x
  faithful : ∀ {p q : ℕ} (h : p+q=d) {a : Form X p} (ha : Cocycle K a),
    dual z h closed ha = 0 → Exact K a

theorem Duality.eq (D : Duality z K) (h : p+q=d) (ha : Cocycle K a) (hb : Cocycle K b)
    (g : dual z h D.closed ha = dual z h D.closed hb) : Exact K (a-b) :=
  D.faithful h (ha.sub hb) (by rw [dual_sub,g,sub_self])

theorem Exact.neg (h : Exact K a) : Exact K (-a) := by
  rw [←zero_sub]
  exact (vanish_zero _).exact.sub h

theorem Exact.add (h : Exact K a) (g : Exact K b) : Exact K (a+b) := by
  rw [←sub_neg_eq_add]
  exact h.sub g.neg

theorem Exact.split [NormalSpace X] (h : Exact (K ∩ L) a) (hk : IsClosed K) (hl : IsClosed L) :
    ∃ b c : Form X p, a = b+c ∧ Exact K b ∧ Exact L c := by
  obtain ⟨t,e,f⟩ := h
  obtain ⟨r,s,g,u,v⟩ := f.split hk hl
  exact ⟨r,t+s,by rw [←add_sub_cancel t a,g]; abel,
    u.exact,(boundary_exact L e).add v.exact⟩

theorem glue_germs [NormalSpace X] (hk : IsClosed K) (hl : IsClosed L)
    (ha : Cocycle K a) (hb : Cocycle L b) (g : Exact (K ∩ L) (a-b)) :
    ∃ c : Form X p, Cocycle (K ∪ L) c ∧ Exact K (c-a) ∧ Exact L (c-b) := by
  obtain ⟨r,s,e,u,v⟩ := g.split hk hl
  have f : a-r = b+s := by rw [show a = r+s+b from sub_eq_iff_eq_add.mp e]; abel
  exact ⟨a-r,(ha.sub u.closed).union (by rw [f]; exact hb.add v.closed),
    by rw [show a-r-a = -r by abel]; exact u.neg,
    by rw [f,add_sub_cancel_left]; exact v⟩

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDFaithful
section


/-! # The Mayer–Vietoris argument for injectivity -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

variable [NormalSpace X] (R : Duality z K) (S : Duality z L) (T : Duality z (K ∩ L))
include R S T

theorem resolve (h : p+(q+1)=d) (ha : Cocycle (K ∩ L) a)
    (e : Connects K L (dual z h T.closed ha) 0) :
    ∃ b c, a = b+c ∧ Cocycle K b ∧ Cocycle L c := by
  obtain ⟨u,v,f⟩ := e.kernel
  obtain ⟨b,hb,rfl⟩ := R.onto h u
  obtain ⟨c,hc,rfl⟩ := S.onto h v
  have g := T.eq h ha ((hb.smaller Set.inter_subset_left).add
    (hc.smaller Set.inter_subset_right)) (by
      rw [dual_add,←dual_shrink z h R.closed T.closed hb Set.inter_subset_left,
        ←dual_shrink z h S.closed T.closed hc Set.inter_subset_right]
      exact f)
  obtain ⟨r,s,t,i,j⟩ := g.split R.closed S.closed
  exact ⟨b+r,c+s,by rw [show a = r+s+(b+c) from sub_eq_iff_eq_add.mp t]; abel,
    hb.add i.closed,hc.add j.closed⟩

theorem kill_step {a : Form X (p+1)} (h : p+1+q=d) (ha : Cocycle (K ∪ L) a)
    (e : dual z h (R.closed.union S.closed) ha = 0)
    (u : Exact K a) (v : Exact L a) : Exact (K ∪ L) a := by
  obtain ⟨b,hb⟩ := u.primitive
  obtain ⟨c,hc⟩ := v.primitive
  have hw : Cocycle (K ∩ L) (c-b) := by
    rw [Cocycle,map_sub,show diff c - diff b = (a-diff b) - (a-diff c) by abel]
    exact (hb.smaller Set.inter_subset_left).sub (hc.smaller Set.inter_subset_right)
  have he : diff (c-b) = (a-diff b) + -(a-diff c) := by rw [map_sub]; abel
  have g : p+(q+1)=d := by omega
  have k := cap_connects z h g R.closed S.closed hw he hb hc.neg
  rw [dual_sub z h _ ha (closed_diff _ b),e,dual_diff,sub_self,smul_zero] at k
  obtain ⟨f,j,ef,lf,lj⟩ := resolve R S T g hw k
  refine ⟨_,⟨b+f,rfl⟩,Vanish.union ?_ ?_⟩
  · rw [map_add,←sub_sub]
    exact hb.sub lf
  rw [show b+f = c-j by rw [show c = f+j+b from sub_eq_iff_eq_add.mp ef]; abel,
    map_sub,sub_sub_eq_add_sub]
  rw [show a+diff j-diff c = a-diff c+diff j by abel]
  exact hc.add lj

theorem kill_union (h : p+q=d) (ha : Cocycle (K ∪ L) a)
    (e : dual z h (R.closed.union S.closed) ha = 0) : Exact (K ∪ L) a := by
  have u := R.faithful h (ha.smaller Set.subset_union_left)
    ((dual_shrink z h (R.closed.union S.closed) R.closed ha Set.subset_union_left).symm.trans
      (by rw [e,map_zero]))
  have v := S.faithful h (ha.smaller Set.subset_union_right)
    ((dual_shrink z h (R.closed.union S.closed) S.closed ha Set.subset_union_right).symm.trans
      (by rw [e,map_zero]))
  cases p with
  | zero => exact (u.zero.union v.zero).exact
  | succ p => exact kill_step R S T h ha e u v
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDOnto
section


/-! # The Mayer–Vietoris argument for surjectivity -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

variable [NormalSpace X] (R : Duality z K) (S : Duality z L) (T : Duality z (K ∩ L))
include R S T

theorem lift_overlap (h : p+q=d) (y : GroupAt (K ∪ L) q) :
    ∃ a : Form X p, ∃ ha : Cocycle (K ∪ L) a,
      ∃ x, Connects K L x (y - dual z h (R.closed.union S.closed) ha) := by
  obtain ⟨b,hb,b'⟩ := R.onto h (shrink Set.subset_union_left q y)
  obtain ⟨c,hc,c'⟩ := S.onto h (shrink Set.subset_union_right q y)
  have f := T.eq h (hb.smaller Set.inter_subset_left) (hc.smaller Set.inter_subset_right) (by
    rw [←dual_shrink z h R.closed T.closed hb Set.inter_subset_left,
      ←dual_shrink z h S.closed T.closed hc Set.inter_subset_right,b',c',composite,composite])
  obtain ⟨a,ha,k,l⟩ := glue_germs R.closed S.closed hb hc f
  refine ⟨a,ha,Connects.lift _ ?_ ?_⟩
  · rw [map_sub,dual_shrink _ _ _ R.closed,
      dual_congr z h R.closed _ hb k,b',sub_self]
  rw [map_sub,dual_shrink _ _ _ S.closed,
    dual_congr z h S.closed _ hc l,c',sub_self]

theorem lift_positive (h : p+1+q=d) (x : GroupAt (K ∩ L) (q+1))
    (y : GroupAt (K ∪ L) q) (e : Connects K L x y) :
    ∃ a : Form X (p+1), ∃ ha : Cocycle (K ∪ L) a, dual z h (R.closed.union S.closed) ha = y := by
  have g : p+(q+1)=d := by omega
  obtain ⟨b,hb,rfl⟩ := T.onto g x
  obtain ⟨r,s,f,t,u⟩ := hb.split R.closed S.closed
  have k := cap_connects z h g R.closed S.closed hb f t u
  exact ⟨_,(boundary_union f t u).smul (-sign p),
    (dual_smul _ _ _ _ _).trans (k.unique e R.closed S.closed)⟩

variable [T2Space X]

theorem lift_union (ht : LocallyEuclidean X (d+1)) (hk : IsCompact K) (hl : IsCompact L)
    (h : p+q=d) (y : GroupAt (K ∪ L) q) :
    ∃ a : Form X p, ∃ ha : Cocycle (K ∪ L) a, dual z h (R.closed.union S.closed) ha = y := by
  obtain ⟨a,ha,x,hx⟩ := lift_overlap R S T h y
  cases p with
  | zero =>
    have ex := (detection ht (hk.inter hl)).above (show d < q+1 by omega) x
    have f : Connects K L x 0 := by
      rw [ex]
      refine ⟨0,0,0,?_,?_,by simp,AddSubgroup.zero_mem _,AddSubgroup.zero_mem _,?_,?_⟩
      all_goals first | exact (zero _).mpr (AddSubgroup.zero_mem _) |
        rw [Good,map_zero]; exact AddSubgroup.zero_mem _
    exact ⟨a,ha,(sub_eq_zero.mp (hx.unique f R.closed S.closed)).symm⟩
  | succ p =>
    obtain ⟨b,hb,f⟩ := lift_positive R S T h x _ hx
    exact ⟨a+b,ha.add hb,by rw [dual_add,f,add_sub_cancel]⟩

theorem Duality.union (ht : LocallyEuclidean X (d+1)) (hk : IsCompact K) (hl : IsCompact L) :
    Duality z (K ∪ L) :=
  ⟨R.closed.union S.closed,lift_union R S T ht hk hl,fun {_ _} h {_} ↦ kill_union R S T h⟩
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDLimit
section


/-! # Duality under shrinking compact neighborhoods -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

theorem Duality.empty (z : cycles X d) : Duality z ∅ where
  closed := isClosed_empty
  onto _ x := ⟨0,closed_zero _,(Rel.empty _ (fun _ ↦ by simp) _).trans
    (Rel.empty _ (fun _ ↦ by simp) x).symm⟩
  faithful {_ _} _ {_} _ _ := Vanish.exact (Set.empty_subset _)

theorem Exact.smaller (h : Exact K a) (f : L ⊆ K) : Exact L a := by
  obtain ⟨b,e,g⟩ := h
  exact ⟨b,e,g.smaller f⟩

variable [T2Space X]

theorem Duality.limit (hc : IsCompact K) (f : Enclosed (Duality z) K) : Duality z K := by
  refine ⟨hc.isClosed,?_,?_⟩
  · intro p q h x
    obtain ⟨U,o,i,y,rfl⟩ := extend_class x
    obtain ⟨L,_,D,j,k⟩ := f U o i
    obtain ⟨a,ha,t⟩ := D.onto h (shrink k q y)
    exact ⟨a,ha.smaller (j.trans interior_subset),by
      rw [←dual_shrink z h D.closed hc.isClosed ha (j.trans interior_subset),t,composite]⟩
  intro p q h a ha e
  obtain ⟨L,_,D,j,k⟩ := f _ (off_open (diff a)) ha
  have g : Cocycle L a := k
  let y := dual z h D.closed g
  have t : shrink j q (shrink interior_subset q y) = 0 := by
    rw [composite]
    unfold y
    rw [dual_shrink _ _ _ hc.isClosed]
    exact e
  obtain ⟨V,o,i,l,u⟩ := locally_zero isOpen_interior j _ t
  obtain ⟨A,_,E,b,w⟩ := f _ o i
  refine (E.faithful h (g.smaller (w.trans (l.trans interior_subset))) ?_).smaller
    (b.trans interior_subset)
  rw [←dual_shrink z h D.closed E.closed g,←composite (l.trans interior_subset) w,
    ←composite interior_subset l,u,map_zero]

variable [NormalSpace X]

theorem Duality.stable (h : LocallyEuclidean X (d+1)) (z : cycles X d) :
    Stable (Duality z) :=
  ⟨Duality.empty z,fun hk hl r s t ↦ Duality.union r s t h hk hl⟩

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDCorrection
section


/-! # A chain correction fixing all small simplices -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

theorem tiny_zero (f : Covers F) (c : Chain X 0) : c ∈ tiny F 0 := by
  refine buildAny (fun _ ↦ True) (fun _ ↦ trivial) c _ ?_
  intro s _
  obtain ⟨U,_,r,g⟩ := f (s (centre 0))
  refine tiny_support g (support_of fun x ↦ ?_)
  rwa [show x = centre 0 from Subtype.ext (funext fun i ↦
    (Horn.zero_coord _ i).trans (Horn.zero_coord _ i).symm)]

structure Correction (F : Set X → Prop) (H : Chain X n →+ Chain X (n+1)) : Prop where
  fixed : ∀ c ∈ tiny F n, H c = 0
  edge : ∀ c : Chain X (n+1), boundary n c + boundary n (H (boundary n c)) ∈ tiny F n

variable {H : Chain X n →+ Chain X (n+1)}

theorem Correction.adjust (g : Correction F H) (f : Covers F) (c : Chain X (n+1)) :
    ∃ b : Chain X (n+2), (c ∈ tiny F (n+1) → b = 0) ∧
      c + H (boundary n c) + boundary (n+1) b ∈ tiny F (n+1) := by
  by_cases hc : c ∈ tiny F (n+1)
  · refine ⟨0,fun _ ↦ rfl,?_⟩
    rw [g.fixed _ (tiny_edge hc),map_zero,add_zero,add_zero]
    exact hc
  let w := c + H (boundary n c)
  obtain ⟨k,hk⟩ := (tiny_cut f w).exists
  have hw : boundary n w ∈ tiny F n := by unfold w; rw [map_add]; exact g.edge c
  refine ⟨fillIn k _ w,fun e ↦ False.elim (hc e),?_⟩
  change w + boundary (n+1) (fillIn k _ w) ∈ _
  rw [deformation,←add_sub_assoc,add_sub_cancel]
  exact (tiny F _).sub_mem hk (filler hw k)

theorem Correction.next (g : Correction F H) (f : Covers F) :
    ∃ T : Chain X (n+1) →+ Chain X (n+2), Correction F T := by
  choose b hb he using fun s : C(Simplex (n+1),X) ↦ g.adjust f (of s)
  let T : Chain X (n+1) →+ Chain X (n+2) := FreeAbelianGroup.lift b
  have t (s) : T (of s) = b s := FreeAbelianGroup.lift.of b s
  have e (c : Chain X (n+1)) :
      c + H (boundary n c) + boundary (n+1) (T c) ∈ tiny F (n+1) := by
    let u := (AddMonoidHom.id _ + H.comp (boundary n)) + (boundary (n+1)).comp T
    refine (buildAny (fun _ ↦ True) (fun _ ↦ trivial) c).inside u _ ?_
    intro s _
    change of s + H (boundary n (of s)) + boundary (n+1) (T (of s)) ∈ _
    rw [t]
    exact he _
  refine ⟨T,?_,?_⟩
  · intro c hc
    exact AddSubgroup.mem_bot.mp (tiny_map T ⊥ (fun A ha a h ↦
      support_test T ⊥ (fun s hs ↦ AddSubgroup.mem_bot.mpr
        ((t s).trans (hb s (tiny_support ha (support_of hs))))) h) hc)
  intro c
  have y := e (boundary _ c)
  rwa [square,map_zero,add_zero] at y

theorem correction (f : Covers F) (n : ℕ) :
    ∃ H : Chain X n →+ Chain X (n+1), Correction F H := by
  induction n with
  | zero => exact ⟨0,fun _ _ ↦ rfl,fun _ ↦ tiny_zero f _⟩
  | succ n ih =>
    obtain ⟨_,g⟩ := ih
    exact g.next f
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDStraighten
section


/-! # Comparing germ cochains with ordinary cocycles on an entire space -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

theorem full_cover (h : Vanish Set.univ a) : Covers (fun A ↦ ZeroOn A a) :=
  fun x ↦ h (Set.mem_univ x)

theorem kill_small {t : Chain X p} (h : t ∈ tiny (fun A ↦ ZeroOn A a) p) :
    a t = 0 := AddSubgroup.mem_bot.mp (tiny_map a ⊥
      (fun _ g x hx ↦ AddSubgroup.mem_bot.mpr (g x hx)) h)

theorem straighten (g : Cocycle Set.univ a) :
    ∃ b : Form X p, diff b = 0 ∧ Vanish Set.univ (a-b) := by
  have f := full_cover g
  obtain ⟨H,e⟩ := correction f p
  refine ⟨a+(diff a).comp H,?_,?_⟩
  · apply AddMonoidHom.ext
    intro u
    obtain ⟨w,_,hw⟩ := e.adjust f u
    have y := kill_small hw
    rw [map_add,map_add,show diff a (boundary _ w) = 0 from
      DFunLike.congr_fun (diff_sq a) w,add_zero] at y
    exact y
  intro x _
  obtain ⟨U,o,u,t⟩ := f x
  refine ⟨U,o,u,fun s hs ↦ ?_⟩
  rw [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    e.fixed _ (tiny_support t hs),map_zero,add_zero,sub_self]

theorem boundary_of_vanish (g : diff a = 0) (h : Vanish Set.univ a) : Boundary a := by
  have f := full_cover h
  cases p with
  | zero => exact show a = 0 from AddMonoidHom.ext fun c ↦ kill_small (tiny_zero f c)
  | succ p =>
    obtain ⟨H,e⟩ := correction f p
    refine ⟨-(a.comp H),AddMonoidHom.ext fun c ↦ ?_⟩
    obtain ⟨w,_,hw⟩ := e.adjust f c
    have y := kill_small hw
    rw [map_add,map_add,show a (boundary _ w) = 0 from
      DFunLike.congr_fun g w,add_zero] at y
    exact (eq_neg_of_add_eq_zero_left y).symm

theorem boundary_of_exact (g : diff a = 0) (h : Exact Set.univ a) : Boundary a := by
  obtain ⟨b,hb,e⟩ := h
  have t := boundary_of_vanish (by rw [map_sub,g,hb.closed,sub_self]) e
  have v := zero_boundary.sub hb
  rw [zero_sub] at v
  have r := t.sub v
  rwa [sub_neg_eq_add,sub_add_cancel] at r

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDPullback
section


/-! # Functoriality and extension of ambient cochains -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

variable {Z : Type w} [TopologicalSpace Z]

def pull (f : C(X,Y)) : Form Y p →+ Form X p where
  toFun a := a.comp (chains _ f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pull_comp (f : C(X,Y)) (g : C(Y,Z)) (a : Form Z p) :
    pull f (pull g a) = pull (g.comp f) a :=
  AddMonoidHom.ext fun c ↦ congrArg a (chains_comp f g c).symm

theorem pull_identity (a : Form X p) : pull (ContinuousMap.id X) a = a :=
  AddMonoidHom.ext fun c ↦ congrArg a (chains_id c)

theorem diff_pull (f : C(X,Y)) (a : Form Y p) : diff (pull f a) = pull f (diff a) :=
  AddMonoidHom.ext fun c ↦ congrArg a (natural f c).symm

theorem pull_closed (f : C(X,Y)) {a : Form Y p} (g : diff a = 0) : diff (pull f a) = 0 := by
  rw [diff_pull,g,map_zero]

theorem Boundary.pull (f : C(X,Y)) {a : Form Y p} (g : Boundary a) :
    Boundary (Germ.pull f a) := by
  cases p with
  | zero =>
    change a = 0 at g
    exact show Germ.pull f a = 0 by rw [g,map_zero]
  | succ p =>
    obtain ⟨b,rfl⟩ := g
    exact ⟨_,diff_pull f b⟩

theorem Vanish.pull {D : Set Y} {f : C(X,Y)} {a : Form Y p} (g : Vanish D a)
    (h : Set.MapsTo f K D) : Vanish K (Germ.pull f a) := by
  intro x hx
  obtain ⟨V,o,t,u⟩ := g (h hx)
  exact ⟨_,o.preimage f.continuous,t,fun c hc ↦ u _ (support_image hc f (fun _ e ↦ e))⟩

theorem Cocycle.pull {D : Set Y} {f : C(X,Y)} {a : Form Y p} (g : Cocycle D a)
    (h : Set.MapsTo f K D) : Cocycle K (Germ.pull f a) := by
  rw [Cocycle,diff_pull]
  exact Vanish.pull g h

theorem Exact.pull {D : Set Y} {f : C(X,Y)} {a : Form Y p} (g : Exact D a)
    (h : Set.MapsTo f K D) : Exact K (Germ.pull f a) := by
  obtain ⟨b,u,v⟩ := g
  exact ⟨_,u.pull f,by rw [←map_sub]; exact v.pull h⟩

theorem pull_onto (U : Set X) (a : Form U p) : ∃ b : Form X p, pull (inclusion U) b = a := by
  let f := fun s : C(Simplex p,U) ↦ (inclusion U).comp s
  have e : Function.Injective f := fun s t h ↦
    ContinuousMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun h x)
  refine ⟨FreeAbelianGroup.lift (Function.extend f (fun s ↦ a (of s)) 0),?_⟩
  apply FreeAbelianGroup.lift.ext
  intro s
  change FreeAbelianGroup.lift _ (chains p (inclusion U) (of s)) = _
  rw [chains_simplex,FreeAbelianGroup.lift.of]
  exact e.extend_apply (fun s ↦ a (of s)) 0 s

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDNeighborhood
section


/-! # Actual cocycles on neighborhoods represent closed germs -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

def inclMap (h : U ⊆ V) : C(U,V) :=
  ⟨fun x ↦ ⟨x.val,h x.prop⟩, continuous_subtype_val.subtype_mk _⟩

theorem Vanish.recover (o : IsOpen U)
    (e : Vanish Set.univ (Germ.pull (inclusion U) a)) : Vanish U a := by
  intro x hx
  let u : U := ⟨x,hx⟩
  obtain ⟨V,g,t,j⟩ := e (Set.mem_univ u)
  let A := Subtype.val '' V
  have i : A ⊆ U := by rintro _ ⟨v,_,rfl⟩; exact v.prop
  refine ⟨A,o.isOpenMap_subtype_val _ g,⟨u,t,rfl⟩,zero_test fun s hs ↦ ?_⟩
  let f : C(Simplex p,U) := ⟨fun y ↦ ⟨s y,i (hs y)⟩,s.continuous.subtype_mk _⟩
  have h (y) : f y ∈ V := by
    obtain ⟨v,hv,hvy⟩ := hs y
    exact (show v = f y from Subtype.ext hvy) ▸ hv
  have k := j _ (support_of h)
  change a (chains p (inclusion U) (of f)) = 0 at k
  rw [chains_simplex] at k
  exact k

theorem Vanish.from_eq (o : IsOpen U) (e : Germ.pull (inclusion U) a = 0) : Vanish U a :=
  Vanish.recover o (by rw [e]; exact vanish_zero _)

theorem Exact.from_boundary (o : IsOpen U) (e : Boundary (Germ.pull (inclusion U) a)) :
    Exact U a := by
  cases p with
  | zero => exact (Vanish.from_eq o e).exact
  | succ p =>
    obtain ⟨b,hb⟩ := e
    obtain ⟨c,rfl⟩ := pull_onto U b
    exact ⟨diff c,⟨_,rfl⟩,Vanish.from_eq o (by rw [map_sub,←diff_pull,hb,sub_self])⟩

/-- Replace a closed germ by a representative closed on an entire neighborhood. -/
theorem neighborhood (g : Cocycle K a) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∃ b : Form X p,
      Vanish U (a-b) ∧ diff (Germ.pull (inclusion U) b) = 0 := by
  let U := Off (diff a)
  have t : Cocycle U a := Set.Subset.rfl
  have y : Cocycle Set.univ (Germ.pull (inclusion U) a) :=
    t.pull (fun x _ ↦ x.prop)
  obtain ⟨c,hc,j⟩ := straighten y
  obtain ⟨b,rfl⟩ := pull_onto U c
  exact ⟨U,off_open _,g,b,Vanish.recover (off_open _) (by rw [map_sub]; exact j),hc⟩

theorem smaller_closed (i : V ⊆ U) (g : diff (Germ.pull (inclusion U) a) = 0) :
    diff (Germ.pull (inclusion V) a) = 0 := by
  have e := pull_closed (inclMap i) g
  rw [pull_comp] at e
  exact e

theorem closed_on (o : IsOpen U) (h : K ⊆ U) (g : diff (Germ.pull (inclusion U) a) = 0) :
    Cocycle K a := Vanish.smaller (Vanish.from_eq o (by rw [←diff_pull,g])) h

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDHomotopy
section



/-! # Cochain homotopy invariance in all nonnegative degrees -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

theorem homotopy {f g : C(X,Y)} (h : f.Homotopic g) {a : Form Y p} (e : diff a = 0) :
    Boundary (pull f a - pull g a) := by
  obtain ⟨u⟩ := h.symm
  cases p with
  | zero =>
    change pull f a - pull g a = 0
    apply AddMonoidHom.ext
    intro c
    change a (chains _ f c) - a (chains _ g c) = 0
    rw [←map_sub,←prism_zero u]
    exact DFunLike.congr_fun e _
  | succ p =>
    refine ⟨a.comp (cylinder u p),AddMonoidHom.ext fun c ↦ ?_⟩
    change a (cylinder u p (boundary p c)) = a (chains _ f c) - a (chains _ g c)
    rw [←map_sub,←prism_identity u,map_add,show a (boundary _ _) = 0 from
      DFunLike.congr_fun e _,zero_add]

theorem contractible [ContractibleSpace X] {a : Form X (p+1)} (e : diff a = 0) : Boundary a := by
  obtain ⟨x,h⟩ := id_nullhomotopic X
  have f := homotopy h e
  rw [pull_identity] at f
  have k : Boundary (pull (ContinuousMap.const X x) a) := by
    refine ⟨a.comp (elevate p x),AddMonoidHom.ext fun c ↦ ?_⟩
    change a (elevate p x (boundary _ c)) = a (chains _ (ContinuousMap.const X x) c)
    rw [←constant_homotopy x,map_add,show a (boundary _ _) = 0 from
      DFunLike.congr_fun e _,zero_add]
  have y := f.sub (zero_boundary.sub k)
  rwa [zero_sub,sub_neg_eq_add,sub_add_cancel] at y

theorem constant_pull (x : X) (a : Form X 0) :
    pull (ContinuousMap.const X x) a =
      a (of (ContinuousMap.const _ x)) • Components.mass0 X := by
  apply FreeAbelianGroup.lift.ext
  intro s
  change a (chains 0 (ContinuousMap.const X x) (of s)) = _
  rw [chains_simplex,ContinuousMap.const_comp,AddMonoidHom.smul_apply,Components.mass_single,
    zsmul_eq_mul,Int.cast_id,mul_one]

theorem constant [ContractibleSpace X] {a : Form X 0} (e : diff a = 0) :
    ∃ r : ℤ, a = r • Components.mass0 X := by
  obtain ⟨x,h⟩ := id_nullhomotopic X
  have f := homotopy h e
  rw [pull_identity,constant_pull] at f
  exact ⟨_,sub_eq_zero.mp f⟩

theorem mass_pull (f : C(X,Y)) : pull f (Components.mass0 Y) = Components.mass0 X := by
  apply FreeAbelianGroup.lift.ext
  intro s
  change Components.mass0 Y (chains 0 f (of s)) = _
  rw [chains_simplex,Components.mass_single,Components.mass_single]

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDContract
section



/-! # Contractible neighborhoods of a convex support -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

open Metric
variable {P : Patch X d}

theorem image_contract (P : Patch X d) {A : Set (Supports.Model d)} (h : A ⊆ P.region)
    (hv : Convex ℝ A) (hne : A.Nonempty) : ContractibleSpace (P.image A) := by
  haveI := hv.contractibleSpace hne
  let f := P.out.comp (inclMap h)
  have i : IsEmbedding (inclMap h) := IsEmbedding.of_comp (inclMap h).continuous
    continuous_subtype_val IsEmbedding.subtypeVal
  have j : IsEmbedding f := P.embedding.isEmbedding.comp i
  have e : P.image A = Set.range f := by
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨_,hy⟩,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨inclMap h y,y.prop,rfl⟩
  rw [e]
  exact j.toHomeomorph.symm.contractibleSpace

theorem open_contract (h : P.Piece K) (k : K.Nonempty) (o : IsOpen U) (e : K ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ContractibleSpace V := by
  obtain ⟨S,f,c,t,rfl⟩ := h
  have g : S ⊆ P.pre U := fun x hx ↦
    ⟨⟨x,f hx⟩,e ⟨⟨x,f hx⟩,hx,rfl⟩,rfl⟩
  obtain ⟨r,hr,u⟩ := c.exists_thickening_subset_open (P.pre_open o) g
  have a := self_subset_thickening hr S
  refine ⟨P.image (thickening r S),P.image_open isOpen_thickening,
    P.image_mono a,P.image_small u,image_contract P (u.trans (P.pre_le U)) (t.thickening r) ?_⟩
  obtain ⟨_,x,hx,_⟩ := k
  exact ⟨x.val,a hx⟩

theorem representative (h : P.Piece K) (k : K.Nonempty) (g : Cocycle K a) :
    ∃ (V : Set X), IsOpen V ∧ K ⊆ V ∧ ContractibleSpace V ∧
    ∃ b : Form X p, Vanish K (a-b) ∧ diff (pull (inclusion V) b) = 0 := by
  obtain ⟨U,o,i,b,f,e⟩ := neighborhood g
  obtain ⟨V,t,l,w,c⟩ := open_contract h k o i
  exact ⟨V,t,l,c,b,f.smaller i,smaller_closed w e⟩

theorem exact_positive (h : P.Piece K) (k : K.Nonempty) {a : Form X (p+1)}
    (g : Cocycle K a) : Exact K a := by
  obtain ⟨V,o,i,t,b,u,e⟩ := representative h k g
  have b' := (Exact.from_boundary o (contractible e)).smaller i
  exact sub_add_cancel a b ▸ (u.exact.add b')

theorem degree_zero (h : P.Piece K) (k : K.Nonempty) {a : Form X 0} (g : Cocycle K a) :
    ∃ r : ℤ, Vanish K (a - r • Components.mass0 X) := by
  obtain ⟨V,o,i,t,b,u,e⟩ := representative h k g
  obtain ⟨r,hr⟩ := constant e
  have w : Vanish V (b - r • Components.mass0 X) :=
    Vanish.from_eq o (by rw [map_sub,map_zsmul,mass_pull,hr,sub_self])
  exact ⟨r,by rw [←sub_add_sub_cancel a b]; exact u.add (w.smaller i)⟩
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDUnit
section


/-! # Capping by the unit in degree zero -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

theorem back_zero (h : 0+n=n) : Integral.back h = ContinuousMap.id (Simplex n) := by
  rw [Integral.back,←affine_id]
  apply congrArg affine
  funext t
  exact Fin.ext (Nat.zero_add _)

theorem unit_cap (h : 0+n=n) (c : Chain X n) : capChain h (Components.mass0 X) c = c := by
  have f : capChain h (Components.mass0 X) = AddMonoidHom.id _ := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [cap_of,Components.mass_single,one_smul,back_zero]
    rfl
  exact DFunLike.congr_fun f c

theorem unit_closed (K : Set X) : Cocycle K (Components.mass0 X) :=
  closed_of K (AddMonoidHom.ext fun c ↦ Components.mass_zero c)

theorem unit_dual (z : cycles X d) (hk : IsClosed K) :
    dual z (Nat.zero_add d) hk (unit_closed K) = value K d (cl d z) := by
  obtain ⟨k,g,e⟩ := (emits z (Nat.zero_add d) hk (unit_closed K)).exists
  rw [←e]
  change box g = box ((incl Kᶜ d z).prop)
  rw [same,evaluate,unit_cap]
  exact cut_rel k ((incl Kᶜ d z).prop)

theorem unit_image (z : cycles X d) (hk : IsClosed K) (r : ℤ) :
    dual z (Nat.zero_add d) hk ((unit_closed K).smul r) = r • value K d (cl d z) := by
  rw [dual_smul,unit_dual]

theorem nonzero_multiple {G : Type u} [AddCommGroup G] {y : G}
    (h : Supports.Generates y) (e : G ≃+ ℤ) (r : ℤ) (hr : r • y = 0) : r = 0 := by
  obtain ⟨a,ha⟩ := h (e.symm 1)
  change a • y = _ at ha
  have f := congrArg e (show r • e.symm 1 = 0 by rw [←ha,smul_comm,hr,smul_zero])
  simpa only [map_zsmul,e.apply_symm_apply,zsmul_eq_mul,Int.cast_id,mul_one,map_zero] using f
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDManifoldDuality
section


/-! # Integral duality for all compact supports of an oriented manifold -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

variable [T2Space X]

theorem piece_concentrated {P : Patch X d} (f : P.Piece K) {w : X} (hw : w ∈ K) :
    Concentrated Kᶜ d := by
  have t : w ∈ P.base := by
    obtain ⟨S,_,_,_,rfl⟩ := f
    exact P.inside S hw
  exact (Patch.at_point t).transport fun n ↦ (AddEquiv.ofBijective _ (f.bij (n:=n) hw)).symm

theorem piece_generated {P : Patch X d} (f : P.Piece K) (k : K.Nonempty)
    (o : Fundamental (cl d z)) : Supports.Generates (value K d (cl d z)) := by
  obtain ⟨w,hw⟩ := k
  exact (local_generator f hw).mpr (o.local_value w)

theorem piece_duality {P : Patch X d} (f : P.Piece K) (o : Fundamental (cl d z)) :
    Duality z K := by
  rcases K.eq_empty_or_nonempty with rfl|k
  · exact Duality.empty z
  have c := piece_concentrated f k.choose_spec
  have g := piece_generated f k o
  have hk := f.compact.isClosed
  refine ⟨hk,?_,?_⟩
  · intro p q h x
    cases p with
    | zero =>
      rw [Nat.zero_add] at h
      subst q
      obtain ⟨a,ha⟩ := g x
      exact ⟨_,(unit_closed K).smul a,(unit_image z hk a).trans ha⟩
    | succ p =>
      exact ⟨0,closed_zero K,((vanish_zero K).dual_zero _ _ _).trans (c.off _ (by omega) x).symm⟩
  intro p q h a ha e
  cases p with
  | succ p => exact exact_positive f k ha
  | zero =>
    rw [Nat.zero_add] at h
    subst q
    obtain ⟨r,hr⟩ := degree_zero f k ha
    have E := (unit_image z hk r).symm.trans
      ((dual_congr z _ hk ha ((unit_closed K).smul r) hr.exact).symm.trans e)
    rw [nonzero_multiple g c.top.some r E,zero_smul,_root_.sub_zero] at hr
    exact hr.exact

/-- The cap map on germs of cochains at each compact subset is an isomorphism,
with no regularity assumptions on the subset. -/
theorem duality [NormalSpace X] (h : LocallyEuclidean X (d+1))
    (o : Fundamental (cl d z)) (hc : IsCompact K) : Duality z K :=
  compact_induction (Duality.stable h z) hc h (fun f ↦ piece_duality f o) Duality.limit


end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDRetract
section


/-! # Comparing cochain germs with restriction to a neighborhood retract -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

structure Retracts (K : Set X) : Prop where
  back : ∃ U, IsOpen U ∧ ∃ i : K ⊆ U,
    ∃ r : C(U,K), r.comp (inclMap i) = ContinuousMap.id K
  deform : ∀ U, IsOpen U → ∀ i : K ⊆ U, ∃ V, IsOpen V ∧ K ⊆ V ∧
    ∃ k : V ⊆ U, ∃ r : C(V,K), (inclMap k).Homotopic ((inclMap i).comp r)

theorem retract_full (X : Type u) [TopologicalSpace X] : Retracts (Set.univ : Set X) := by
  refine ⟨⟨_,isOpen_univ,Set.Subset.rfl,ContinuousMap.id _,rfl⟩,?_⟩
  intro U o i
  exact ⟨U,o,i,Set.Subset.rfl,inclMap (Set.subset_univ _),ContinuousMap.Homotopic.refl _⟩

theorem inc_maps (K : Set X) : Set.MapsTo (inclusion K) Set.univ K := fun x _ ↦ x.prop

theorem Retracts.extend (R : Retracts K) (t : Form K p) (e : diff t = 0) :
    ∃ a : Form X p, Cocycle K a ∧ pull (inclusion K) a = t := by
  obtain ⟨U,o,i,r,h⟩ := R.back
  obtain ⟨a,ha⟩ := pull_onto U (pull r t)
  refine ⟨a,closed_on o i (by rw [ha]; exact pull_closed r e),?_⟩
  change pull ((inclusion U).comp (inclMap i)) a = t
  rw [←pull_comp,ha,pull_comp,h,pull_identity]

theorem Boundary.add (h : Boundary a) (g : Boundary b) : Boundary (a+b) := by
  have t := h.sub (zero_boundary.sub g)
  rwa [zero_sub,sub_neg_eq_add] at t

theorem Retracts.reflect (R : Retracts K) (g : Cocycle K a)
    (e : Boundary (pull (inclusion K) a)) : Exact K a := by
  obtain ⟨U,o,i,b,hb,t⟩ := neighborhood g
  obtain ⟨V,w,j,k,r,h⟩ := R.deform _ o i
  have z : Boundary (pull (inclusion K) b) := by
    apply boundary_of_exact (smaller_closed i t)
    have v := (hb.smaller i).exact.pull (inc_maps K)
    rw [map_sub] at v
    have f := (boundary_exact Set.univ e).sub v
    rwa [sub_sub_cancel] at f
  have q := (homotopy h t).add ((z.pull r))
  rw [pull_comp,pull_comp] at q
  have m : (inclusion U).comp ((inclMap i).comp r) = (inclusion K).comp r := rfl
  rw [m,←pull_comp r,sub_add_cancel] at q
  have p := (Exact.from_boundary (a:=b) w q).smaller j
  exact sub_add_cancel a b ▸ ((hb.smaller i).exact.add p)
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDGraph
section


/-! # The graph of the compact duality isomorphism -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {z : cycles X d} {h : p+1+q=d}
    {x y : GroupAt K q} {b c : Coh K p} {hk : IsClosed K}

def Graph (z : cycles X d) (h : p+1+q=d) (hk : IsClosed K) (b : Coh K p)
    (y : GroupAt K q) : Prop :=
  ∃ t : Integral.closed K p, ∃ a : Form X (p+1), ∃ ha : Cocycle K a,
    pull (inclusion K) a = t.val ∧ cls p t = b ∧ dual z h hk ha = y

theorem Graph.domain (R : Retracts K) (z : cycles X d) (h : p+1+q=d) (hk : IsClosed K)
    (b : Coh K p) : ∃ y, Graph z h hk b y := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=K) p).range b
  obtain ⟨a,ha,e⟩ := R.extend t.val (Integral.vanishes t)
  exact ⟨_,t,a,ha,e,rfl,rfl⟩

theorem Graph.range (D : Duality z K) (h : p+1+q=d)
    (y : GroupAt K q) : ∃ b, Graph z h D.closed b y := by
  obtain ⟨a,g,rfl⟩ := D.onto h y
  obtain ⟨U,o,i,b,hb,t⟩ := neighborhood g
  let c : Integral.closed K p :=
    ⟨pull (inclusion K) b,fun _ ↦ DFunLike.congr_fun (smaller_closed i t) _⟩
  have j := closed_on o i t
  exact ⟨_,c,b,j,rfl,rfl,(dual_congr z h D.closed g j (hb.smaller i).exact).symm⟩

theorem Graph.add (e : Graph z h hk b x) (f : Graph z h hk c y) :
    Graph z h hk (b+c) (x+y) := by
  obtain ⟨t,a,ha,g,rfl,rfl⟩ := e
  obtain ⟨u,a',ha',g',rfl,rfl⟩ := f
  exact ⟨t+u,a+a',ha.add ha',by rw [map_add,g,g']; rfl,map_add _ _ _,dual_add _ _ _ _ _⟩

theorem eq_class {t u : Integral.closed X p} :
    cls p t = cls p u ↔ Boundary (t.val-u.val) := by
  rw [←sub_eq_zero,←map_sub]
  change QuotientAddGroup.mk' (coboundary p).range (t-u) = 0 ↔ _
  apply Iff.trans (show QuotientAddGroup.mk' (coboundary p).range (t-u) = 0 ↔
    (t-u) ∈ (coboundary p).range from QuotientAddGroup.eq_zero_iff _)
  exact ⟨fun ⟨a,e⟩ ↦ ⟨a,congrArg Subtype.val e⟩,fun ⟨a,e⟩ ↦ ⟨a,Subtype.ext e⟩⟩

theorem Graph.functional (R : Retracts K) (e : Graph z h hk b x)
    (f : Graph z h hk b y) : x = y := by
  obtain ⟨t,a,ha,g,rfl,rfl⟩ := e
  obtain ⟨u,a',ha',g',k,rfl⟩ := f
  exact dual_congr _ _ _ _ _ (R.reflect (ha.sub ha') (by
    rw [map_sub,g,g']; exact eq_class.mp k.symm))

theorem Graph.monic (D : Duality z K) (e : Graph z h hk b x)
    (f : Graph z h hk c x) : b = c := by
  obtain ⟨t,a,ha,g,rfl,rfl⟩ := e
  obtain ⟨u,a',ha',g',rfl,k⟩ := f
  have v := (D.eq h ha ha' k.symm).pull (inc_maps K)
  rw [map_sub,g,g'] at v
  apply eq_class.mpr
  exact boundary_of_exact (by
    rw [map_sub,show diff t.val = 0 from Integral.vanishes t,
      show diff u.val = 0 from Integral.vanishes u,sub_self]) v
end Germ

end BUFM.Singular.Central.Join
end


end
