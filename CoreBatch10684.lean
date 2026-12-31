import CoreBatch10663
import CoreBatch10536
import CoreBatch00121
import CoreBatch00178
import CoreBatch00349
import CoreBatch00699
import CoreBatch10662
import CoreBatch00683
import CoreBatch10566


-- DyadSeries
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ}

theorem degree_bound : 26*(2*(D.n+6)) < D.m := by
  have a := D.size
  unfold Numbers.n Numbers.m
  omega

theorem transform (h : IsPrimitiveRoot ζ D.m) (c : ι → k) (i : ZMod D.m) :
    series (D.list e ζ) c i = ∑ j, c j*root ζ ((two D.odd).inv*(doubled (e j):ZMod D.m)*i) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Numbers.list,← root_mul h,ZMod.natCast_zmod_val,mul_comm i,exponent]

theorem laurent (h : IsPrimitiveRoot ζ D.m) (c : ι → k) (nc : ∀ i, c i≠0) :
    Nonempty (Laurent (series (D.list e ζ) c : ZMod D.m → k) (2*(D.n+6))) := by
  have inj := doubled_inj.comp e.injective
  obtain ⟨a,P,ap,la,dp,pn,ep⟩ := interval D h c nc (fun i ↦ doubled (e i))
    inj (fun i ↦ limits _) ⟨e.symm (.inl 2),by
      dsimp only
      rw [Equiv.apply_symm_apply]
      change small 2 < 0
      decide⟩
  obtain ⟨b,Q,bp,lb,dq,qn,eq⟩ := interval D h c nc (fun i ↦ -doubled (e i))
    (fun _ _ j ↦ inj (neg_injective j))
    (fun i ↦ by
      dsimp only
      have l := limits (e i)
      unfold Numbers.n
      omega)
    ⟨e.symm (.inl 0),by
      dsimp only
      rw [Equiv.apply_symm_apply]
      norm_num [doubled,small]⟩
  refine ⟨⟨sample D ζ,sample_inj D h,by rw [sample,mul_zero,root_zero],sample_add D h,
    a,b,by omega,by omega,P,Q,dp,dq,pn,qn,?_,?_⟩⟩
  · intro i
    rw [ep,transform D e h]
  intro i
  rw [eq,transform D e h]
  simp only [Int.cast_neg,mul_neg,neg_mul]

theorem triangle (h : IsPrimitiveRoot ζ D.m) (c : ι → k) (nc : ∀ i, c i≠0) :
    let u := (series (D.list e ζ) c : ZMod D.m → k)
    ∃ i j, Good u i ∧ Good u j ∧ Good u (i+j) ∧ (cycle u i j)^9 ≠ (back u i j)^9 := by
  obtain ⟨s⟩ := laurent D e h c nc
  exact s.triangle (degree_bound D) (fun _ hq ↦ no_reflection D e h nc hq)

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadPencil
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ}

theorem scalar_field [Finite k] (h : IsPrimitiveRoot ζ D.m) (hk : Nat.card k=2^(2*D.d))
    (p : Pair A B j (D.list e ζ) D.m)
    (o : Orbit (generated A B)) (eq : action (B*A⁻¹)=t o.x o.f) :
    o.Over (⊤ : Subfield k) := by
  obtain ⟨c,nc,val⟩ := coefficients p o eq
  have per : (one_step A B)^D.m = 1 := Subtype.ext p.odd_power
  have seq : (o.seq (one_step A B) : ZMod D.m → k) = series (D.list e ζ) c :=
    funext fun i ↦ val i.val
  obtain ⟨s⟩ := laurent D e h c nc
  obtain ⟨i,j,x,y,z,d⟩ := triangle D e h c nc
  rw [← seq] at x y z d
  obtain ⟨L,eL,q⟩ := o.enlarge (o.tri per x y z d)
  have many : 4 < Nat.card L := by
    apply s.many (degree_bound D)
    intro i
    rw [← seq,← o.pair per]
    exact o.weights eL q _ _
  by_cases le : L=⊤
  · rwa [← le]
  obtain ⟨r,pr,lr,fix⟩ := subfix D many hk le
  have a := s.cover (degree_bound D)
  rw [← seq] at a
  obtain ⟨u,nu,he⟩ := o.value_character per (faithful _ _) (spans p D.odd o eq) eL many fix a
  rw [seq] at he
  exact (no_twist D e h p nc pr lr nu he).elim

theorem pencil (h : IsPrimitiveRoot ζ D.m) (hk : Nat.card k=2^(2*D.d))
    (p : Pair A B j (D.list e ζ) D.m) :
    ∃ x : ι → k, ∃ f : Dual k (ι → k), Pencil (both A B) x f ∧
      ∀ v, action (B*A⁻¹) v = v + f v • x := by
  haveI := Nat.finite_of_card_ne_zero (hk.trans_ne (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)))
  obtain ⟨o,e0⟩ := start p
  have over := scalar_field D e h hk p o e0
  refine ⟨o.x,o.f,⟨o.fx,fun s ↦ ?_⟩,fun v ↦ ?_⟩
  · obtain ⟨g,eg⟩ := (over s).mp (Subfield.mem_top _)
    exact ⟨g.val,g.property,fun v ↦ (DFunLike.congr_fun eg v).trans (shear_apply _ _ _ _)⟩
  rw [e0,t_apply]

end BUFM.Dwork.Pencils.Dyad
end
#print axioms BUFM.Dwork.Pencils.Dyad.pencil

end


-- DyadInvariant
section



/-! # Invariant subspaces and transvection generation -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}



def generators (H : Subgroup (GL ι k)) : Set (GL ι k) :=
  {A | ∃ x : ι → k, ∃ f : Dual k (ι → k), Pencil H x f ∧ ∀ v, action A v = v + f v • x}

def Powered (H : Subgroup (GL ι k)) := H ≤ Subgroup.closure (generators H)

theorem powered [CharP k 2] {D : Numbers} (e : ι ≃ Index D.r) {ζ : kˣ}
    (h : IsPrimitiveRoot ζ D.m) (hk : Nat.card k=2^(2*D.d))
    {j : ι} (p : Pair A B j (D.list e ζ) D.m) :
    Powered (both A B) := by
  obtain ⟨x,f,d,a⟩ := pencil D e h hk p
  apply generates p D.odd
  intro i
  apply Subgroup.subset_closure
  refine ⟨_,_,d.conj ((both A B).pow_mem (second_mem _ _) i),fun v ↦ ?_⟩
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,a,map_add,map_smul,
    cancel_act,LinearMap.comp_apply]

theorem invariant (hg : Powered H) (W : Submodule k (ι → k))
    (h : ∀ x : ι → k, x ≠ 0 → ∀ f : Dual k (ι → k), Pencil H x f →
      ∀ y ∈ W, f y ≠ 0 → x ∈ W) :
    Invariant H W := by
  intro A hA
  have hA' : A ∈ Subgroup.closure (generators H) := hg hA
  suffices Keeps A W ∧ Keeps A⁻¹ W from this.1
  clear hA
  induction hA' using Subgroup.closure_induction with
  | mem B hb =>
    obtain ⟨x,f,ht,e⟩ := hb
    have h' (y) (hy : y ∈ W) : f y • x ∈ W := by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hf : f y = 0
      · simp [hf]
      exact W.smul_mem _ (h x hx f ht y hy hf)
    constructor
    · intro y hy
      rw [e]
      exact W.add_mem hy (h' _ hy)
    intro y hy
    have ie : action B⁻¹ y = y - f y • x := by
      rw [← cancel_inv B (y - f y • x),e,map_sub,map_smul,ht.1,smul_zero,
        sub_zero,sub_add_cancel]
    rw [ie]
    exact W.sub_mem hy (h' _ hy)
  | one => simp [Keeps]
  | mul B C _ _ ib ic =>
    rw [_root_.mul_inv_rev]
    constructor
    · intro y hy
      rw [map_mul,Module.End.mul_apply]
      exact ib.1 _ (ic.1 y hy)
    intro y hy
    rw [map_mul,Module.End.mul_apply]
    exact ic.2 _ (ib.2 y hy)
  | inv B _ ib =>
    rw [inv_inv]
    exact ib.symm

theorem has_form (hg : Powered H) (hi : Simple H)
    (hc : 1 < Fintype.card ι) :
    ∃ f, Realized H f ∧ f ≠ 0 := by
  by_contra! h
  letI := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let W : Submodule k (ι → k) := LinearMap.ker (LinearMap.proj i)
  have hw : Invariant H W := by
    apply invariant hg W
    intro x hx f hf y _ hy
    exact (hy (by rw [h f ⟨x,hx,hf⟩]; rfl)).elim
  rcases hi W hw with e|e
  · have hm : Pi.single j 1 ∈ W := by
      show (Pi.single j 1 : ι → k) i = 0
      simp [hij]
    rw [e,Submodule.mem_bot] at hm
    simpa using congrFun hm j
  have hm : Pi.single i 1 ∈ W := e.symm ▸ Submodule.mem_top
  change (Pi.single i 1 : ι → k) i = 0 at hm
  simpa using hm


end BUFM.Dwork.Pencils.Dyad
end

end


-- DyadSaturate
section


/-! # Three simultaneous nonvanishing conditions over a field of cardinality at least three -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}



theorem possible (ha : Avoid f x) (g : Dual k (ι → k)) {r : k} (nr : r ≠ 1) :
    Avoid (f+(1:k) • g) x ∨ Avoid (f+r • g) x := by
  rcases ha with h|h
  · exact Or.inl (Or.inl h)
  by_cases he : f x + g x = 0
  · right; right
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    intro he'
    exact mul_ne_zero (sub_ne_zero.mpr nr) h (by linear_combination r*he - he')
  exact Or.inl (Or.inr (by simpa using he))

theorem multi_avoid (hg : Powered H) (hi : Simple H)
    (h₂ : ∃ r : k, r ≠ 0 ∧ r ≠ 1)
    (hf : Realized H f) (hn : f ≠ 0) (ha : Avoid f x) (hb : Avoid f y)
    (hz : z ≠ 0) :
    ∃ g, Realized H g ∧ Avoid g x ∧ Avoid g y ∧ g z ≠ 0 := by
  let W : Submodule k (ι → k) := {
    carrier := {v | ∀ a, Realized H a → Avoid a x → Avoid a y → a v = 0}
    zero_mem' := fun a _ _ _ ↦ map_zero a
    add_mem' := fun hv hw a hr h₁ h₂ ↦ by rw [map_add,hv a hr h₁ h₂,hw a hr h₁ h₂,add_zero]
    smul_mem' := fun c _ hv a hr h₁ h₂ ↦ by rw [map_smul,hv a hr h₁ h₂,smul_zero] }
  have hw : Invariant H W := by
    apply invariant hg W
    intro u hu g hp v hv hgv a hr hx hy
    by_contra hau
    have no (t : k) (ht : t ≠ 0) (tx : Avoid (a+t • g) x) (ty : Avoid (a+t • g) y) :
        False := by
      have hh := hv _ (hr.pencil hp hau t) tx ty
      rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hv _ hr hx hy,zero_add] at hh
      exact mul_ne_zero ht hgv hh
    obtain ⟨r,r0,r1⟩ := h₂
    by_cases gx : g x = 0
    · rcases possible hy g r1 with e|e
      · exact no 1 one_ne_zero (hx.shift gx _) e
      exact no r r0 (hx.shift gx _) e
    by_cases gy : g y = 0
    · rcases possible hx g r1 with e|e
      · exact no 1 one_ne_zero e (hy.shift gy _)
      exact no r r0 e (hy.shift gy _)
    exact hgv (hv _ ⟨u,hu,hp⟩ (.inr gx) (.inr gy))
  rcases hi W hw with e|e
  · by_contra! h
    have hmm : z ∈ W := fun a hr hx hy ↦ h a hr hx hy
    rw [e,Submodule.mem_bot] at hmm
    exact hz hmm
  · apply False.elim
    apply hn
    apply LinearMap.ext
    intro v
    have hmm : v ∈ W := by rw [e]; exact Submodule.mem_top
    exact hmm _ hf ha hb

theorem three (hg : Powered H) (hi : Simple H)
    (h₂ : ∃ r : k, r ≠ 0 ∧ r ≠ 1) (hc : 1 < Fintype.card ι) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ g, Realized H g ∧ g x ≠ 0 ∧ g y ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨a,ha,na⟩ := has_form hg hi hc
  obtain ⟨b,hb,_,_,bx⟩ := multi_avoid hg hi h₂ ha na (.inl rfl) (.inl rfl) hx
  have nb : b ≠ 0 := fun he ↦ bx (by rw [he];rfl)
  obtain ⟨c,hc,cx,_,cy⟩ := multi_avoid hg hi h₂ hb nb (.inr bx) (.inl rfl) hy
  have nc : c ≠ 0 := fun he ↦ cy (by rw [he];rfl)
  obtain ⟨d,hd,dx,dy,dz⟩ := multi_avoid hg hi h₂ hc nc cx (.inr cy) hz
  exact ⟨d,hd,dx.resolve_left hx,dy.resolve_left hy,dz⟩


theorem mutual_some [Finite k] (hg : Powered H) (hi : Simple H)
    (hc : 1 < Fintype.card ι) : ∃ x, x ≠ 0 ∧ Mutual H x := by
  let U (x : ι → k) := {f | Pencil H x f}
  let S := {x : ι → k | x ≠ 0}
  obtain ⟨_,⟨w,hw,_⟩,_⟩ := has_form hg hi hc
  obtain ⟨x,hx,e⟩ := Set.Finite.exists_maximal_wrt U S (Set.toFinite S) ⟨w,hw⟩
  refine ⟨x,hx,fun y hy g hgy hgn ↦ ?_⟩
  by_contra! h
  have le : U x ≤ U y := fun f hf ↦ Pencil.transfer hf hgy hgn (h _ hf)
  have hg' : g ∈ U x := (e y hy le).symm ▸ (show g ∈ U y from hgy)
  exact hgn ((show Pencil H x g from hg').1)

theorem add_mutual (hx : Mutual H x) (hy : Mutual H y) (hg : Powered H)
    (hi : Simple H) (h₂ : ∃ r : k, r ≠ 0 ∧ r ≠ 1) (hc : 1 < Fintype.card ι) :
    Mutual H (x + y) := by
  by_cases nx : x = 0
  · simpa [nx] using hy
  by_cases ny : y = 0
  · simpa [ny] using hx
  by_cases nxy : x+y = 0
  · rw [nxy]; exact mutual_zero H
  obtain ⟨a,⟨z,nz,hz⟩,ax,ay,axy⟩ := three hg hi h₂ hc nx ny nxy
  obtain ⟨b,hb,bz⟩ := hy z nz a hz ay
  by_cases bx : b x = 0
  · have m₁ : Mutual H (x+z) := by simpa using hx.step hz ax 1
    have bn : b (x+z) ≠ 0 := by rwa [map_add,bx,zero_add]
    have m₂ : Mutual H (x+y+z) := by simpa [add_right_comm x z y] using m₁.step hb bn 1
    have an : a (x+y+z) ≠ 0 := by rwa [map_add,hz.1,add_zero]
    simpa using m₂.step hz an (-1)
  simpa using hx.step hb bx 1

theorem all_mutual [Finite k] (hg : Powered H) (hi : Simple H)
    (h₂ : ∃ r : k, r ≠ 0 ∧ r ≠ 1) (hc : 1 < Fintype.card ι) (x : ι → k) : Mutual H x := by
  let W : Submodule k (ι → k) := {
    carrier := {x | Mutual H x}
    zero_mem' := mutual_zero H
    add_mem' := fun ha hb ↦ add_mutual ha hb hg hi h₂ hc
    smul_mem' := fun c _ ha ↦ Mutual.smul ha c }
  have hw : Invariant H W := fun _ hA _ ha ↦ Mutual.act ha hA
  rcases hi W hw with e|e
  · obtain ⟨v,hv,hm⟩ := mutual_some hg hi hc
    have hme : v ∈ W := hm
    rw [e,Submodule.mem_bot] at hme
    exact (hv hme).elim
  show x ∈ W
  rw [e]; exact Submodule.mem_top


theorem saturation_odd [Finite k] (hg : Powered H) (hi : Simple H)
    (h₂ : ∃ r : k, r ≠ 0 ∧ r ≠ 1) (hc : 1 < Fintype.card ι) (ho : Odd (Fintype.card ι)) :
    ∀ g, Full H g := by
  by_contra h
  have hp : ∀ f, Full H f → f = 0 :=
    fun _ hf ↦ Classical.byContradiction fun hn ↦ h (saturation hi hf hn)
  have hm := all_mutual hg hi h₂ hc
  have hd : Detects H ⊤ := by
    intro x _ nx
    obtain ⟨a,⟨y,ny,ha⟩,ax,_⟩ := three hg hi h₂ hc nx nx nx
    obtain ⟨b,hb,by'⟩ := hm x _ ny _ ha ax
    exact ⟨y,Submodule.mem_top,b,hb,by'⟩
  have he := even hm hp _ hd
  rw [finrank_top,finrank_pi] at he
  exact (Nat.not_even_iff_odd.mpr ho) he


end BUFM.Dwork.Pencils.Dyad
end

end


-- DyadResult
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
open SingleBlock
variable {k ι : Type u} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    {A B : GL ι k} {j : ι} {m : ℕ} {b : ι → k}
    {x : ι → k} {f : Dual k (ι → k)}
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ}

/-- The dyadic Dwork pair generates SL in odd rank.
No classification of finite transvection groups is used. -/
theorem classification (h : IsPrimitiveRoot ζ D.m) (hk : Nat.card k=2^(2*D.d)) :
    D.classification e ζ := by
  intro A B j p
  haveI := Nat.finite_of_card_ne_zero (hk.trans_ne (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)))
  haveI : Nonempty ι := ⟨j⟩
  have l : 1<D.m := by have := D.size;unfold Numbers.m;omega
  have r : ∃ t : k, t ≠ 0 ∧ t ≠ 1 := ⟨ζ.val,ζ.ne_zero,fun q ↦ h.ne_one l (Units.ext q)⟩
  have c : 1<Fintype.card ι := by rw [D.dim e];have := D.n_pos;omega
  have o : Odd (Fintype.card ι) := by rw [D.dim e];exact D.rank_odd
  exact special_inside (saturation_odd (powered e h hk p) p.irreducible r c o)
    (fun a ha ↦ p.special a ha)

end BUFM.Dwork.Pencils.Dyad
end
#print axioms BUFM.Dwork.Pencils.Dyad.classification
#check BUFM.Dwork.Pencils.Dyad.classification

end


-- DyadBridge
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
open Matrix Module
open SingleBlock

/-- Only the actual Dwork spectra enter this statement. -/
def Direct : Prop :=
  ∀ (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [CharP k 2],
    ∀ (D : Numbers) (e : ι ≃ Index D.r) (ζ : kˣ),
      IsPrimitiveRoot ζ D.m → Nat.card k=2^(2*D.d) → D.classification e ζ

theorem direct : Direct.{u} := fun _ _ _ _ _ _ D e _ h hk ↦ classification D e h hk

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {p : ℕ}
  {Γ Z L : Type u} [Group Γ] [Group Z] [Field L] {a b : Γ} {D : Numbers}

theorem dyadic_kernel (T : Direct.{u}) [CharP k 2] (F : GeometricFibre D ι k a b)
    (hk : Nat.card k=2^(2*D.d)) (w : Γ →* Z) (hc : w a=w b)
    (hg : Subgroup.closure {a,b}=⊤) : w.ker.map F.r=special ι k := by
  rw [← F.full (T ι k D F.e F.z F.reduced hk)]
  apply le_antisymm
  · rw [← range_two (s:=F.r) hg]
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  apply (F.orders 2).generates (Nat.coprime_two_right.mpr D.odd)
  intro i
  refine ⟨_,loop_winding w hc i,?_⟩
  unfold Dwork.loop
  rw [MulAut.conj_apply,MulAut.conj_apply]
  simp only [map_mul,map_inv,map_pow]

theorem joint_kernel (T : Direct.{u}) [CharP k 2] [Fact p.Prime] [CharP L p]
    (F : GeometricFibre D ι k a b) (E : GeometricFibre D ι L a b)
    (hk : Nat.card k=2^(2*D.d)) (hL : Nat.card L=p) (hp : 2<p)
    (w : Γ →* Z) (hc : w a=w b) (hg : Subgroup.closure {a,b}=⊤) :
    w.ker.map (F.r.prod E.r)=(special ι k).prod (special ι L) := by
  have hmp : D.m.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h ↦ E.prime ((CharP.cast_eq_zero_iff L p D.m).mpr h))).symm
  have h₂p := Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp.ne')
  rw [pullback_image w hc hg (F.orders 2) (E.orders p) (Nat.coprime_two_right.mpr D.odd) hmp h₂p]
  rw [F.full (T ι k D F.e F.z F.reduced hk),E.full (D.odd_image E.e hp hL hmp prime_case)]

end BUFM.Dwork.Pencils.Dyad
end
#print axioms BUFM.Dwork.Pencils.Dyad.direct
#print axioms BUFM.Dwork.Pencils.Dyad.dyadic_kernel
#print axioms BUFM.Dwork.Pencils.Dyad.joint_kernel
#check @BUFM.Dwork.Pencils.Dyad.dyadic_kernel
#check @BUFM.Dwork.Pencils.Dyad.joint_kernel

end


-- DworkLaws
section



/-! Specialize the classification input precisely to the prescribed Dwork pairs. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u

def Required (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [CharP k 2] : Prop :=
  ∀ (D : Numbers) (e : ι ≃ Index D.r) (ζ : kˣ),
    IsPrimitiveRoot ζ D.m → Nat.card k=2^(2*D.d) → D.classification e ζ

structure Laws : Prop where
  dyadic (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2] :
    Required ι k
  prime (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [Finite k] (p : ℕ)
      [Fact p.Prime] [CharP k p] : PrimeKantor ι k p

theorem Direct.laws (d : Direct.{u}) : Laws.{u} :=
  ⟨fun ι k _ _ _ _ _ ↦ d ι k,fun _ _ _ _ _ _ _ _ _ ↦ prime_case⟩

theorem even_image {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ} [CharP k 2] (h : IsPrimitiveRoot ζ D.m)
    (hk : Nat.card k=2^(2*D.d)) (d : Required ι k) : D.classification e ζ :=
  d D e ζ h hk

#print axioms Direct.laws
#print axioms even_image
end BUFM.Dwork.Pencils.Dyad
end

end


-- CFBoundedPower
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

theorem blocks_fact (hp : 0<p) (n : ℕ) :
    p^n*n.factorial ∣ (p*n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (p*n).factorial ∣ (p*(n+1)-1).factorial :=
      Nat.factorial_dvd_factorial (by rw [Nat.mul_add,Nat.mul_one];omega)
    have he : (p*(n+1)-1+1).factorial = (p*(n+1)).factorial := by
      rw [Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos n))]
    rw [←he,Nat.factorial_succ (p*(n+1)-1),Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos n)),
      Nat.factorial_succ,pow_succ,show p^n*p*((n+1)*n.factorial) =
        p*(n+1)*(p^n*n.factorial) by ring]
    exact mul_dvd_mul_left _ (ih.trans h)

theorem gamma_power_bound (hp : 0<p) (B : Base k D) (q : W) (n : ℕ) :
    ∃ z∈ring p q B, ((k q)^p)^n / (n.factorial:E) = (p:E)^n*z := by
  obtain ⟨c,hc⟩ := blocks_fact hp n
  refine ⟨(c:E)*((k q)^(p*n)/((p*n).factorial:E)),
    mul_mem (natCast_mem _ _) (gamma _ B _ _),?_⟩
  have he : ((p*n).factorial:E) = (p:E)^n*n.factorial*c := by exact_mod_cast hc
  have hi : (n.factorial:E)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : ((p*n).factorial:E)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [←pow_mul]
  field_simp
  rw [he]
  ring

theorem gamma_add (a b : E) (n : ℕ) :
    (a+b)^n / (n.factorial:E) = ∑ i ∈ range (n+1),
      (a^i/(i.factorial:E)) * (b^(n-i)/((n-i).factorial:E)) := by
  rw [add_pow,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have he : (n.choose i:E) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have h₀ : (n.factorial:E)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₁ : (i.factorial:E)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : ((n-i).factorial:E)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  rw [←he]
  ring

#print axioms gamma_add
end BUFM.Periods.FilteredDescent
end

end


-- CFDecay
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

def Close (k : W →+* E) (A : Subring E) (p m : ℕ) (x : E) : Prop :=
  ∃ w : W, ∃ z ∈ A, (m.factorial:E)*x = k w + m.factorial*(p:E)^m*z

variable {A : Subring E}

theorem Close.add (hx : Close k A p m x) (hy : Close k A p m y) :
    Close k A p m (x+y) := by
  obtain ⟨a,b,hb,he⟩ := hx
  obtain ⟨c,d,hd,he'⟩ := hy
  exact ⟨a+c,b+d,add_mem hb hd,by rw [mul_add,he,he',map_add,mul_add]; ring⟩

theorem Close.mul (hk : ∀ a, k a∈A) (a : W) (hx : Close k A p m x) :
    Close k A p m (k a*x) := by
  obtain ⟨w,z,hz,he⟩ := hx
  exact ⟨a*w,k a*z,mul_mem (hk _) hz,by rw [mul_left_comm,he,map_mul];ring⟩

theorem Close.high {z : E} (hz : z∈A) : Close k A p m ((p:E)^m*z) :=
  ⟨0,z,hz,by rw [map_zero,zero_add,mul_assoc]⟩

theorem Close.sum {ι : Type*} (f : ι → E) (s : Finset ι)
    (h : ∀ i ∈ s, Close k A p m (f i)) : Close k A p m (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,zero_mem _,by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem gamma_close (B : Base k D) (q : W) (hp : 0<p) (m i : ℕ) :
    Close k (ring p q B) p m (((k q)^p)^i/(i.factorial:E)) := by
  rcases le_total m i with h|h
  · obtain ⟨z,hz,he⟩ := gamma_power_bound hp B q i
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
    rw [he,hn,pow_add,mul_assoc]
    exact Close.high (mul_mem (pow_mem (natCast_mem _ _) _) hz)
  obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial h
  refine ⟨(a:W)*(q^p)^i,0,zero_mem _,?_⟩
  have he : (m.factorial:E) = i.factorial*(a:E) := by exact_mod_cast ha
  have hi : (i.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [mul_zero,add_zero,map_mul,map_pow,map_pow,map_natCast,he]
  field_simp; ring

theorem frobenius_close [Fact p.Prime] (B : Base k D) (q : W) (s : ℤ_[p] →+* W)
    {b : W} (hb : ∃ a : W, b=q^p+p*a) (m n : ℕ) :
    Close k (ring p q B) p m ((k b)^n/(n.factorial:E)) := by
  obtain ⟨a,rfl⟩ := hb
  rw [map_add,map_pow,map_mul,map_natCast,gamma_add]
  apply Close.sum
  intro i _
  have hw : (p*k a)^(n-i) / ((n-i).factorial:E) ∈ k.range :=
    scaled_gamma (A:=k.range) (p:=p) ⟨k a,⟨a,rfl⟩,rfl⟩ (k.comp s) (fun u ↦ ⟨s u,rfl⟩) _
  obtain ⟨w,hw⟩ := hw
  rw [←hw,mul_comm]
  exact Close.mul (fun a ↦ coefficient _ B _ a) w (gamma_close B q (Fact.out : p.Prime).pos m i)

#print axioms frobenius_close
end BUFM.Periods.FilteredDescent
end

end


-- CFInvert
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

theorem localization_difference {A : Type u} [CommRing A] {B : Type v} [CommRing B]
    (F : A →+* A) (G : B →+* B) (j : A →+* B) (e : ∀ x, G (j x)=j (F x))
    (p : ℕ) (hp : IsUnit (p:B)) (t : B) (ht : IsUnit t) (he : G t=(p:B)*t)
    (h : ∀ x, ∃ (n : ℕ) (y : A), t^n*x=j y)
    (s : ∀ (n : ℕ) (x : A), ∃ (d : ℕ) (y : A), IsUnit (d:B) ∧
      F y - (p:A)^n*y=(d:A)*x) :
    ∀ x : B, ∃ y, G y-y=x := by
  intro x
  obtain ⟨n,a,ha⟩ := h x
  obtain ⟨d,y,hd,hy⟩ := s n a
  let u := (p:B)^n
  let c := t^n*d
  have hu : IsUnit u := hp.pow n
  have hc : IsUnit c := (ht.pow n).mul hd
  have h₀ := congrArg j hy
  rw [map_sub,map_mul,map_pow,map_natCast,map_mul,map_natCast,←e,←ha,
    ←mul_assoc,mul_comm (d:B)] at h₀
  have h₁ : G c = u*c := by rw [show c=t^n*d from rfl,map_mul,map_pow,map_natCast,he,mul_pow,mul_assoc]
  let z := (hc.unit⁻¹).val*(u*j y)
  have hz : c*z = u*j y := by
    unfold z;rw [←mul_assoc,show c*(hc.unit⁻¹).val=1 from Units.mul_inv hc.unit,one_mul]
  have hh := congrArg G hz
  rw [map_mul,h₁,map_mul G u,show G u=u by unfold u;rw [map_pow,map_natCast],mul_assoc] at hh
  exact ⟨z,hc.mul_right_inj.mp (by rw [mul_sub,hu.mul_right_inj.mp hh,hz];exact h₀)⟩

#print axioms localization_difference
end BUFM.Periods.FilteredDescent
end

end


-- PointSecant
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial Plane Filter Topology
variable {k F A : Type u} [Field k] [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    [CommRing A] [Algebra k A] {f : k[X][X]}

theorem horizontal {P : Type v} [TopologicalSpace P] (s : k →+* F)
    (p : k[X][X]) {x t y : P → F} (hx : Continuous x)
    (ht : Continuous t) (hy : Continuous y) :
    ∃ a : P → F, Continuous a ∧ ∀ z,
      atPt s (x z) (y z) p - atPt s (t z) (y z) p = (x z-t z) * a z := by
  induction p using Polynomial.induction_on with
  | C r =>
    obtain ⟨a,ca,h⟩ := Newton.secant r (s:=fun _ ↦ s) (fun _ ↦ continuous_const) hx ht
    refine ⟨a,ca,fun z ↦ ?_⟩
    simpa only [atPt,eval₂_C,coe_eval₂RingHom] using (h z).1
  | add p q hp hq =>
    obtain ⟨a,ca,ha⟩ := hp
    obtain ⟨b,cb,hb⟩ := hq
    refine ⟨fun z ↦ a z+b z,ca.add cb,fun z ↦ ?_⟩
    rw [mul_add,← ha,← hb]
    simp only [atPt,eval₂_add]
    ring
  | monomial n c h =>
    obtain ⟨a,ca,ha⟩ := h
    refine ⟨fun z ↦ a z*y z,ca.mul hy,fun z ↦ ?_⟩
    rw [← mul_assoc,← ha,pow_succ,← mul_assoc]
    simp only [atPt,eval₂_mul_X,sub_mul]

theorem both_secants (s : k →+* F) (p : k[X][X]) :
    ∃ a b : (F × F) × F × F → F, Continuous a ∧ Continuous b ∧
      (∀ x y t u, atPt s x y p - atPt s t u p =
        (x-t)*a ((x,y),(t,u)) + (y-u)*b ((x,y),(t,u))) ∧
      (∀ x y, b ((x,y),(x,y)) = atPt s x y p.derivative) := by
  let P := (F × F) × F × F
  let x : P → F := fun z ↦ z.1.1
  let t : P → F := fun z ↦ z.2.1
  let y : P → F := fun z ↦ z.1.2
  let u : P → F := fun z ↦ z.2.2
  have hx : Continuous x := continuous_fst.fst
  have ht : Continuous t := continuous_snd.fst
  have hy : Continuous y := continuous_fst.snd
  have hu : Continuous u := continuous_snd.snd
  have e (r : k[X]) : Continuous fun z ↦ eval₂RingHom s (x z) r :=
    Newton.eval_cont r (s:=fun _ ↦ s) (fun _ ↦ continuous_const) hx
  obtain ⟨b,cb,hb⟩ := Newton.secant p (s:=fun z ↦ eval₂RingHom s (x z)) e hy hu
  obtain ⟨a,ca,ha⟩ := horizontal s p hx ht hu
  refine ⟨a,b,ca,cb,?_,fun r v ↦ (hb ((r,v),(r,v))).2 rfl⟩
  intro r v l w
  have h₁ : atPt s r w p - atPt s l w p = (r-l)*a ((r,v),(l,w)) := ha ((r,v),(l,w))
  have h₂ : atPt s r v p - atPt s r w p = (v-w)*b ((r,v),(l,w)) := (hb ((r,v),(l,w))).1
  rw [← h₁,← h₂]
  ring

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointSmooth
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial Plane Filter Topology
variable {k F A : Type u} [Field k] [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    [CommRing A] [Algebra k A] {f : k[X][X]}

/-- A continuous secant near the diagonal, with the difference identity throughout S. -/
def Divided (S : Set F) (v : F → F) : Prop :=
  (∀ x ∈ S, ContinuousAt v x) ∧ ∃ a : F × F → F,
    (∀ x ∈ S, ContinuousAt a (x,x)) ∧
    (∀ x ∈ S, ∀ y ∈ S, v x - v y = (x-y) * a (x,y))

namespace Divided
variable {S : Set F} {v w : F → F}

theorem restrict {U : Set F} (hv : Divided S v) (h : U ⊆ S) : Divided U v := by
  obtain ⟨c,a,d,e⟩ := hv
  exact ⟨fun x hx ↦ c x (h hx),a,fun x hx ↦ d x (h hx),
    fun x hx y hy ↦ e x (h hx) y (h hy)⟩

theorem congr (hv : Divided S v) (hs : IsOpen S) (h : ∀ x ∈ S, w x = v x) :
    Divided S w := by
  obtain ⟨c,a,d,e⟩ := hv
  refine ⟨?_,a,d,fun x hx y hy ↦ by rw [h x hx,h y hy,e x hx y hy]⟩
  intro x hx
  exact (c x hx).congr ((hs.eventually_mem hx).mono fun y hy ↦ (h y hy).symm)

theorem add (hv : Divided S v) (hw : Divided S w) : Divided S (fun x ↦ v x + w x) := by
  obtain ⟨c,a,d,e⟩ := hv
  obtain ⟨c',b,d',e'⟩ := hw
  refine ⟨fun x hx ↦ (c x hx).add (c' x hx),fun p ↦ a p+b p,
    fun x hx ↦ (d x hx).add (d' x hx),fun x hx y hy ↦ ?_⟩
  rw [mul_add,← e _ hx _ hy,← e' _ hx _ hy]
  ring

theorem smul (hv : Divided S v) (r : F) : Divided S (fun x ↦ r * v x) := by
  obtain ⟨c,a,d,e⟩ := hv
  refine ⟨fun x hx ↦ continuousAt_const.mul (c x hx),fun p ↦ r*a p,
    fun x hx ↦ continuousAt_const.mul (d x hx),fun x hx y hy ↦ ?_⟩
  rw [← mul_sub,e _ hx _ hy,mul_left_comm]

theorem div (hv : Divided S v) (hw : Divided S w) (hn : ∀ x ∈ S, w x ≠ 0) :
    Divided S (fun x ↦ v x/w x) := by
  obtain ⟨c,a,d,e⟩ := hv
  obtain ⟨c',b,d',e'⟩ := hw
  refine ⟨fun x hx ↦ (c x hx).div (c' x hx) (hn x hx),
    fun p ↦ (a p*w p.2 - b p*v p.2) / (w p.1*w p.2),?_,?_⟩
  · intro x hx
    have cv : ContinuousAt (fun p : F × F ↦ v p.2) (x,x) :=
      (c x hx).comp continuousAt_snd
    have cw : ContinuousAt (fun p : F × F ↦ w p.2) (x,x) :=
      (c' x hx).comp continuousAt_snd
    have cw' : ContinuousAt (fun p : F × F ↦ w p.1) (x,x) :=
      (c' x hx).comp continuousAt_fst
    exact (((d x hx).mul cw).sub ((d' x hx).mul cv)).div (cw'.mul cw)
      (mul_ne_zero (hn x hx) (hn x hx))
  · intro x hx y hy
    rw [div_sub_div _ _ (hn _ hx) (hn _ hy),← mul_div_assoc,mul_sub,
      ← mul_assoc,← mul_assoc,← e _ hx _ hy,← e' _ hx _ hy]
    ring

theorem polynomial (p : k[X]) : Divided S (fun x ↦ aeval x p) := by
  obtain ⟨a,ca,ha⟩ := Newton.secant p (s:=fun _ ↦ algebraMap k F)
    (fun _ ↦ continuous_const) (continuous_fst (Y:=F)) continuous_snd
  have c : Continuous (fun x : F ↦ aeval x p) :=
    Newton.eval_cont p (s:=fun _ ↦ algebraMap k F) (fun _ ↦ continuous_const) continuous_id
  exact ⟨fun _ _ ↦ c.continuousAt, a,fun _ _ ↦ ca.continuousAt,
    fun x _ y _ ↦ (ha (x,y)).1⟩

theorem plane (hv : Divided S v) (p : k[X][X]) :
    Divided S (fun x ↦ atPt (algebraMap k F) x (v x) p) := by
  obtain ⟨c,a,d,e⟩ := hv
  obtain ⟨g,h,cg,ch,l,_⟩ := both_secants (algebraMap k F) p
  let m : F → F × F := fun x ↦ (x,v x)
  let w : F × F → (F × F) × F × F := fun z ↦ (m z.1,m z.2)
  have cm (x) (hx : x ∈ S) : ContinuousAt m x := continuousAt_id.prodMk (c x hx)
  have cw (x) (hx : x ∈ S) : ContinuousAt w (x,x) :=
    (show ContinuousAt (m ∘ Prod.fst) (x,x) from (cm x hx).comp continuousAt_fst).prodMk
      (show ContinuousAt (m ∘ Prod.snd) (x,x) from (cm x hx).comp continuousAt_snd)
  refine ⟨?_,fun z ↦ g (w z) + a z*h (w z),
    fun x hx ↦ (cg.continuousAt.comp (cw x hx)).add
      ((d x hx).mul (ch.continuousAt.comp (cw x hx))),?_⟩
  · intro x hx
    have ce (r : k[X]) : Continuous fun z : F × F ↦ eval₂RingHom (algebraMap k F) z.1 r :=
      Newton.eval_cont r (s:=fun _ ↦ algebraMap k F) (fun _ ↦ continuous_const) continuous_fst
    exact (Newton.eval_cont p (s:=fun z : F × F ↦ eval₂RingHom (algebraMap k F) z.1)
      ce continuous_snd).continuousAt.comp (cm x hx)
  · intro x hx y hy
    rw [l,e _ hx _ hy,mul_add,mul_assoc]

end Divided

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointImplicit
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial Plane Filter Topology
variable {k F A : Type u} [Field k] [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    [CommRing A] [Algebra k A] {f : k[X][X]}

theorem implicit_root (V : Arc f (algebraMap k F)) :
    ∃ (U : Set F) (v : F → F), IsOpen U ∧ (0:F) ∈ U ∧ Divided U v ∧
      ∀ x ∈ U, atPt (algebraMap k F) x (v x) f = 0 ∧ (x,v x) ∈ V.W := by
  let s := algebraMap k F
  obtain ⟨a,b,ca,cb,eq,d⟩ := both_secants s f
  have e : b ((0,V.b),(0,V.b)) ≠ 0 := by rw [d]; exact V.simple
  have eb : {z | b z ≠ 0} ∈ 𝓝 ((0,V.b),(0,V.b)) :=
    cb.continuousAt.eventually_ne e
  obtain ⟨P,Q,op,hp,oq,hq,h⟩ := mem_nhds_prod_iff'.mp eb
  let S := P ∩ Q ∩ interior V.W
  have os : IsOpen S := (op.inter oq).inter isOpen_interior
  have hs : ((0:F),V.b) ∈ S := ⟨⟨hp,hq⟩,mem_interior_iff_mem_nhds.mpr V.near⟩
  have ok (x y : F × F) (hx : x ∈ S) (hy : y ∈ S) : b (x,y) ≠ 0 :=
    h (show (x,y) ∈ P ×ˢ Q from ⟨hx.1.1,hy.1.2⟩)
  have unique {x t u : F} (ht : (x,t) ∈ S) (hu : (x,u) ∈ S)
      (rt : atPt s x t f = 0) (ru : atPt s x u f = 0) : t = u := by
    have l := eq x t x u
    rw [rt,ru,sub_self,sub_self,zero_mul,zero_add] at l
    exact sub_eq_zero.mp ((mul_eq_zero.mp l.symm).resolve_right (ok _ _ ht hu))
  have c (r : k[X]) : Continuous (fun z ↦ eval₂RingHom s z r) :=
    Newton.eval_cont r (s:=fun _ ↦ s) (fun _ ↦ continuous_const) continuous_id
  have root : {x | ∃ t, atPt s x t f = 0 ∧ (x,t) ∈ S} ∈ 𝓝 (0:F) :=
    Newton.simple f (s:=fun x ↦ eval₂RingHom s x) c V.root V.simple (U:=fun z ↦ z ∈ S)
      (os.eventually_mem hs)
  obtain ⟨U,sub,ou,hu⟩ := mem_nhds_iff.mp root
  choose! v hv using fun x (hx : x ∈ U) ↦ sub hx
  have cv (x : F) (hx : x ∈ U) : ContinuousAt v x := by
    obtain ⟨rx,sx⟩ := hv x hx
    have ne : atPt s x (v x) f.derivative ≠ 0 := by rw [← d]; exact ok _ _ sx sx
    apply tendsto_nhds.mpr
    intro T ot ht
    have near : ∀ᶠ z in 𝓝 (x,v x), z ∈ S ∧ z.2 ∈ T :=
      (os.eventually_mem sx).and (continuous_snd.continuousAt.eventually (ot.eventually_mem ht))
    have m := Newton.simple f (s:=fun x ↦ eval₂RingHom s x) c rx ne
      (U:=fun z ↦ z ∈ S ∧ z.2 ∈ T) near
    filter_upwards [m,ou.eventually_mem hx] with y hy hy'
    obtain ⟨r,hr,sr,tr⟩ := hy
    exact show v y ∈ T from unique sr (hv y hy').2 hr (hv y hy').1 ▸ tr
  let m : F → F × F := fun x ↦ (x,v x)
  let w : F × F → (F × F) × F × F := fun z ↦ (m z.1,m z.2)
  have cm (x) (hx : x ∈ U) : ContinuousAt m x := continuousAt_id.prodMk (cv x hx)
  have cw (x) (hx : x ∈ U) : ContinuousAt w (x,x) :=
    (show ContinuousAt (m ∘ Prod.fst) (x,x) from (cm x hx).comp continuousAt_fst).prodMk
      (show ContinuousAt (m ∘ Prod.snd) (x,x) from (cm x hx).comp continuousAt_snd)
  have bn (x y) (hx : x ∈ U) (hy : y ∈ U) : b (w (x,y)) ≠ 0 :=
    ok _ _ (hv x hx).2 (hv y hy).2
  refine ⟨U,v,ou,hu,⟨cv,fun z ↦ -a (w z) / b (w z),?_,?_⟩,
    fun x hx ↦ ⟨(hv x hx).1,interior_subset (hv x hx).2.2⟩⟩
  · intro x hx
    exact (ca.continuousAt.comp (cw x hx)).neg.div (cb.continuousAt.comp (cw x hx))
      (bn x x hx hx)
  · intro x hx y hy
    have l := eq x (v x) y (v y)
    rw [(hv x hx).1,(hv y hy).1,sub_self] at l
    rw [← mul_div_assoc,eq_div_iff (bn _ _ hx hy),mul_neg]
    exact eq_neg_of_add_eq_zero_right l.symm

theorem regular_interval (V : Arc f (algebraMap k F)) {δ : k[X]} (ne : δ ≠ 0) :
    ∃ (U : Set F) (v : F → F), IsOpen U ∧ U.Nonempty ∧ Divided U v ∧
      ∀ x ∈ U, atPt (algebraMap k F) x (v x) f = 0 ∧ (x,v x) ∈ V.W ∧
        aeval x δ ≠ 0 := by
  obtain ⟨S,v,os,hs,d,h⟩ := implicit_root V
  have c : Continuous fun x : F ↦ aeval x δ :=
    Newton.eval_cont δ (s:=fun _ ↦ algebraMap k F) (fun _ ↦ continuous_const) continuous_id
  let U := S ∩ {x : F | aeval x δ ≠ 0}
  have ou : IsOpen U := os.inter (isOpen_ne_fun c continuous_const)
  have sub : U ⊆ S := Set.inter_subset_left
  refine ⟨U,v,ou,?_,d.restrict sub,fun x hx ↦ ⟨(h x hx.1).1,(h x hx.1).2,hx.2⟩⟩
  have nz : δ.map (algebraMap k F) ≠ 0 := (Polynomial.map_ne_zero ne)
  by_contra hU
  apply infinite_of_mem_nhds (0:F) (os.mem_nhds hs)
  apply (Polynomial.finite_setOf_isRoot nz).subset
  intro x hx
  change (δ.map (algebraMap k F)).eval x = 0
  rw [eval_map]
  exact by_contra fun h' ↦ hU ⟨x,hx,h'⟩

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- CFRepeat
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical

universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.SeriesRing
variable {A W : Type u} [CommRing A] [CommRing W] {p : ℕ}

theorem correct_lift (ht : Tails p A) (hs : Separated p A) (F : A →+* A) (r d : A)
    (h : ∀ x, ∃ y z, F y - r*y = d*(x-p*z)) : ∀ x, ∃ y, F y - r*y = d*x := by
  choose y z hz using h
  intro x
  let a (i : ℕ) := z^[i] x
  have ha (i : ℕ) : a (i+1) = z (a i) := Function.iterate_succ_apply' z i x
  obtain ⟨b,hb⟩ := ht (fun i ↦ y (a i))
  let e (i : ℕ) := F (b i) - r*b i - d*a i
  have he (i : ℕ) : e i = p*e (i+1) := by
    unfold e
    rw [hb i,map_add,map_mul,map_natCast,ha,sub_eq_iff_eq_add.mp (hz (a i))]
    ring
  refine ⟨b 0,sub_eq_zero.mp (hs (e 0) ?_)⟩
  intro n
  refine ⟨e n,?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [ih,he n,pow_succ,mul_assoc]

theorem lift_witt (ht : Tails p A) (hs : Separated p A) (F : A →+* A) (r : A)
    (h : ∀ x, ∃ y, (p:A) ∣ F y - r*y - x) :
    ∀ x, ∃ y, F y - r*y = x := by
  have he : ∀ x, ∃ y z, F y - r*y = 1*(x-p*z) := by
    intro x
    obtain ⟨y,z,hz⟩ := h x
    exact ⟨y,-z,by rw [one_mul,mul_neg,sub_neg_eq_add,←hz,add_sub_cancel]⟩
  simpa only [one_mul] using correct_lift ht hs F r 1 he

theorem clear_frobenius (ht : Tails p A) (hs : Separated p A) (F : A →+* A)
    (u : W →+* A) (φ : W →+* W) (d : A) (hd : F d=d) (n : ℕ) (he : ∀ w, F (u w)=u (φ w))
    (hw : ∀ x, ∃ y, φ y - (p:W)^n*y=x)
    (h : ∀ x, ∃ w z, d * F x = u w + d*(p:A)^(n+1)*z) :
    ∀ x, ∃ y, F y - (p:A)^n*y = (d*(p:A)^n)*x := by
  apply correct_lift ht hs
  intro x
  obtain ⟨w,z,hz⟩ := h x
  obtain ⟨a,ha⟩ := hw w
  have ha' := congrArg u ha
  rw [map_sub,map_mul,map_pow,map_natCast,←he] at ha'
  refine ⟨u a - d*x,z,?_⟩
  rw [map_sub,map_mul,hd,hz,sub_eq_iff_eq_add.mp ha',pow_succ]
  ring

#print axioms clear_frobenius
end BUFM.Periods.FilteredDescent
end

end


-- IRegularize
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {I : Type v} [Fintype I]

variable {F : ℤ → Submodule L V}
def excess (U : Submodule L V) (F : ℤ → Submodule L V) (n : ℤ) : ℚ :=
  (finrank L (U ⊓ F n : Submodule L V):ℚ) - if n ≤ 0 then (finrank L U:ℚ) else 0

theorem excess_finite (U : Submodule L V) (hf : Good F) :
    (Function.support (excess U F)).Finite := by
  obtain ⟨a,ha⟩ := hf.first
  obtain ⟨b,hb⟩ := hf.last
  apply (Set.finite_Icc (min a 0) (max b 0)).subset
  intro n hn
  refine ⟨le_of_not_gt ?_,le_of_not_gt ?_⟩
  · intro h
    have he : F n = ⊤ := eq_top_iff.mpr (ha.ge.trans (hf.decreasing (by omega)))
    exact hn (by unfold excess;rw [he,inf_top_eq,if_pos (show n ≤ 0 by omega),sub_self])
  intro h
  have he : F n = ⊥ := eq_bot_iff.mpr ((hf.decreasing (show b ≤ n by omega)).trans hb.le)
  exact hn (by simp [excess,he,show ¬n ≤ 0 by omega])

theorem excess_sum (U : Submodule L V) (hf : Good F) :
    degree U F = ∑ᶠ n : ℤ, excess U F n := by
  let a := excess U F
  let b := fun n : ℤ ↦ (n:ℚ)*a n
  let c := fun n : ℤ ↦ ((n:ℚ)-1)*a n
  have he (n : ℤ) : (n:ℚ)*(count U F n:ℚ) = b n - c (n+1) := by
    unfold b c a excess count
    rw [Nat.cast_sub (Submodule.finrank_mono (inf_le_inf_left U
      (hf.decreasing (show n ≤ n+1 by omega)))),Int.cast_add,Int.cast_one]
    by_cases hn : n=0
    · subst n; norm_num
    split_ifs <;> first | omega | ring
  have ha := excess_finite U hf
  have hb : (Function.support b).Finite :=
    ha.subset (fun n hn ↦ fun h ↦ hn (by unfold b a;rw [h,mul_zero]))
  have hc : (Function.support c).Finite :=
    ha.subset (fun n hn ↦ fun h ↦ hn (by unfold c a;rw [h,mul_zero]))
  have hd : (Function.support (fun n ↦ c (n+1))).Finite :=
    hc.preimage (fun _ _ _ _ e ↦ add_right_cancel e)
  have hh : (∑ᶠ n : ℤ, c (n+1)) = ∑ᶠ n : ℤ, c n :=
    finsum_comp_equiv (Equiv.addRight (1:ℤ)) (f:=c)
  rw [degree,finsum_congr he,finsum_sub_distrib hb hd,hh,←finsum_sub_distrib hb hc]
  apply finsum_congr
  intro n
  unfold b c a
  ring

#print axioms excess_sum
end BUFM.Periods.FilteredDescent
end

end


-- ISuper
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {I : Type v} [Fintype I]

variable {F : ℤ → Submodule L V}

theorem excess_sup (U W : Submodule L V) (F : ℤ → Submodule L V) (n : ℤ) :
    excess U F n + excess W F n ≤ excess (U ⊔ W) F n + excess (U ⊓ W) F n := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hi := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ F n) (W ⊓ F n)
  rw [show ((U ⊓ F n) ⊓ (W ⊓ F n) : Submodule L V) = U ⊓ W ⊓ F n by
    rw [inf_inf_inf_comm,inf_idem]] at hi
  have h : ((U ⊓ F n) ⊔ (W ⊓ F n) : Submodule L V) ≤ (U ⊔ W) ⊓ F n :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have hr := Submodule.finrank_mono h
  have he' := congrArg (fun x : ℕ ↦ (x:ℚ)) he
  have hi' := congrArg (fun x : ℕ ↦ (x:ℚ)) hi
  have hr' := (Nat.cast_le (α:=ℚ)).mpr hr
  simp only [Nat.cast_add] at he' hi'
  unfold excess
  split_ifs <;> linarith

theorem degree_sup (U W : Submodule L V) (hf : Good F) :
    degree U F + degree W F ≤ degree (U ⊔ W) F + degree (U ⊓ W) F := by
  simp only [excess_sum _ hf]
  rw [←finsum_add_distrib (excess_finite _ hf) (excess_finite _ hf),
    ←finsum_add_distrib (excess_finite _ hf) (excess_finite _ hf)]
  have hs (A B : Submodule L V) :
      (Function.support (fun n ↦ excess A F n + excess B F n)).Finite := by
    apply ((excess_finite A hf).union (excess_finite B hf)).subset
    intro n hn
    by_contra h
    have h₀ : excess A F n = 0 := by by_contra e; exact h (Or.inl e)
    have h₁ : excess B F n = 0 := by by_contra e; exact h (Or.inr e)
    exact hn (by dsimp only;rw [h₀,h₁,zero_add])
  rw [←sub_nonneg,←finsum_sub_distrib (hs _ _) (hs _ _)]
  exact finsum_nonneg (fun n ↦ sub_nonneg.mpr (excess_sup U W F n))

#print axioms degree_sup
end BUFM.Periods.FilteredDescent
end

end
