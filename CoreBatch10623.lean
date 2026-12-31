import CoreBatch10554
import CoreBatch10607
import CoreBatch10564
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import CoreBatch00566
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Finite.Basic
import CoreBatch00200


-- PointPerturb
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
open Filter Topology
variable {k A B : Type u} [NontriviallyNormedField k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {ι : Type v} {l : Filter ι} {x y : ι → A} {a b : A}
    {V W : Submodule k A}

theorem Arrives.avoid (h : Arrives k l x a) (ha : a ∉ V) :
    ∀ᶠ i in l, x i ∉ V := by
  have ne : V.mkQ a ≠ 0 := mt (Submodule.Quotient.mk_eq_zero V).mp ha
  obtain ⟨f,hf⟩ := separating k ne
  filter_upwards [(h (f.comp V.mkQ)).eventually_ne hf] with i hi h'
  exact hi (by simp [(Submodule.Quotient.mk_eq_zero V).mpr h'])

theorem avoid_near {β : Type w} (s : Finset β) (U : β → Submodule k A)
    (h : ∀ i ∈ s, ¬V ≤ U i) (ha : a ∈ V) {δ : Type z} [Finite δ] (g : δ → A →ₗ[k] k)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ y ∈ V, (∀ i ∈ s, y ∉ U i) ∧ ∀ j, ‖g j (y - a)‖ < ε := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,ha,by simp, by simpa using fun (_ : δ) ↦ ep⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,good,he⟩ := ih fun b hb ↦ h b (mem_insert_of_mem hb)
    by_cases m : y ∈ U i
    · obtain ⟨z,hz,n⟩ := SetLike.not_le_iff_exists.mp (h i (mem_insert_self _ _))
      have t : Arrives k (𝓝[≠] (0:k)) (fun u ↦ y + u • z) y := by
        simpa using (arrives_const (k:=k) (l:=𝓝[≠] (0:k)) y).add
          ((arrives_const z).scale (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      have b : ∀ᶠ u in 𝓝[≠] (0:k), ∀ i ∈ s, y + u • z ∉ U i :=
        (s.eventually_all).mpr fun j hj ↦ t.avoid (good j hj)
      have d : ∀ᶠ u in 𝓝[≠] (0:k), ∀ j, ‖g j (y + u • z - a)‖ < ε :=
        eventually_all.mpr fun j ↦ (((t.sub (arrives_const a)) (g j)).norm).eventually
          (gt_mem_nhds (he j))
      obtain ⟨u,⟨hu,tu⟩,nu⟩ := ((b.and d).and eventually_mem_nhdsWithin).exists
      refine ⟨y + u • z,add_mem hy (V.smul_mem _ hz),?_,tu⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · intro he'
        apply n
        have un : u ≠ 0 := nu
        simpa [un] using (U j).smul_mem u⁻¹ (sub_mem he' m)
      · exact hu j hj
    · exact ⟨y,hy,by simpa using And.intro m good,he⟩

theorem perturb [FiniteDimensional k V] {β : Type w} {s : ι → Finset β}
    {Z : ι → Submodule k A} {U : ι → β → Submodule k A}
    (h : ∀ᶠ i in l, ∀ j ∈ s i, ¬Z i ≤ U i j)
    (hv : ∀ᶠ i in l, Z i ≤ V) (ha : a ∈ limits l Z) {r : ι → ℝ}
    (pos : ∀ i, 0 < r i) (t : Tendsto r l (𝓝 0)) :
    ∃ y : ι → A, Arrives k l y a ∧
      ∀ᶠ i in l, y i ∈ Z i ∧ ∀ j ∈ s i, y i ∉ U i j := by
  obtain ⟨b,g,_,hb⟩ := coordinates V
  obtain ⟨x,hx,e⟩ := ha
  have t' (i) : ∃ y ∈ Z i, (x i ∈ Z i → (∀ j ∈ s i, ¬Z i ≤ U i j) →
      (∀ j ∈ s i, y ∉ U i j) ∧ ∀ j, ‖g j (y - x i)‖ < r i) ∧
      (x i ∉ Z i ∨ ¬(∀ j ∈ s i, ¬Z i ≤ U i j) → y = 0) := by
    by_cases z : x i ∈ Z i ∧ ∀ j ∈ s i, ¬Z i ≤ U i j
    · obtain ⟨y,hy,hy₁,hy₂⟩ := avoid_near _ _ z.2 z.1 g (pos i)
      exact ⟨y,hy,fun _ _ ↦ ⟨hy₁,hy₂⟩,fun c ↦ False.elim
        (c.elim (fun q ↦ q z.1) (fun q ↦ q z.2))⟩
    · exact ⟨0,zero_mem _,fun q u ↦ False.elim (z ⟨q,u⟩),fun _ ↦ rfl⟩
  choose y hy H using t'
  have d (j) : Tendsto (fun i ↦ g j (y i - x i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε ep ↦ ?_
    filter_upwards [hx,h,t.eventually (gt_mem_nhds ep)] with i hi he hr
    rw [dist_zero_right]
    exact ((H i |>.1 hi he).2 j).trans hr
  have a' : Arrives k l (fun i ↦ y i - x i) 0 := by
    have v := Arrives.sum (k:=k) (v:=fun j i ↦ g j (y i - x i) • b j)
      (p:=fun j ↦ (0:k) • b j) univ (fun j _ ↦ (arrives_const _).scale (d j))
    simp only [zero_smul,sum_const_zero] at v
    exact v.congr ((hx.and hv).mono fun i h' ↦ hb _ (h'.2 (sub_mem (hy i) h'.1)))
  exact ⟨y, by simpa using a'.add e,
    (hx.and h).mono fun i hi ↦ ⟨hy i,((H i).1 hi.1 hi.2).1⟩⟩

end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointSelect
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
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Mark
variable {C N : ι → D.Mark q} {B : ι → D.Mark b} {B₀ : D.Mark b} {a g : A}

/-- The uniform Riemann–Roch bound leaves no base point after removing fixed factors. -/
theorem proper (reg : D.Regular s) (h : 2*s*D.d < b)
    (C N : D.Mark q) (B : D.Mark b) (P : A →ₐ[k] k) :
    ¬C.space N B ≤ ((C.relation N B * functional P).restrictScalars k) := by
  intro sub
  let I := C.relation N B
  have ne : I ≠ ⊥ := C.ne_relation N B
  have nz := D.functional_ne P
  have e : RR.degree k I + b = (q+b)*D.d := C.degree_relation N B
  have f : RR.degree k (I * functional P) = RR.degree k I + 1 := by
    rw [D.degree_mul ne nz,functional_deg]
  have l : D.cut I (q+b) ≤ D.cut (I * functional P) (q+b) := le_inf inf_le_left sub
  have r := D.rank_exact (reg.large ne (n:=q+b) (by omega))
  have t := D.rank_exact (reg.large (pair_ne ne nz) (n:=q+b) (by omega))
  have u : D.dim I (q+b) ≤ D.dim (I * functional P) (q+b) := Submodule.finrank_mono l
  omega

theorem select (pole : D.PoleSaturated) (reg : D.Regular s) (h : 2*s*D.d < b)
    (hc : Arrives k p (fun i ↦ (C i).elem) a)
    (hn : Arrives k p (fun i ↦ (N i).elem) a) (ne : a ≠ 0)
    (eq : pool C p (q+s) = pool N p (q+s))
    (hb : Arrives k p (fun i ↦ (B i).elem) B₀.elem)
    (approx : ∀ u ∈ B₀.I, ∃ m, u ∈ pool B p m)
    (S : ι → Finset (A →ₐ[k] k)) {ε : ι → ℝ} (pos : ∀ i, 0 < ε i)
    (t : Tendsto ε p (𝓝 0)) :
    ∃ v : ι → A, Arrives k p v (a*B₀.elem) ∧
      ∀ᶠ i in p, v i ≠ 0 ∧ v i ∈ (C i).space (N i) (B i) ∧
        ∀ P ∈ S i, v i ∉ (C i).relation (N i) (B i) * functional P := by
  have e := transport pole reg h.le hc hn ne eq hb approx
  obtain ⟨v,hv,tv⟩ := perturb (s:=S) (V:=D.V (q+b))
    (U:=fun i P ↦ (((C i).relation (N i) (B i) * functional P).restrictScalars k))
    (Eventually.of_forall fun i P _ ↦ proper reg h (C i) (N i) (B i) P)
    (Eventually.of_forall fun _ ↦ inf_le_left) e pos t
  exact ⟨v,hv,(hv.ev_ne (mul_ne_zero ne B₀.exact_elem.ne)).and tv⟩

theorem clear_relation (R : D.Path) (C N : D.Mark q)
    (S : Finset (A →ₐ[k] k)) (c : S.card = b)
    (hs : ∀ P ∈ S, P ∈ R.image)
    {P : A →ₐ[k] k} (hp : P ∈ R.image) (n : P (C.elem*N.elem) ≠ 0) :
    ¬C.relation N (D.block S c) ≤ functional P := by
  intro he
  have hx : ¬(D.block S c).dual ≤ functional P := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact block_clear c (R.simple hx) (fun Q hQ ↦ R.separates ⟨_,hx,rfl⟩ (hs Q hQ))
  have h := RingHom.ker_isPrime P
  rw [relation,h.mul_le,h.mul_le] at he
  apply n
  rw [map_mul]
  rcases he with (he|he)|he
  · exact mul_eq_zero.mpr (Or.inl (RingHom.mem_ker.mp (he C.dual_elem)))
  · exact (hx he).elim
  · exact mul_eq_zero.mpr (Or.inr (RingHom.mem_ker.mp (he N.inside)))
end Mark

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointNearby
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
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Path
variable (R : D.Path) {B : ι → Finset (A →ₐ[k] k)}
    {B₀ : Finset (A →ₐ[k] k)} {a : A}
    {C N : ι → D.Mark q}

theorem nonvanish_near (P : A →ₐ[k] k) (hp : P ∈ R.image)
    (ha : P a ≠ 0) {v : ι → A} (t : Arrives k p v a) (e : ∀ᶠ i in p, v i ∈ D.V s) :
    ∀ᶠ z in p.toFilter ×ˢ 𝓝 (P D.t), R.P z.2 (v z.1) ≠ 0 := by
  have u := R.eval_on (v:=fun i : ι × k ↦ v i.1) (s:=s) (R.pair hp).1 (e.prod_inl (𝓝 (P D.t)))
    (t.comp tendsto_fst) (tendsto_snd (f:=p.toFilter))
  rw [(R.pair hp).2] at u
  exact u.eventually_ne ha

theorem nearby (pole : D.PoleSaturated) (reg : D.Regular s) (h : 2*s*D.d < b)
    (hc : Arrives k p (fun i ↦ (C i).elem) a)
    (hn : Arrives k p (fun i ↦ (N i).elem) a) (ne : a ≠ 0)
    (eq : Mark.pool C p (q+s) = Mark.pool N p (q+s))
    (c : ∀ i, (B i).card = b) (c₀ : B₀.card = b)
    (hb : Arrives k p (fun i ↦ (D.block (B i) (c i)).elem) (D.block B₀ c₀).elem)
    (approx : ∀ u ∈ points B₀, ∃ m, u ∈ limits p (fun i ↦ D.cut (points (B i)) m))
    (im : ∀ i, ∀ P ∈ B i, P ∈ R.image)
    (im₀ : ∀ P ∈ B₀, P ∈ R.image)
    (clear : ∀ P ∈ B₀, P a ≠ 0)
    (S : ι → Finset (A →ₐ[k] k)) {ε : ι → ℝ} (pos : ∀ i, 0 < ε i)
    (t : Tendsto ε p (𝓝 0)) :
    ∀ᶠ i in p, ∃ g ∈ (C i).space (N i) (D.block (B i) (c i)), g ≠ 0 ∧
      (∀ P ∈ S i, g ∉ (C i).relation (N i) (D.block (B i) (c i)) * functional P) ∧
      ∃ T : Finset (A →ₐ[k] k), T.card = b ∧ (∀ P ∈ T, P ∈ R.image) ∧
        (∀ P ∈ T, P g = 0) ∧ ∀ P ∈ T,
          ¬ (C i).relation (N i) (D.block (B i) (c i)) ≤ functional P := by
  obtain ⟨v,hv,tv⟩ := Mark.select pole reg h hc hn ne eq
    (B:=fun i ↦ D.block _ (c i)) (B₀:=D.block _ c₀) hb approx S pos t
  have vanish (P) (hp : P ∈ B₀) : P (a*(D.block B₀ c₀).elem) = 0 := by
    exact (map_mul _ _ _).trans (mul_eq_zero.mpr (Or.inr (mem_points.mp (D.scalar_mem B₀) P hp)))
  have simple (P) (hp : P ∈ B₀) :
      a*(D.block B₀ c₀).elem ∉ functional P * functional P := by
    intro e
    have n := clear _ hp
    have u := im₀ P hp
    have hs : D.Simple P := by
      obtain ⟨x,hx,rfl⟩ := u
      exact R.simple hx
    have l := scalar_simple hs hp (fun Q hQ ↦ R.separates u (im₀ Q hQ))
    have m : a - algebraMap k A (P a) ∈ functional P := RingHom.mem_ker.mpr (by simp)
    have q' : (D.block B₀ c₀).elem ∈ functional P :=
      RingHom.mem_ker.mpr (mem_points.mp (D.scalar_mem B₀) P hp)
    have z := Ideal.mul_mem_mul m q'
    rw [sub_mul] at z
    have w : algebraMap k A (P a) * (D.block B₀ c₀).elem ∈ functional P * functional P :=
      by simpa using sub_mem e z
    have d := (functional P * functional P).mul_mem_left (algebraMap k A (P a)⁻¹) w
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ n,map_one,one_mul] at d
    exact l d
  let F (i) (P : A →ₐ[k] k) := P ((C i).elem*(N i).elem) ≠ 0
  have u := hc.mul hn (Eventually.of_forall fun i ↦ (C i).exact_elem.mem)
  have z := R.roots (tv.mono fun i hi ↦ hi.2.1.1) hv im₀ vanish simple (F:=F)
    (fun P hp ↦ R.nonvanish_near P (im₀ P hp)
      (by rw [map_mul]; exact mul_ne_zero (clear _ hp) (clear _ hp))
      u (Eventually.of_forall fun i ↦ D.prod (C i).exact_elem.mem (N i).exact_elem.mem))
  filter_upwards [tv,z] with i hi e
  obtain ⟨T,hT,good,zeros,extra⟩ := e
  exact ⟨_,hi.2.1,hi.1,hi.2.2,T,hT.trans c₀,good,zeros,
    fun P hp ↦ Mark.clear_relation R _ _ _ _ (im i) (good _ hp) (extra _ hp)⟩

#print axioms nearby
end Path

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointApprox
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
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Path
variable (R : D.Path) {B : ι → Finset (A →ₐ[k] k)} {B₀ : Finset (A →ₐ[k] k)}

theorem cut_limit (reg : D.Regular s)
    (c : ∀ i, (B i).card = b) (c₀ : B₀.card = b) (im : ∀ P ∈ B₀, P ∈ R.image)
    (approach : ∀ P ∈ B₀, ∃ x : ι → k,
      Tendsto x p (𝓝 (P D.t)) ∧ ∀ i, R.P (x i) ∈ B i)
    (u : A) (hu : u ∈ points B₀) :
    ∃ m, u ∈ limits p (fun i ↦ D.cut (points (B i)) m) := by
  obtain ⟨n,hn⟩ := D.full u
  let m := b+s+n
  have h : b+s ≤ m := Nat.le_add_right _ _
  let C := fun i ↦ D.block _ (c i)
  have sub : Mark.pool C p m ≤ D.cut (points B₀) m := by
    refine le_inf (Mark.pool_sub C p m) ?_
    rintro x ⟨v,hv,t⟩
    show x ∈ points B₀
    rw [mem_points]
    intro P hp
    obtain ⟨y,e,hy⟩ := approach P hp
    have w := R.eval_on (R.pair (im _ hp)).1 (hv.mono fun i hi ↦ hi.1) t e
    rw [(R.pair (im _ hp)).2] at w
    exact tendsto_nhds_unique w (tendsto_const_nhds.congr' (hv.mono fun i hi ↦
      (mem_points.mp (show v i ∈ points (B i) from hi.2) _ (hy i)).symm))
  have eq := Submodule.eq_of_le_of_finrank_eq sub (Nat.add_left_cancel
    ((Mark.pool_card C p reg h).trans ((D.block B₀ c₀).cut_card reg h).symm))
  exact ⟨m,show u ∈ Mark.pool C p m from eq.symm ▸
    (show u ∈ D.cut (points B₀) m from ⟨D.mono (Nat.le_add_left _ _) hn,hu⟩)⟩

variable {β : Type w} {f : ι → β → k} {g : β → k}

def marks (f : β → k) (S : Finset β) := S.image (fun j ↦ R.P (f j))

theorem marks_card {g : β → k} (h : ∀ i, g i ∈ R.U) (inj : Injective g) (S : Finset β) :
    (R.marks g S).card = S.card :=
  card_image_of_injective _ (fun i j e ↦ inj (R.inj (h i) (h j) e))

theorem marks_image (h : ∀ i, g i ∈ R.U) (S : Finset β) :
    ∀ P ∈ R.marks g S, P ∈ R.image := by
  intro P hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact ⟨_,h j,rfl⟩

theorem marks_prod (h : ∀ i, g i ∈ R.U) (inj : Injective g) (S : Finset β) :
    D.atT (D.scalarPoly (R.marks g S)) = ∏ j ∈ S, (D.t - algebraMap k A (g j)) := by
  rw [D.scalar_eq,marks,prod_image]
  · exact prod_congr rfl fun j _ ↦ by rw [R.coord _ (h j)]
  · exact fun i _ j _ e ↦ inj (R.inj (h i) (h j) e)

theorem marks_tend (h : ∀ i j, f i j ∈ R.U) (inj : ∀ i, Injective (f i))
    (h₀ : ∀ j, g j ∈ R.U) (inj₀ : Injective g) (e : ∀ j, Tendsto (fun i ↦ f i j) p (𝓝 (g j)))
    (S : Finset β) :
    Arrives k p (fun i ↦ D.atT (D.scalarPoly (R.marks (f i) S)))
      (D.atT (D.scalarPoly (R.marks g S))) := by
  simp_rw [R.marks_prod h₀ inj₀,fun i ↦ R.marks_prod (h i) (inj i)]
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact arrives_const _
  | @insert j S hj ih =>
    simp_rw [prod_insert hj]
    have tv : Arrives k p (fun i ↦ D.t - algebraMap k A (f i j))
        (D.t - algebraMap k A (g j)) := by
      simpa [Algebra.smul_def] using (arrives_const (k:=k) D.t).sub
        ((arrives_const (1:A)).scale (e j))
    refine tv.mul ih (U:=D.V 1) (Eventually.of_forall fun i ↦ sub_mem D.param ?_)
    simpa [Algebra.smul_def] using (D.V 1).smul_mem (f i j) (D.mono (Nat.zero_le _) D.one)

theorem marks_approx (reg : D.Regular s) (h : ∀ i j, f i j ∈ R.U)
    (inj : ∀ i, Injective (f i)) (h₀ : ∀ j, g j ∈ R.U) (inj₀ : Injective g)
    (e : ∀ j, Tendsto (fun i ↦ f i j) p (𝓝 (g j))) (S : Finset β)
    (u : A) (hu : u ∈ points (R.marks g S)) :
    ∃ m, u ∈ limits p (fun i ↦ D.cut (points (R.marks (f i) S)) m) := by
  apply R.cut_limit reg (fun i ↦ R.marks_card (h i) (inj i) S)
    (R.marks_card h₀ inj₀ S) (R.marks_image h₀ _) _ _ hu
  intro P hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  rw [R.coord _ (h₀ j)]
  exact ⟨_,e j,fun i ↦ mem_image_of_mem _ hj⟩

#print axioms marks_approx
end Path

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointBatches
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
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Path
variable (R : D.Path)

theorem inject_near {x : k} {U : Set k} (h : U ∈ 𝓝 x) :
    ∃ z : ℕ → k, Injective z ∧ (∀ n, z n ∈ U) ∧ Tendsto z atTop (𝓝 x) := by
  obtain ⟨a,pos,lt⟩ := NormedField.exists_norm_lt_one k
  have t : Tendsto (fun n : ℕ ↦ a^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt
  have d : Tendsto (fun n : ℕ ↦ x + a^n) atTop (𝓝 x) := by simpa using t.const_add x
  obtain ⟨n,hn⟩ := eventually_atTop.mp (d.eventually h)
  refine ⟨fun m ↦ x + a^(m+n),?_,fun m ↦ hn _ (Nat.le_add_left _ _),
    d.comp (tendsto_add_atTop_nat n)⟩
  intro i j e
  have g := congrArg norm (add_left_cancel e)
  rw [norm_pow,norm_pow] at g
  exact Nat.add_right_cancel ((pow_right_strictAnti₀ pos lt).injective g)

/-- Pairwise distinct batches of l points, simultaneously converging to l distinct anchors. -/
structure Batches (R : D.Path) (l : ℕ) where
  focus : Fin l → k
  inU : ∀ i, focus i ∈ R.U
  inj : Injective focus
  row : ℕ → Fin l → k
  good : ∀ n i, row n i ∈ R.U
  distinct : ∀ {n m i j}, row n i = row m j → i = j ∧ n = m
  tend : ∀ i, Tendsto (fun n ↦ row n i) atTop (𝓝 (focus i))

theorem supply (l : ℕ) : Nonempty (R.Batches l) := by
  obtain ⟨x,hx⟩ := R.rich
  obtain ⟨v,hv,hu,_⟩ := inject_near (R.isOpen.mem_nhds hx)
  let u (i : Fin l) := v i.val
  have inj : Injective u := hv.comp Fin.val_injective
  obtain ⟨U,ho,dis⟩ := (Set.finite_range u).t2_separation
  choose z hz hy t using fun i : Fin l ↦
    inject_near (inter_mem (R.isOpen.mem_nhds (hu i.val))
      ((ho (u i)).2.mem_nhds (ho _).1))
  refine ⟨⟨u,fun _ ↦ hu _,inj,fun n i ↦ z i n,fun n i ↦ (hy i n).1,?_,t⟩⟩
  intro n m i j e
  change z i n = z j m at e
  have eq : i = j := by
    by_contra ne
    have a := dis (Set.mem_range_self i) (Set.mem_range_self j) (fun eq ↦ ne (inj eq))
    exact Set.disjoint_left.mp a (hy i n).2 (e.symm ▸ (hy j m).2)
  subst j
  exact ⟨rfl,hz i e⟩

namespace Batches
variable {R} {l : ℕ} (Z : R.Batches l)
theorem inj_row (n : ℕ) : Injective (Z.row n) := fun _ _ h ↦ (Z.distinct h).1

def batch (n : ℕ) := R.marks (Z.row n) univ

theorem card_batch (n : ℕ) : (Z.batch n).card = l := by
  rw [batch,R.marks_card (Z.good n) (Z.inj_row n),card_univ,Fintype.card_fin]

theorem disjoint_batch {n m : ℕ} (e : n ≠ m) : Disjoint (Z.batch n) (Z.batch m) := by
  apply disjoint_left.mpr
  intro P hn hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  obtain ⟨j,_,h⟩ := mem_image.mp hm
  exact e (Z.distinct (R.inj (Z.good n i) (Z.good m j) h.symm)).2

def initial (n : ℕ) := (range n).biUnion Z.batch

@[simp] theorem mem_initial {n : ℕ} {P : A →ₐ[k] k} :
    P ∈ Z.initial n ↔ ∃ m < n, P ∈ Z.batch m := by simp [initial]

theorem initial_mono : Monotone Z.initial := by
  intro i j h P hp
  obtain ⟨m,hm,e⟩ := Z.mem_initial.mp hp
  exact Z.mem_initial.mpr ⟨_,hm.trans_le h,e⟩

theorem initial_card (n : ℕ) : (Z.initial n).card = n*l := by
  rw [initial,card_biUnion (fun i _ j _ h ↦ Z.disjoint_batch h)]
  simp [Z.card_batch]

theorem initial_im (n : ℕ) : ∀ P ∈ Z.initial n, P ∈ R.image := by
  intro P hp
  obtain ⟨i,_,hi⟩ := Z.mem_initial.mp hp
  exact R.marks_image (Z.good i) _ P hi

theorem cutout {n m : ℕ} (h : n < m) (S : Finset (Fin l)) :
    ∃ T : Finset (A →ₐ[k] k), (∀ P ∈ T, P ∈ R.image) ∧
      T.card + S.card + n*l = m*l ∧
      points (Z.initial m) = points (Z.initial n)*points (R.marks (Z.row n) S)*points T := by
  let B := R.marks (Z.row n) S
  let U := Z.initial n ∪ B
  have hb : B ⊆ Z.batch n := Finset.image_subset_image (subset_univ _)
  have u : U ⊆ Z.initial m := union_subset (Z.initial_mono h.le)
    (fun P hp ↦ Z.mem_initial.mpr ⟨_,h,hb hp⟩)
  have d : Disjoint (Z.initial n) B := by
    refine disjoint_left.mpr fun P hp hq ↦ ?_
    obtain ⟨i,hi,e⟩ := Z.mem_initial.mp hp
    exact disjoint_left.mp (Z.disjoint_batch hi.ne) e (hb hq)
  let T := Z.initial m \ U
  have e : U ∪ T = Z.initial m := union_sdiff_of_subset u
  have dis : Disjoint U T := disjoint_sdiff
  refine ⟨T,fun P hp ↦ Z.initial_im m _ (mem_sdiff.mp hp).1,?_,?_⟩
  · have c := congrArg Finset.card e
    rw [card_union_of_disjoint dis,show U = _ from rfl,card_union_of_disjoint d,
      Z.initial_card,Z.initial_card] at c
    have c' : B.card = S.card := R.marks_card (Z.good _) (Z.inj_row _) _
    omega
  · rw [← e]
    simp only [points,prod_union dis,prod_union d,U,B] 
end Batches
end Path

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointLag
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
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

def doubly : Filter (ℕ × ℕ) :=
  (hyperfilter ℕ).toFilter.bind (fun n ↦ (hyperfilter ℕ).toFilter.map (Prod.mk n))

theorem doubly_iff {P : ℕ × ℕ → Prop} :
    (∀ᶠ z in doubly, P z) ↔ ∀ᶠ n in hyperfilter ℕ, ∀ᶠ m in hyperfilter ℕ, P (n,m) := by
  change {z | P z} ∈ doubly ↔ _
  unfold doubly
  rw [mem_bind]
  exact eventually_iff_exists_mem.symm

instance doubly_ne : doubly.NeBot := by
  refine ⟨fun h ↦ ?_⟩
  have t : ∀ᶠ _ in doubly, False := by simp [h]
  obtain ⟨n,v⟩ := (doubly_iff.mp t).exists
  exact v.exists.choose_spec

def lag : Ultrafilter (ℕ × ℕ) := Ultrafilter.of doubly

theorem lag_left : Tendsto Prod.fst lag.toFilter (hyperfilter ℕ).toFilter := by
  intro s hs
  have e : ∀ᶠ z in doubly, z.1 ∈ s := doubly_iff.mpr
    (show ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ᶠ _m in (hyperfilter ℕ).toFilter, n ∈ s from
    (show ∀ᶠ n in hyperfilter ℕ, n ∈ s from hs).mono fun _ h ↦ Eventually.of_forall fun _ ↦ h)
  exact e.filter_mono (Ultrafilter.of_le doubly)

theorem lag_right : Tendsto Prod.snd lag.toFilter (hyperfilter ℕ).toFilter := by
  intro s hs
  have e : ∀ᶠ z in doubly, z.2 ∈ s :=
    doubly_iff.mpr (Eventually.of_forall fun _ ↦ hs)
  exact e.filter_mono (Ultrafilter.of_le doubly)

theorem lag_lt : ∀ᶠ z in lag.toFilter, z.1 < z.2 :=
  ((doubly_iff (P:=fun z ↦ z.1 < z.2)).mpr (Eventually.of_forall
    fun n ↦ (eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop)).filter_mono
      (Ultrafilter.of_le doubly)

theorem lag_tend : Tendsto Prod.fst lag.toFilter atTop :=
  lag_left.mono_right Nat.hyperfilter_le_atTop

theorem lag_rate : Tendsto (fun z : ℕ × ℕ ↦ (1:ℝ)/(z.1+1)) lag (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp lag_tend

namespace Path.Batches
variable {R : D.Path} {l : ℕ} (Z : R.Batches l)

theorem ample (big : b + q*D.d ≤ l) {a : A} (ha : a ∈ D.V q) (ne : a ≠ 0) :
    ∃ S : Finset (Fin l), S.card = b ∧ ∀ P ∈ R.marks Z.focus S, P a ≠ 0 := by
  let T := univ.filter fun j ↦ R.P (Z.focus j) a = 0
  have bound : T.card ≤ q*D.d := by
    rw [← R.marks_card Z.inU Z.inj T]
    refine D.zero_count ne ha ?_
    intro P hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hj).2
  have eq := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ,Fintype.card_fin] at eq
  obtain ⟨S,hS,c⟩ := exists_subset_card_eq (s:=univ \ T) (n:=b) (by omega)
  refine ⟨S,c,?_⟩
  intro P hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  exact fun e ↦ (mem_sdiff.mp (hS hj)).2 (mem_filter.mpr ⟨mem_univ _,e⟩)

theorem represent {L : ℕ} (Z : R.Batches (L*D.d)) (reg : D.Regular s)
    (hr : 2*s < r) :
    ∃ F : ∀ n, D.Residual (points (Z.initial n)) (n*L) r,
      ∃ a : A, a ≠ 0 ∧ Arrives k (hyperfilter ℕ) (fun n ↦ (F n).C.elem) a := by
  have ex (n : ℕ) : Nonempty (D.Residual (points (Z.initial n)) (n*L) r) :=
    reg.residual (D.points_ne _) (by rw [D.points_degree,Z.initial_card,mul_assoc]) hr
  let F := fun n ↦ Classical.choice (ex n)
  obtain ⟨c,a,hc,ne,t⟩ := scale_limit (D.V (r*D.d)) (x:=fun n ↦ (F n).C.elem)
    (p:=hyperfilter ℕ) (Eventually.of_forall fun n ↦ (F n).C.exact_elem.mem)
    (Eventually.of_forall fun n ↦ (F n).C.exact_elem.ne)
  let G (n) : D.Residual (points (Z.initial n)) (n*L) r :=
    { F n with C := (F n).C.scale (c n) (hc n) }
  refine ⟨G,a,ne,t.congr (Eventually.of_forall fun i ↦ ?_)⟩
  simp [G,Mark.elem,Mark.scale,atT,Algebra.smul_def]
end Path.Batches

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointLocal
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Path
variable (R : D.Path)

theorem many_sections (pole : D.PoleSaturated) (reg : D.Regular s) (hr : 2*s < r)
    (hb : 2*s*D.d < b) {L : ℕ} (hl : b + (r*D.d)*D.d ≤ L*D.d) :
    ∀ᶠ z in lag.toFilter, D.Splits R.image ((z.2-z.1)*L) := by
  obtain ⟨Z⟩ := R.supply (L*D.d)
  obtain ⟨F,a,ne,t⟩ := Z.represent reg hr
  have ha : a ∈ D.V (r*D.d) :=
    t.mem (Eventually.of_forall fun n ↦ (F n).C.exact_elem.mem)
  obtain ⟨B,hB,hcl⟩ := Z.ample (q:=r*D.d) (b:=b) hl ha ne
  let c := fun n ↦ (F n).C
  let W := fun z : ℕ × ℕ ↦ R.marks (Z.row z.1) B
  let W₀ := R.marks Z.focus B
  have cw (z : ℕ × ℕ) : (W z).card = b :=
    (R.marks_card (Z.good _) (Z.inj_row _) B).trans hB
  have cw₀ : W₀.card = b := (R.marks_card Z.inU Z.inj B).trans hB
  have eq : Mark.pool (c ∘ Prod.snd) lag (r*D.d+s) =
      Mark.pool (c ∘ Prod.fst) lag (r*D.d+s) :=
    (Mark.pool_transfer (C:=c) reg lag_right le_rfl).trans
      (Mark.pool_transfer reg lag_left le_rfl).symm
  have conv (j) : Tendsto (fun z ↦ Z.row z.1 j) lag.toFilter (𝓝 (Z.focus j)) :=
    (Z.tend j).comp lag_tend
  have add (z : ℕ × ℕ) : ∃ T : Finset (A →ₐ[k] k), z.1 < z.2 →
      (∀ P ∈ T, P ∈ R.image) ∧ T.card + b + z.1*(L*D.d) = z.2*(L*D.d) ∧
      points (Z.initial z.2) = points (Z.initial z.1)*points (W z)*points T := by
    by_cases e : z.1 < z.2
    · obtain ⟨T,hT,d,u⟩ := Z.cutout e B
      rw [hB] at d
      exact ⟨_,fun _ ↦ ⟨hT,d,u⟩⟩
    · exact ⟨∅,fun he ↦ False.elim (e he)⟩
  choose S hS using add
  have ev := R.nearby (p:=lag) (B:=W) (B₀:=W₀) (a:=a) (ε:=fun z ↦ (1:ℝ)/(z.1+1)) (C:=c ∘ Prod.snd) (N:=c ∘ Prod.fst) pole reg hb
    (t.comp lag_right) (t.comp lag_left) ne eq cw cw₀
    (R.marks_tend (fun z : ℕ × ℕ ↦ Z.good z.1) (fun z ↦ Z.inj_row z.1) Z.inU Z.inj conv B)
    (R.marks_approx reg (fun z : ℕ × ℕ ↦ Z.good z.1) (fun z ↦ Z.inj_row z.1) Z.inU Z.inj conv B)
    (fun z ↦ R.marks_image (Z.good _) B) (R.marks_image Z.inU B)
    hcl S (fun z ↦ by positivity) lag_rate
  filter_upwards [lag_lt,ev] with z l h
  obtain ⟨g,hg,nz,avoid,T,count,good,vanish,clear⟩ := h
  obtain ⟨old,card,eq'⟩ := hS z l
  have hle := Nat.mul_le_mul_right L l.le
  rw [Nat.sub_mul]
  refine D.insert_zeros (S:=S z) (T:=T) (U:=R.image) (g:=g) (F z.1) (F z.2) (D.block _ (cw z)) hle eq' ?_ old
    hg nz avoid count good vanish clear
  rw [Nat.sub_mul,mul_assoc,mul_assoc]
  omega

theorem local_split (pole : D.PoleSaturated) :
    ∀ᶠ L in atTop, ∀ᶠ z in lag.toFilter, D.Splits R.image ((z.2-z.1)*L) := by
  obtain ⟨s,reg⟩ := D.eventually_regular
  let r := 2*s+1
  let b := 2*s*D.d+1
  filter_upwards [eventually_ge_atTop (b + (r*D.d)*D.d)] with L hl
  exact R.many_sections pole reg (r:=r) (b:=b) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hl.trans (Nat.le_mul_of_pos_right L D.d_pos))

#print axioms local_split
end Path

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointOpen
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Path
variable (R : D.Path) {σ : Type w} [Fintype σ] (e : σ → A)

def fully (a : A) : Prop :=
  ∃ T : Finset (A →ₐ[k] k), T.Nonempty ∧ (∀ P ∈ T, P ∈ R.image) ∧ principal a = points T

theorem open_split (hn : 0 < n)
    (span : D.V n = Submodule.span k (Set.range e)) (h : D.Splits R.image n) :
    (interior {c : σ → k | R.fully (∑ j, c j • e j)}).Nonempty := by
  obtain ⟨f,hf,ne,S,card,hs,eq⟩ := h
  obtain ⟨p,eqp⟩ := (Submodule.mem_span_range_iff_exists_fun k (v:=e)).mp
    (show f ∈ Submodule.span k (Set.range e) from span ▸ hf)
  subst f
  let v (a : σ → k) := ∑ j, a j • e j
  have t : Arrives k (𝓝 p) v (v p) :=
    by
      intro f
      simp only [v,map_sum,map_smul]
      exact tendsto_finset_sum _ fun j _ ↦ ((continuous_apply j).tendsto p).smul tendsto_const_nhds
  have hv (a) : v a ∈ D.V n := by
    rw [span]
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨a,rfl⟩
  have z : v p ∈ points S := by
    rw [← eq]
    exact Ideal.mem_span_singleton.mpr dvd_rfl
  have b := R.roots (v:=v) (s:=n) (a:=v p) (l:=𝓝 p) (S:=S) (Eventually.of_forall hv) t hs (mem_points.mp z)
    (fun _ hP ↦ D.points_avoid eq hP) (F:=fun _ _ ↦ True)
    (fun P hP ↦ Eventually.of_forall fun _ ↦ trivial)
  refine ⟨p,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [b,t.ev_ne ne] with a ha hne
  obtain ⟨T,c,ht,ht',_⟩ := ha
  exact ⟨T,Finset.card_pos.mp ((c.trans card).symm ▸ Nat.mul_pos hn D.d_pos),ht,
    D.saturated hne (hv _) (c.trans card) ht'⟩

end Path


end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- DPeriodTwist
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Unram
open scoped Classical TensorProduct
open Module
universe u v w z
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] alg
set_option linter.unusedSectionVars false
variable {p f e : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {π : V}
    {F : Type w} [Field F] [CharP F p] [Finite F] {ι : Type z} [Fintype ι]
local notation "Wi" => WittVector p k
local notation "T₀" => Wi ⊗[ℤ_[p]] V
local notation "L" => Ext.left ℤ_[p] Wi V
local notation "R" => Ext.right ℤ_[p] Wi V
local notation "φ" => fun n : ℕ ↦ Ext.op V (frob p k ^ n)
local notation "τ" => WittVector.teichmuller p

variable [IsAlgClosed k]

theorem twist (b : Basis ι ℤ_[p] V) (hf : 0 < f) (he : 0 < e)
    (hp : π ∣ (p:V)) (hp' : (p:V) ∣ π^e)
    (r : V →+* F) (hk : ∀ x, r x=0 → π ∣ x)
    (hl : p^f = Nat.card F) {z₀ : Vˣ} (hz : IsPrimitiveRoot (r z₀.val) (p^f-1))
    {d : T₀} {x : k} (hx : x ≠ 0)
    (hd : Average (ratio p x z₀) (p^f-1) d)
    (hP : Partition (fun i ↦ φ i d) f) (hc : φ f d = d)
    (u : Vˣ) : ∃ b : T₀, IsUnit b ∧ φ f b = R u.val * b := by
  haveI := Ext.adic Wi b he hp hp'
  haveI := Fintype.ofFinite F
  have hm : (r u.val) ^ (p^f-1) = 1 := by
    rw [hl,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (u.isUnit.map r).ne_zero
  haveI : NeZero (p^f-1) := ⟨by
    have := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
    omega⟩
  obtain ⟨m,_,hm'⟩ := hz.eq_pow_of_pow_eq_one hm
  obtain ⟨s,hs,hs'⟩ := teich_twist hf hx hd hP hc m
  let v := u * (z₀^m)⁻¹
  have hv : z₀.val^m * v.val = u.val := by
    change (z₀^m).val * (u.val * ((z₀^m)⁻¹).val) = _
    rw [mul_left_comm,Units.mul_inv,mul_one]
  have hh : r v.val=1 := by
    apply (u.isUnit.map r).mul_left_cancel
    rw [mul_one,←hm',←map_pow,←map_mul,hv,map_pow,hm']
  have hv' : R π ∣ R v.val - 1 := by
    rw [←map_one R,←map_sub]
    exact map_dvd _ (hk _ (by rw [map_sub,hh,map_one,sub_self]))
  obtain ⟨t,ht,ht'⟩ := principal_unit (φ f) (Ext.op_right _ π) (tensor_surj hf hp) hv'
  refine ⟨s*t,hs.mul ht,?_⟩
  rw [map_mul,hs',ht',mul_mul_mul_comm,←map_mul,hv]

theorem scalar_twist (hf : 0 < f) (u : ℤ_[p]ˣ) :
    ∃ b : Wi, IsUnit b ∧ (frob p k ^ f) b = base p k u.val * b := by
  let y := base p k u.val
  let x := WittVector.constantCoeff y
  have hx : x ≠ 0 := ((u.isUnit.map (base p k)).map WittVector.constantCoeff).ne_zero
  obtain ⟨s,hs,hs'⟩ := teich_unit (p:=p) hf hx
  let z : Wiˣ := ((isUnit_iff_ne_zero.mpr hx).map (WittVector.teichmuller p)).unit
  have hz : z.val = τ x := rfl
  let v := y * (z⁻¹).val
  have hv : τ x * v = y := by
    unfold v
    rw [←hz,mul_left_comm,Units.mul_inv,mul_one]
  have hh : WittVector.constantCoeff v=1 := by
    apply (isUnit_iff_ne_zero.mpr hx).mul_left_cancel
    rw [mul_one]
    have ht := congrArg WittVector.constantCoeff hv
    rw [map_mul, WittVector.constantCoeff_apply,WittVector.teichmuller_coeff_zero] at ht
    exact ht
  have hv' : (p:Wi) ∣ v - 1 := by
    rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
      ←WittVector.constantCoeff_apply,map_sub,hh,map_one,sub_self]
  obtain ⟨t,ht,ht'⟩ := principal_unit (frob p k ^ f).toRingHom (map_natCast _ _) (surj hf) hv'
  refine ⟨s*t,hs.mul ht,?_⟩
  change (frob p k ^ f) t = _ at ht'
  rw [map_mul,hs',ht',mul_mul_mul_comm,hv]

end BUFM.Periods.DivisionTower.Unram
end

end


-- DPeriodClosed
section




/-! # The residue field in an algebraic closure -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open Polynomial IsLocalRing
universe u v w

theorem residue_closed (R : Type u) (S : Type v) [CommRing R] [IsLocalRing R]
    [Field S] [Algebra R S] [IsAlgClosed S] (hi : Function.Injective (algebraMap R S))
    (h : ∀ x : S, IsIntegral R x → ∃ y, algebraMap R S y = x) :
    IsAlgClosed (ResidueField R) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  have hl : p ∈ Polynomial.lifts (residue R) :=
    (Polynomial.mem_lifts p).mpr (Polynomial.map_surjective _ residue_surjective p)
  obtain ⟨q,hq,hdeg,hmon⟩ := lifts_and_degree_eq_and_monic hl hm
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q.map (algebraMap R S)) (by
    rw [hmon.degree_map,hdeg]
    exact (degree_pos_of_irreducible hp).ne')
  have ht : IsIntegral R x := ⟨q,hmon,by rw [←eval_map]; exact hx⟩
  obtain ⟨y,hy⟩ := h _ ht
  have hz : Polynomial.eval y q = 0 := by
    apply hi
    rw [←eval₂_at_apply,hy,←eval_map,map_zero]
    exact hx
  exact ⟨residue R y,by rw [←hq,eval_map,eval₂_at_apply,hz,map_zero]⟩

#print axioms residue_closed
end BUFM.Periods.DivisionTower
end

end


-- DPeriodChangeBase
section

/-! # Extension of the integral lattice to the rational tensor -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Ext
open scoped Classical TensorProduct
open Module
universe u v w z k h a
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 180000
variable {O : Type u} {K : Type v} {V : Type w} {M : Type z} {A : Type h} {B : Type a}
    [CommRing O] [CommRing K] [CommRing V] [CommRing M] [CommRing A] [CommRing B]
    [Algebra O A] [Algebra O V] [Algebra K B] [Algebra K M] {ι : Type k} [Fintype ι]

structure BasePair (O : Type u) (K : Type v) (V : Type w) (M : Type z) (A : Type h) (B : Type a)
    [CommRing O] [CommRing K] [CommRing V] [CommRing M] [CommRing A] [CommRing B]
    [Algebra O A] [Algebra O V] [Algebra K B] [Algebra K M] where
  s : O →+* K
  j : V →+* M
  r : A →+* B
  sv : ∀ x, j (algebraMap O V x)=algebraMap K M (s x)
  sa : ∀ x, r (algebraMap O A x)=algebraMap K B (s x)

namespace BasePair
variable (P : BasePair O K V M A B)

theorem balance (x : O) : left K B M (P.r (algebraMap O A x)) =
    right K B M (P.j (algebraMap O V x)) := by
  rw [P.sv,P.sa]
  change algebraMap K B (P.s x) ⊗ₜ[K] (1:M) = (1:B) ⊗ₜ[K] algebraMap K M (P.s x)
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
  exact TensorProduct.smul_tmul _ _ _

def apply : A ⊗[O] V →+* B ⊗[K] M :=
  pair O ((left K B M).comp P.r) ((right K B M).comp P.j) P.balance

theorem onL (x : A) : P.apply (left O A V x)=left K B M (P.r x) := pair_left _
theorem onR (x : V) : P.apply (right O A V x)=right K B M (P.j x) := pair_right _

theorem pure_apply (w : A) (v : V) : P.apply (w ⊗ₜ[O] v) = P.r w ⊗ₜ[K] P.j v := by
  rw [←pure,map_mul,onL,onR,pure]

theorem op_apply (φ : A →ₐ[O] A) (ψ : B →ₐ[K] B) (h : ∀ x, ψ (P.r x)=P.r (φ x))
    (x : A ⊗[O] V) : op M ψ (P.apply x)=P.apply (op V φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul w v => simp only [pure_apply,op_tmul,h]

theorem orbit_apply (φ : A →ₐ[O] A) (ψ : B →ₐ[K] B) (h : ∀ x, ψ (P.r x)=P.r (φ x))
    (x : A ⊗[O] V) (n : ℕ) : orbit ψ (P.apply x) n=P.apply (orbit φ x n) := by
  induction n with
  | zero => rw [orbit_zero,orbit_zero]
  | succ n ih => rw [←orbit_step,←orbit_step,ih,P.op_apply _ _ h]

variable (b : Basis ι O V) (c : Basis ι K M) (hb : ∀ i, P.j (b i)=c i)
include hb

theorem basis (i : ι) :
    P.apply ((b.baseChange A) i)=(c.baseChange B) i := by
  rw [Basis.baseChange_apply,Basis.baseChange_apply,pure_apply,map_one,hb]

theorem norm (x : A ⊗[O] V) : Algebra.norm B (P.apply x)=P.r (Algebra.norm A x) :=
  norm_map (b.baseChange A) (c.baseChange B) P.r P.apply P.onL (P.basis b c hb) x

theorem injective (h : Function.Injective P.r) : Function.Injective P.apply :=
  injective_map (b.baseChange A) (c.baseChange B) P.r P.apply P.onL (P.basis b c hb) h

theorem parameter (x : V) :
    Algebra.norm K (P.j x)=P.s (Algebra.norm O x) :=
  norm_map b c P.s P.j P.sv hb x

end BasePair
end BUFM.Periods.DivisionTower.Ext
end

end


-- DPeriodRamification
section





/-! # Valuation of the norm of a uniformizer over the p-adic integers -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
open Module IsLocalRing IsDiscreteValuationRing
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
variable {p f e : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [IsDomain V]
  [IsDiscreteValuationRing V] [Algebra ℤ_[p] V]
  [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
  {π : V}

theorem residue_rank (h : Irreducible π) (hp : Associated (p:V) (π^e))
    (hq : Nat.card (ResidueField V)=p^f) :
    finrank ℤ_[p] V = f*e := by
  let I := maximalIdeal ℤ_[p]
  let J := I.map (algebraMap ℤ_[p] V)
  have hm := (irreducible_iff_uniformizer _).mp h
  have hJ : J = (maximalIdeal V)^e := by
    unfold J I
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,map_natCast,hm,
      Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton]
    exact hp
  have hc : Nat.card (V ⧸ J) = (p^f)^e := by
    rw [hJ,KernelSize.size_of_power_quotient hm,hq]
  letI := Ideal.Quotient.field I
  have hc' : Nat.card (ℤ_[p] ⧸ I) = p := by
    refine (Nat.card_congr (PadicInt.residueField (p:=p)).toEquiv).trans ?_
    rw [Nat.card_eq_fintype_card,ZMod.card]
  haveI : Finite (ℤ_[p] ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hc']; exact NeZero.ne p)
  haveI : Finite (V ⧸ J) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (pow_ne_zero _ (NeZero.ne p)))
  have hr := Module.natCard_eq_pow_finrank (K:=ℤ_[p] ⧸ I) (V:=V ⧸ J)
  rw [hc,hc',←pow_mul,IsLocalRing.finrank_quotient_map] at hr
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hr.symm

theorem parameter_norm (h : Irreducible π) (hp : Associated (p:V) (π^e)) (he : 0<e)
    (hq : Nat.card (ResidueField V)=p^f) :
    Associated (Algebra.norm ℤ_[p] π) ((p:ℤ_[p])^f) := by
  have hx := hp.map (Algebra.norm ℤ_[p])
  rw [←map_natCast (algebraMap ℤ_[p] V),Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis ℤ_[p] V),←finrank_eq_card_chooseBasisIndex,map_pow,residue_rank h hp hq] at hx
  have hπ : Irreducible (p:ℤ_[p]) := PadicInt.irreducible_p
  have hn : Algebra.norm ℤ_[p] π ≠ 0 := by
    intro h₀
    rw [h₀,zero_pow he.ne'] at hx
    exact (pow_ne_zero _ hπ.ne_zero) ((associated_zero_iff_eq_zero _).mp hx)
  obtain ⟨s,hs⟩ := associated_pow_irreducible hn hπ
  have heq := hx.trans (Associated.pow_pow hs)
  rw [←pow_mul] at heq
  have he' := dvd_dvd_iff_associated.mpr heq
  have h₁ := (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).mp he'.1
  have h₂ := (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).mp he'.2
  have hh : f=s := Nat.eq_of_mul_eq_mul_right he (le_antisymm h₁ h₂)
  rwa [hh]

#print axioms parameter_norm
end BUFM.Periods.DivisionTower
end

end


-- DPeriodDVR
section



/-! # Uniformizer and generator data for the integral construction -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Unram.alg
variable {p f e : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra ℤ_[p] V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    {π : V} {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
    {ι : Type v} [Fintype ι]

theorem kernel_uniformizer (hπ : Irreducible π) (x : V) : residue V x = 0 ↔ π ∣ x := by
  rw [residue_eq_zero_iff,(irreducible_iff_uniformizer _).mp hπ,
    Ideal.mem_span_singleton]

theorem parameter_data (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p] (hπ : Irreducible π) :
    π ∣ (p:V) ∧ ∃ e : ℕ, 0 < e ∧ Associated (p:V) (π^e) := by
  have hp : π ∣ (p:V) :=
    (kernel_uniformizer hπ _).mp (by rw [map_natCast,CharP.cast_eq_zero])
  obtain ⟨e,he⟩ := associated_pow_irreducible (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:V)≠0) hπ
  refine ⟨hp,e,?_,he⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,pow_zero] at he
  exact hπ.not_isUnit (isUnit_of_dvd_one (hp.trans he.dvd))

theorem finite_data (p : ℕ) [Fact p.Prime] (V : Type u)
    [CommRing V] [IsLocalRing V] [Finite (ResidueField V)] [CharP (ResidueField V) p] :
    0 < Nat.log p (Nat.card (ResidueField V)) ∧
    Nat.card (ResidueField V) = p ^ Nat.log p (Nat.card (ResidueField V)) := by
  letI := Fintype.ofFinite (ResidueField V)
  obtain ⟨f,_,hf⟩ := FiniteField.card (ResidueField V) p
  rw [Nat.card_eq_fintype_card,hf,Nat.log_pow (Fact.out : p.Prime).one_lt]
  exact ⟨f.property,rfl⟩

theorem choose_root (hq : Nat.card (ResidueField V)=p^f) :
    ∃ z : Vˣ, z.val^(p^f-1)=1 ∧ IsPrimitiveRoot (residue V z.val) (p^f-1) := by
  obtain ⟨χ,hu,hχ⟩ := PositiveBG.lift_tame (R:=V) (RingHom.id _) (MonoidHom.id _)
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ResidueField V)ˣ)
  rw [Nat.card_units,hq] at hx
  have h : χ x ^ (p^f-1) = 1 := by simpa only [Nat.card_units,hq] using hu x
  have hx' : IsPrimitiveRoot x (p^f-1) := hx ▸ IsPrimitiveRoot.orderOf x
  refine ⟨χ x,congrArg Units.val h,?_⟩
  rw [←hχ]
  exact hx'.map_of_injective (f:=Units.coeHom _) (fun _ _ h ↦ Units.ext h)

structure Marker (p f : ℕ) [Fact p.Prime] {V : Type u} [CommRing V] [IsLocalRing V]
    [Algebra ℤ_[p] V] {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
    (r : V →+* k) where
  pos : 0 < f
  card : Nat.card (ResidueField V)=p^f
  z : Vˣ
  tors : z.val^(p^f-1)=1
  gen : IsPrimitiveRoot (residue V z.val) (p^f-1)
  d : WittVector p k ⊗[ℤ_[p]] V
  mean : Average (Unram.ratio p (r z.val) z) (p^f-1) d
  orbit : Partition (fun i ↦ Ext.op V (Unram.frob p k ^ i) d) f
  fixed : Ext.op V (Unram.frob p k ^ f) d = d

theorem marker_at (b : Basis ι ℤ_[p] V) (j : ResidueField V →+* k) (hπ : Irreducible π)
    (hl : f = Nat.log p (Nat.card (ResidueField V))) :
    Nonempty (Marker p f (j.comp (residue V))) := by
  obtain ⟨hp,e,he,hp'⟩ := parameter_data p hπ
  obtain ⟨hf,hq⟩ := finite_data p V
  rw [←hl] at hf hq
  obtain ⟨z,hz,hz'⟩ := choose_root hq
  obtain ⟨d,hd,hP,hc⟩ := Unram.marked b hf he hp hp'.dvd (r:=residue V) residue_surjective
    (fun x ↦ (kernel_uniformizer hπ x).mp) j hl hz hz'
  exact ⟨⟨hf,hq,z,hz,hz',d,hd,hP,hc⟩⟩

theorem Marker.twist [IsAlgClosed k] {r : V →+* k} (A : Marker p f r)
    (b : Basis ι ℤ_[p] V) (hπ : Irreducible π) (u : Vˣ) :
    ∃ c : WittVector p k ⊗[ℤ_[p]] V, IsUnit c ∧
      Ext.op V (Unram.frob p k ^ f) c = Ext.right ℤ_[p] (WittVector p k) V u.val * c := by
  obtain ⟨hp,e,he,hp'⟩ := parameter_data p hπ
  exact Unram.twist b A.pos he hp hp'.dvd (residue V) (fun x ↦ (kernel_uniformizer hπ x).mp)
    A.card.symm A.gen (A.z.isUnit.map r).ne_zero A.mean A.orbit A.fixed u

#print axioms marker_at
#print axioms Marker.twist

end BUFM.Periods.DivisionTower
end

end


-- IParameter
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Unram.alg
variable {p f g e : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra ℤ_[p] V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    {π : V} {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
    {ι : Type v} [Fintype ι]

variable {M : Type u} [Field M] [Algebra ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    [IsFractionRing V M] [Module.Finite ℤ_[p] V] [Module.Free ℤ_[p] V]
    (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] M) (hb : ∀ i, algebraMap V M (b i) = c i)
local notation "N" => Algebra.norm ℚ_[p]
local notation "j" => algebraMap V M
local notation "r" => algebraMap ℤ_[p] ℚ_[p]

theorem padic_unit_order (u : ℤ_[p]ˣ) : (r u.val).valuation = 0 := by
  have h := congrArg (fun x : ℤ_[p] ↦ (r x).valuation) (Units.mul_inv u)
  dsimp only at h
  rw [map_mul,Padic.valuation_mul (u.isUnit.map r).ne_zero ((u⁻¹).isUnit.map r).ne_zero,
    map_one,Padic.valuation_one] at h
  change (u.val : ℚ_[p]).valuation + ((u⁻¹).val : ℚ_[p]).valuation = 0 at h
  change (u.val : ℚ_[p]).valuation = 0
  rw [PadicInt.valuation_coe,PadicInt.valuation_coe] at h
  rw [PadicInt.valuation_coe]
  omega

include hb in
theorem parameter_order (hπ : Irreducible π) (hq : Nat.card (ResidueField V) = p ^ g)
    {x : V} {m : ℕ} (he : Associated x (π ^ m)) :
    (N (j x)).valuation = m * (g:ℤ) := by
  have h : ∀ z, j (algebraMap ℤ_[p] V z) = algebraMap ℚ_[p] M (r z) :=
    fun z ↦ by rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
  rw [norm_map b c r j h hb]
  obtain ⟨_,e,he',hp⟩ := parameter_data p hπ
  have hh := he.map (Algebra.norm ℤ_[p])
  rw [map_pow] at hh
  obtain ⟨u,hu⟩ := (hh.trans (Associated.pow_pow (parameter_norm hπ hp he' hq))).symm
  rw [←hu,map_mul,map_pow,map_pow,map_natCast,Padic.valuation_mul
    (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))) (u.isUnit.map r).ne_zero,
    padic_unit_order,add_zero,Padic.valuation_pow,Padic.valuation_pow,Padic.valuation_p,mul_one]

include hb in
theorem norm_unit (hg : 0 < g) (hπ : Irreducible π) (hq : Nat.card (ResidueField V) = p ^ g)
    (a : Mˣ) (ha : (N a.val).valuation = 0) : ∃ u : Vˣ, j u.val = a.val := by
  obtain ⟨x,y,hy,h⟩ := IsFractionRing.div_surjective (A:=V) a.val
  have hy' := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective V M)).mpr hy'
  have he := (div_eq_iff hn).mp h
  have hx : x ≠ 0 := fun h₀ ↦ (mul_ne_zero a.ne_zero hn)
    (he.symm.trans (by rw [h₀,map_zero]))
  obtain ⟨m,hm⟩ := associated_pow_irreducible hx hπ
  obtain ⟨n,hk⟩ := associated_pow_irreducible hy' hπ
  have ht := parameter_order b c hb hπ hq hm
  rw [he,map_mul,Padic.valuation_mul (a.isUnit.map N).ne_zero
    ((isUnit_iff_ne_zero.mpr hn).map N).ne_zero,ha,zero_add,parameter_order b c hb hπ hq hk] at ht
  have hm' : n = m := by exact_mod_cast mul_right_cancel₀ (by omega : (g:ℤ)≠0) ht
  subst n
  obtain ⟨u,hu⟩ := hk.trans hm.symm
  refine ⟨u,mul_left_cancel₀ hn ?_⟩
  rw [←map_mul,hu,he,mul_comm]

#print axioms norm_unit
end BUFM.Periods.DivisionTower
end

end


-- IPrincipal
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Unram.alg
variable {p f g e : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra ℤ_[p] V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    {π : V} {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
    {ι : Type v} [Fintype ι]

theorem principal_twist [IsAlgClosed k] (b : Basis ι ℤ_[p] V) (hf : 0 < f)
    (hπ : Irreducible π) (hcard : Nat.card (ResidueField V) = p ^ g) (u : Vˣ) :
    ∃ c : WittVector p k ⊗[ℤ_[p]] V, IsUnit c ∧ Ext.op V (Unram.frob p k ^ f) c =
      Ext.right ℤ_[p] (WittVector p k) V (u.val ^ (p ^ g - 1)) * c := by
  obtain ⟨hp,e,he,hp'⟩ := parameter_data p hπ
  haveI := Ext.adic (WittVector p k) b he hp hp'.dvd
  haveI := Fintype.ofFinite (ResidueField V)
  let r := Ext.right ℤ_[p] (WittVector p k) V
  have hm : r π ∣ r (u.val^(p^g-1)) - 1 := by
    rw [←map_one r,←map_sub]
    apply map_dvd
    rw [←kernel_uniformizer hπ,map_sub,map_one,sub_eq_zero,map_pow,←hcard,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (u.isUnit.map (residue V)).ne_zero
  exact principal_unit (Ext.op V (Unram.frob p k ^ f)) (Ext.op_right _ π)
    (Unram.tensor_surj hf hp) hm

#print axioms principal_twist
end BUFM.Periods.DivisionTower
end

end


-- IRatio
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Unram.alg
variable {p f g e : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra ℤ_[p] V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    {π : V} {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
    {ι : Type v} [Fintype ι]

variable {M : Type u} [Field M] [Algebra ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    [IsFractionRing V M] [Module.Finite ℤ_[p] V] [Module.Free ℤ_[p] V]
    (b : Basis ι ℤ_[p] V) (c : Basis ι ℚ_[p] M) (hb : ∀ i, algebraMap V M (b i) = c i)
local notation "N" => Algebra.norm ℚ_[p]
local notation "j" => algebraMap V M
local notation "r" => algebraMap ℤ_[p] ℚ_[p]

include hb in
theorem ratio_unit (hg : 0 < g) (hπ : Irreducible π) (hq : Nat.card (ResidueField V) = p ^ g)
    (m a : Mˣ) (hm : j π = m.val) (d : ℤ) (ha : (N a.val).valuation = f * d) :
    ∃ u : Vˣ, j u.val = m.val ^ ((f:ℤ)*d) / a.val ^ g := by
  let x := m ^ ((f:ℤ)*d) / a ^ g
  have hπ' := parameter_order b c hb hπ hq
    (by rw [pow_one] : Associated π (π^1))
  rw [hm,Nat.cast_one,one_mul] at hπ'
  have hv : x.val = m.val ^ ((f:ℤ)*d) / a.val ^ g := by
    unfold x
    rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val,div_eq_mul_inv]
  rw [←hv]
  apply norm_unit b c hb hg hπ hq
  let α := Units.map (Algebra.norm ℚ_[p] (S:=M))
  change (α x).val.valuation = 0
  change (α m).val.valuation = _ at hπ'
  change (α a).val.valuation = _ at ha
  unfold x
  rw [map_div,map_zpow,map_pow,div_eq_mul_inv,Units.val_mul,
    Padic.valuation_mul (α m ^ ((f:ℤ)*d)).ne_zero ((α a ^ g)⁻¹).ne_zero,
    Units.val_zpow_eq_zpow_val,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
    ←zpow_neg_one,Padic.valuation_zpow,Padic.valuation_zpow,Padic.valuation_pow,hπ',ha]
  ring

#print axioms ratio_unit
end BUFM.Periods.DivisionTower
end

end
