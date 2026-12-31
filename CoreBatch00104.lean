import Positive.LocalOrbit
import Positive.LocalProducts
import BUFM.PositiveDepth
import BUFM.JacquetExhaustion
import BUFM.DworkRoots
import Mathlib.NumberTheory.GaussSum


-- Positive.CosetNormalizer
section


/-! # Permuting local cosets by conjugations fixing the translation -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

variable {G : Type u} [Group G] [MulAction G A] [Fintype I]
    {U K L : Subgroup G} {s : G} {R : OrdinaryReps U s I}

theorem conjugated_reps (R : OrdinaryReps U s I) (f : MulAut G)
    (hs : f s = s) (hu : ∀ x : G, x ∈ U ↔ f x ∈ U) :
    ∃ (e : Equiv.Perm I) (v : I → U), ∀ i,
      f ((R.c i).val * s) = (R.c (e i)).val * s * (v i).val := by
  choose t v hv using fun i : I ↦ R.cover ⟨_,(hu _).mp (R.c i).prop⟩
  have he (i : I) : f ((R.c i).val * s) = (R.c (t i)).val * s * (v i).val := by
    rw [map_mul,hs]
    exact hv i
  have ht : Function.Injective t := by
    intro i j hij
    let b : U := (v j)⁻¹ * v i
    have hb : f.symm b.val ∈ U := (hu _).mpr (by rw [f.apply_symm_apply];exact b.prop)
    apply R.unique i j ⟨_,hb⟩
    apply f.injective
    change f _ = f (_ * f.symm b.val)
    rw [he,map_mul f ((R.c j).val * s),he,f.apply_symm_apply,hij]
    rw [show b.val = (v j).val⁻¹ * (v i).val from rfl,mul_assoc _ (v j).val,mul_inv_cancel_left]
  exact ⟨Equiv.ofBijective t ⟨ht,Finite.surjective_of_injective ht⟩,v,he⟩

variable {Δ : Type u} [CommGroup Δ] [MulAction Δ X]

def Level.Diagonal (P : Level A X) (U : Subgroup G) (s : G) (d : Δ) :=
  ∃ t ∈ U.normalizer, Commute t s ∧ ∃ δ : A → A,
    (∀ g : G, ∀ a, δ (g • a) = g • δ a) ∧ ∀ a, P.π (t⁻¹ • δ a) = d • P.π a

theorem normalized_translation (R : OrdinaryReps U s I)
    {d : Δ} (hf : P.Fixed U) (hd : P.Diagonal U s d) : (translation A R).Normalized P d := by
  obtain ⟨t,hn,hs,δ,hδ,hx⟩ := hd
  have hc : MulAut.conj t s = s := by rw [MulAut.conj_apply,hs.eq,mul_inv_cancel_right]
  obtain ⟨e,v,hv⟩ := conjugated_reps R _ hc (Subgroup.mem_normalizer_iff.mp hn)
  intro a
  refine ⟨_,hx a,e,?_⟩
  intro i
  change P.π (((R.c i).val * s)⁻¹ • t⁻¹ • δ a) =
    d • P.π (((R.c (e i)).val * s)⁻¹ • a)
  have he : ((R.c i).val * s)⁻¹ * t⁻¹ =
      t⁻¹ * ((v i).val⁻¹ * ((R.c (e i)).val * s)⁻¹) := by
    have h := hv i
    rw [MulAut.conj_apply] at h
    rw [← mul_inv_rev ((R.c (e i)).val * s) (v i).val,← h]
    group
  rw [← MulAction.mul_smul,he,MulAction.mul_smul,
      ← hδ, hx, MulAction.mul_smul,hf _ (v i)]
end Adeles


end BUFM.Control

end
end


-- Positive.DiagonalDeck
section




/-! # Diagonal units permute the positive right cosets -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000




open Matrix
variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K L : Subgroup (Matrix ι ι F)ˣ}
    {s t : (Matrix ι ι F)ˣ}

theorem DiagonalForm.pair (P : DiagonalForm s) (T : DiagonalForm t) : Commute t s := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,P.read,T.read,diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i ↦ mul_comm _ _)

theorem TriangularLevel.unitsNormalize (H : TriangularLevel O N K) (T : DiagonalForm t)
    (h : ∀ i, T.d i ∈ O ∧ (T.d i)⁻¹ ∈ O) : t ∈ N.normalizer := by
  refine Subgroup.mem_normalizer_iff.mpr fun a ↦ ⟨fun ha ↦
    H.contracts T (fun i j _ ↦ by
      rw [div_eq_mul_inv]
      exact O.mul_mem (h i).1 (h j).2) ⟨a,ha⟩,fun ha ↦ ?_⟩
  let T' : DiagonalForm t⁻¹ := ⟨fun i ↦ (T.d i)⁻¹,
    fun i ↦ inv_ne_zero (T.nonzero i),T.inverse⟩
  have hb := H.contracts T' (fun i j _ ↦ by
    change (T.d i)⁻¹ / (T.d j)⁻¹ ∈ O
    rw [div_inv_eq_mul]
    exact O.mul_mem (h i).2 (h j).1) ⟨_,ha⟩
  change t⁻¹ * (t * a * t⁻¹) * (t⁻¹)⁻¹ ∈ N at hb
  simpa only [inv_inv,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using hb

end BUFM.Control

end
end


-- Positive.OrdinaryShape
section


/-! # The local ordinary level and one-step control from its entry conditions -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000




open Matrix
variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K L : Subgroup (Matrix ι ι F)ˣ}
    {s t : (Matrix ι ι F)ˣ}

namespace Adeles
open TriangularLevel

structure OrdinaryShape (O : Subring F) (N K : Subgroup (Matrix ι ι F)ˣ)
    (π : F) (b : ℕ) (D : ι → Set F) : Prop where
  unipotent : ∀ a, a ∈ N ↔ (∀ i j, a.val i j ∈ O) ∧
    (∀ i j, j < i → a.val i j = 0) ∧ ∀ i, a.val i i = 1
  level : ∀ a, a ∈ K ↔ shape O π b D a
  diagonal : ∀ i x, x ∈ D i → x ≠ 0 ∧ x⁻¹ ∈ O

structure Strict (O : Subring F) (π : F) (s : (Matrix ι ι F)ˣ) where
  form : DiagonalForm s
  r : ι → ℕ
  mem : π ∈ O
  nz : π ≠ 0
  read : ∀ i, form.d i = π^(r i)
  gap : ∀ i j, i < j → r j + 1 ≤ r i

variable {π : F} {b l : ℕ} {D : ι → Set F}

theorem OrdinaryShape.triangular (X : OrdinaryShape O N K π b D) : TriangularLevel O N K :=
  of_shape X.unipotent X.level X.diagonal

theorem OrdinaryShape.oneStep (X : OrdinaryShape O N K π b D)
    (Y : OrdinaryShape O N L π (b+l) D) (d : Strict O π s) (hl : l ≤ 1) :
    PositiveStep N K L s :=
  TriangularLevel.step d.form d.mem d.nz d.read
    (fun i j hij ↦ le_trans (Nat.add_le_add_left hl _) (d.gap i j hij))
    X.triangular Y.triangular (fun a ↦ (X.level a).mp) (fun a ↦ (Y.level a).mpr)

theorem OrdinaryShape.same (X : OrdinaryShape O N K π b D)
    (d : Strict O π s) : PositiveStep N K K s :=
  X.oneStep (l := 0) X d (by decide)

end Adeles

end BUFM.Control

end
end


-- Positive.LowerCongruence
section


/-! # Congruences below the diagonal at arbitrary intermediate depths -/
noncomputable section
namespace BUFM.Control.TriangularLevel
open Matrix Finset Adeles
universe u v w
set_option maxHeartbeats 1200000

variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι] {O : Subring F}
    {π x y : F} {b c d : ℕ} {D : ι → Set F}
    {N K : Subgroup (Matrix ι ι F)ˣ} {A B : (Matrix ι ι F)ˣ}

theorem congruent.mul (h : congruent O π b x) (hy : y ∈ O) : congruent O π b (x*y) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u*y,O.mul_mem hu hy,mul_assoc _ _ _⟩

omit [Fintype ι] in
theorem congruent.sum (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, congruent O π b (f i)) :
    congruent O π b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,O.zero_mem,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu,he⟩ := h a (mem_insert_self _ _)
    obtain ⟨v,hv,hg⟩ := ih (fun i hi ↦ h i (mem_insert_of_mem hi))
    exact ⟨u+v,O.add_mem hu hv,by rw [sum_insert ha,he,hg,mul_add]⟩

theorem congruent.lower (h : congruent O π c x) (hp : π ∈ O) (hbc : b ≤ c) :
    congruent O π b x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hbc
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨π^d*u,O.mul_mem (O.pow_mem hp _) hu,by rw [pow_add,mul_assoc]⟩

theorem shape.lower (h : shape O π c D A) (hp : π ∈ O) (hbc : b ≤ c) :
    shape O π b D A :=
  ⟨h.1,fun i j hj ↦ (h.2.1 i j hj).lower hp hbc,h.2.2⟩

theorem lower_mul (hA : shape O π b D A) (hB : shape O π b D B) {i j : ι} (hj : j < i) :
    congruent O π b ((A*B).val i j) := by
  rw [Units.val_mul,Matrix.mul_apply]
  apply congruent.sum
  intro a _
  rcases lt_or_ge a i with hl|hr
  · exact (hA.2.1 i a hl).mul (hB.1 a j)
  rw [mul_comm]
  exact (hB.2.1 a j (hj.trans_le hr)).mul (hA.1 i a)

end BUFM.Control.TriangularLevel

end
end


-- Positive.IntermediateSubgroup
section


/-! # Subgroups at intermediate lower triangular depths -/
noncomputable section
namespace BUFM.Control.TriangularLevel
open Matrix Finset Adeles
universe u v w
set_option maxHeartbeats 1200000

variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι] {O : Subring F}
    {π x y : F} {b c d : ℕ} {D : ι → Set F}
    {N K : Subgroup (Matrix ι ι F)ˣ} {A B : (Matrix ι ι F)ˣ}

theorem lower_inverse (hA : shape O π b D A) (hB : ∀ i j, A.inv i j ∈ O)
    (hD : ∀ i x, x ∈ D i → x ≠ 0 ∧ x⁻¹ ∈ O) (i j : ι) (hj : j < i) :
    congruent O π b (A.inv i j) := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    let f := fun a ↦ A.val i a * A.inv a j
    have hsum : congruent O π b (∑ a ∈ univ.erase i, f a) := by
      apply congruent.sum
      intro a ha
      unfold f
      rcases lt_or_gt_of_ne (mem_erase.mp ha).1 with hl|hr
      · exact (hA.2.1 i a hl).mul (hB a j)
      rw [mul_comm]
      exact (ih a hr (hj.trans hr)).mul (hA.1 i a)
    have he : f i + ∑ a ∈ univ.erase i, f a = 0 := by
      rw [add_sum_erase _ _ (mem_univ i)]
      change ∑ a, A.val i a * A.inv a j = 0
      rw [← Matrix.mul_apply,A.val_inv,Matrix.one_apply_ne hj.ne']
    obtain ⟨hn,hu⟩ := hD i _ (hA.2.2 i)
    have hx : congruent O π b (f i) := by
      rw [add_eq_zero_iff_eq_neg.mp he]
      obtain ⟨z,hz,hq⟩ := hsum
      exact ⟨-z,O.neg_mem hz,by rw [hq,mul_neg]⟩
    have hy := hx.mul hu
    simpa only [f,mul_comm (A.val i i),mul_assoc,inv_mul_cancel₀ hn,mul_inv_cancel₀ hn,mul_one] using hy

def increase (X : OrdinaryShape O N K π b D) (hp : π ∈ O) (hc : b ≤ c) :
    Subgroup (Matrix ι ι F)ˣ where
  carrier := {A | shape O π c D A}
  one_mem' := by
    have h := (X.level _).mp K.one_mem
    refine ⟨h.1,fun i j hj ↦ ⟨0,O.zero_mem,?_⟩,h.2.2⟩
    rw [Units.val_one,Matrix.one_apply_ne hj.ne',mul_zero]
  mul_mem' := by
    intro A B ha hb
    have h := (X.level _).mp (K.mul_mem ((X.level _).mpr (shape.lower ha hp hc))
      ((X.level _).mpr (shape.lower hb hp hc)))
    exact ⟨h.1,fun _ _ hj ↦ lower_mul ha hb hj,h.2.2⟩
  inv_mem' := by
    intro A ha
    have h := (X.level _).mp (K.inv_mem ((X.level _).mpr (shape.lower ha hp hc)))
    exact ⟨h.1,lower_inverse ha h.1 X.diagonal,h.2.2⟩

theorem increase_shape (X : OrdinaryShape O N K π b D) (hp : π ∈ O) (hc : b ≤ c) :
    OrdinaryShape O N (increase X hp hc) π c D :=
  ⟨X.unipotent,fun _ ↦ Iff.rfl,X.diagonal⟩

end BUFM.Control.TriangularLevel

end
end


-- Positive.LowerContraction
section



/-! # Contracting the integral lower unipotent group into a prescribed principal level -/
noncomputable section
namespace BUFM.Control.Adeles.IwahoriFixed
open Matrix Module Jacquet
universe u v w
set_option maxHeartbeats 1200000

open TriangularLevel
variable {F k ι : Type u} [Field F] [Field k] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K : Subgroup (GL ι F)}
    {s : GL ι F} {π : F}

def LowerUnit (O : Subring F) (x : GL ι F) : Prop :=
  (∀ i j, x.val i j ∈ O) ∧ (∀ i j, i < j → x.val i j = 0) ∧ ∀ i, x.val i i = 1

def UpperIntegral (O : Subring F) (x : GL ι F) : Prop :=
  x.val.BlockTriangular id ∧ (∀ i, x.val i i ∈ O ∧ (x.val i i)⁻¹ ∈ O)

def NearOne (O : Subring F) (π : F) (m : ℕ) (x : GL ι F) : Prop :=
  ∀ i j, congruent O π m (x.val i j - (1 : Matrix ι ι F) i j)

theorem reverse_power (D : DiagonalForm s) (m : ℕ) (x : GL ι F) (i j : ι) :
    ((s^m)⁻¹ * x * s^m).val i j = (D.d j / D.d i)^m * x.val i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ s]
    have he : (s^m*s)⁻¹ * x * (s^m*s) = s⁻¹ * ((s^m)⁻¹ * x * s^m) * s := by
      simp only [_root_.mul_inv_rev,mul_assoc]
    rw [he,D.backward,ih,pow_succ',mul_assoc]

theorem shrink (D : Strict O π s) (m : ℕ) {x : GL ι F} (hx : LowerUnit O x) :
    NearOne O π m ((s^m)⁻¹ * x * s^m) := by
  intro i j
  rw [reverse_power D.form]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [hx.2.1 i j h,Matrix.one_apply_ne h.ne,mul_zero,sub_zero]
    exact ⟨0,O.zero_mem,(mul_zero _).symm⟩
  · rw [hx.2.2 _,Matrix.one_apply_eq,div_self (D.form.nonzero _),one_pow,mul_one,sub_self]
    exact ⟨0,O.zero_mem,(mul_zero _).symm⟩
  rw [Matrix.one_apply_ne h.ne',sub_zero,D.read,D.read,ratio D.nz (by have := D.gap _ _ h; omega),
    ← pow_mul]
  have he : m ≤ (D.r j - D.r i)*m :=
    Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (D.gap _ _ h))
  refine ⟨_,O.mul_mem (O.pow_mem D.mem ((D.r j - D.r i)*m - m)) (hx.1 i j),?_⟩
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le he]

end BUFM.Control.Adeles.IwahoriFixed

end
end


-- Positive.IwahoriFactor
section


/-! # Separating the diagonal units in upper-lower factorization -/
noncomputable section
namespace BUFM.Control.Adeles.IwahoriFixed
open Matrix Module Jacquet
universe u v w
set_option maxHeartbeats 1200000

open TriangularLevel
variable {F k ι : Type u} [Field F] [Field k] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K : Subgroup (GL ι F)}
    {s : GL ι F} {π : F}


def units (a : ι → F) (ha : ∀ i, a i ≠ 0) : GL ι F where
  val := diagonal a
  inv := diagonal fun i ↦ (a i)⁻¹
  val_inv := by rw [diagonal_mul_diagonal];simp [ha]
  inv_val := by rw [diagonal_mul_diagonal];simp [ha]

theorem split (X : TriangularLevel O N K) (a : K) :
    ∃ b x : GL ι F, a.val = b*x ∧ UpperIntegral O b ∧ LowerUnit O x := by
  obtain ⟨n,t,he,ht⟩ := X.factorization a
  let d := units (fun i ↦ t.val.val i i) (fun i ↦ (X.pivots t t.prop i).1)
  obtain ⟨_,hn,hn'⟩ := (X.upper n).mp n.prop
  have hv (i j : ι) : (n.val * d).val i j = n.val.val i j * t.val.val j j := by
    rw [Units.val_mul,show d.val = diagonal (fun i ↦ t.val.val i i) from rfl,mul_diagonal]
  have hw (i j : ι) :
      (d⁻¹ * t.val).val i j = (t.val.val i i)⁻¹ * t.val.val i j := by
    rw [Units.val_mul,show d⁻¹.val = diagonal (fun i ↦ (t.val.val i i)⁻¹) from rfl,diagonal_mul]
  refine ⟨n.val * d,d⁻¹ * t.val,by rw [he,mul_assoc,mul_inv_cancel_left],
    ⟨?_,?_⟩,?_,?_,?_⟩
  · intro i j h
    rw [hv,hn i j h,zero_mul]
  · intro i
    rw [hv,hn',one_mul]
    exact ⟨X.entries t t.prop _ _,(X.pivots t t.prop i).2⟩
  · intro i j
    rw [hw]
    exact O.mul_mem (X.pivots t t.prop i).2 (X.entries t t.prop _ _)
  · intro i j h
    rw [hw,ht i j h,mul_zero]
  intro i
  rw [hw,inv_mul_cancel₀ (X.pivots t t.prop i).1]

end BUFM.Control.Adeles.IwahoriFixed

end
end


-- Positive.FermatCoordinates
section


/-! # The coordinate list for the odd-dimensional Fermat summand -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

def removed (s : ι → ZMod m) : ι → ZMod m := fun i ↦ -s i
abbrev Slots (s : ι → ZMod m) := ι ⊕ {z : ZMod m // z ∉ Set.range (removed s)}
def exponentAt (s : ι → ZMod m) : Slots s → ZMod m := Sum.elim (fun _ ↦ 0) Subtype.val

omit [NeZero m] [Fintype ι] in
theorem remove_inj (hs : Function.Injective s) : Function.Injective (removed s) :=
  fun _ _ h ↦ hs (neg_injective h)

theorem slot_count (hs : Function.Injective s) : Fintype.card (Slots s) = m := by
  have hr : Fintype.card ι = Fintype.card {x // x ∈ Set.range (removed s)} :=
    Fintype.card_congr (Equiv.ofInjective _ (remove_inj hs))
  have hl := Fintype.card_le_of_injective s hs
  rw [ZMod.card] at hl
  unfold Slots
  rw [Fintype.card_sum,Fintype.card_subtype_compl (fun z ↦ z ∈ Set.range (removed s)),
    ZMod.card,← hr]
  omega

@[to_additive]
theorem prod_slots {M : Type v} [CommMonoid M] (hs : Function.Injective s)
    (f : ZMod m → M) :
    (∏ x : Slots s, f (exponentAt s x)) * (∏ i, f (-s i)) =
      f 0 ^ Fintype.card ι * ∏ z, f z := by
  let e := Equiv.ofInjective _ (remove_inj hs)
  have hh : (∏ i, f (-s i)) = ∏ z : {x // x ∈ Set.range (removed s)}, f z :=
    Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [Fintype.prod_sum_type]
  simp only [exponentAt,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ]
  rw [mul_assoc,hh,mul_comm _ (∏ z : {x // x ∈ Set.range (removed s)}, f z)]
  have he := Fintype.prod_subtype_mul_prod_subtype (fun z ↦ z ∈ Set.range (removed s)) f
  rw [Subsingleton.elim (Subtype.fintype (fun z ↦ z ∈ Set.range (removed s)))
    (Set.fintypeRange (removed s))] at he
  rw [he]

end BUFM.Dwork.Fermat

end
end


-- Positive.SurvivingLines
section


/-! # The primitive Fermat lines and the diagonal character -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

omit [NeZero m] [Fintype ι] in
theorem surviving_iff (s : ι → ZMod m) (hn : ∀ i, s i ≠ 0) (b : ZMod m) :
    (∀ x, exponentAt s x + b ≠ 0) ↔ b ∈ Set.range s := by
  constructor
  · intro h
    by_contra he
    have h' : -b ∉ Set.range (removed s) := by
      rintro ⟨i,hi⟩
      exact he ⟨i,neg_injective hi⟩
    exact h (.inr ⟨-b,h'⟩) (neg_add_cancel b)
  rintro ⟨i,rfl⟩ (j|⟨z,hz⟩) h
  · exact hn i ((zero_add _).symm.trans h)
  have he : z = -s i := eq_neg_of_add_eq_zero_left h
  exact hz ⟨i,he.symm⟩

theorem sum_mod_zero (ho : Odd m) : (∑ z : ZMod m, z) = 0 := by
  have hh : ∑ z : ZMod m, -z = ∑ z : ZMod m, z := Equiv.sum_comp (Equiv.neg (ZMod m)) id
  rw [Finset.sum_neg_distrib] at hh
  have he : (two ho).val * (∑ z : ZMod m, z) = 0 := by
    rw [two_val,two_mul,← neg_eq_iff_add_eq_zero]
    exact hh
  exact (two ho).isUnit.mul_right_eq_zero.mp he

theorem character_sum (hs : Function.Injective s) (ho : Odd m) (h : ∑ i, s i = 0)
    (b : ZMod m) : ∑ x, (exponentAt s x + b) = 0 := by
  have he := sum_slots hs id
  simp only [id_eq,nsmul_zero,zero_add,sum_neg_distrib,h,neg_zero,add_zero,sum_mod_zero ho] at he
  rw [sum_add_distrib,he,zero_add,sum_const,card_univ,slot_count hs,nsmul_eq_mul,
    CharP.cast_eq_zero _ m,zero_mul]

end BUFM.Dwork.Fermat

end
end


-- Positive.FermatProducts
section


/-! # Cancellation of the deleted characters in the product over Fermat lines -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {A : Type v} [CommMonoid A] {g : ZMod m → A} {Q : A}

def allLines (s : ι → ZMod m) (g : ZMod m → A) :=
  ∏ i, ∏ x : Slots s, g (exponentAt s x + s i)

def cross (s : ι → ZMod m) (g : ZMod m → A) :=
  ∏ i, ∏ j, g (s i - s j)

theorem line_product (hs : Function.Injective s) (g : ZMod m → A) :
    allLines s g * cross s g =
      ((∏ i, g (s i)) * ∏ z, g z) ^ Fintype.card ι := by
  rw [allLines,cross,mul_pow,← prod_pow,← card_univ,← prod_const,← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have h := prod_slots hs (fun x ↦ g (x + s i))
  have he : (∏ z, g (z + s i)) = ∏ z, g z := Equiv.prod_comp (Equiv.addRight (s i)) g
  rw [he,zero_add] at h
  simpa only [sub_eq_add_neg,add_comm,card_univ] using h

theorem puncture {I : Type u} [Fintype I] (i : I) (f : I → A)
    (hi : f i = 1) (h : ∀ j, j ≠ i → f j = Q) :
    (∏ j, f j) = Q^(Fintype.card I - 1) := by
  rw [← prod_erase_mul univ f (mem_univ i),hi,mul_one]
  rw [prod_congr (s₂ := univ.erase i) (g := fun _ ↦ Q) rfl
    (fun j hj ↦ h _ (mem_erase.mp hj).1),prod_const,card_erase_of_mem (mem_univ _),card_univ]

end BUFM.Dwork.Fermat

end
end


-- Positive.OppositeGauss
section


/-! # Products over opposite exponents without a choice of square root -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {A : Type v} [CommMonoid A] {g : ZMod m → A} {Q : A}

theorem full_square (h₀ : g 0 = 1) (hp : ∀ z, z ≠ 0 → g z * g (-z) = Q) :
    (∏ z, g z)^2 = Q^(m-1) := by
  have he : (∏ z, g (-z)) = ∏ z, g z := Equiv.prod_comp (Equiv.neg _) g
  calc
    _ = (∏ z, g z) * ∏ z, g (-z) := by rw [he,pow_two]
    _ = _ := by
      rw [← prod_mul_distrib, puncture (0 : ZMod m) _ (by simp [h₀]) hp,ZMod.card]

omit [NeZero m] in
theorem cross_square (hs : Function.Injective s) (h₀ : g 0 = 1)
    (hp : ∀ z, z ≠ 0 → g z * g (-z) = Q) :
    (cross s g)^2 = (Q^(Fintype.card ι-1))^Fintype.card ι := by
  have he : (∏ i, ∏ j, g (s j - s i)) = cross s g := Finset.prod_comm
  rw [pow_two,← he]
  conv_lhs => lhs; rw [he,cross]
  rw [← prod_mul_distrib]
  have h (i : ι) : (∏ j, g (s i - s j)) * (∏ j, g (s j - s i)) = Q^(Fintype.card ι-1) := by
    rw [← prod_mul_distrib]
    apply puncture i
    · simp [h₀]
    intro j hj
    rw [← neg_sub (s i),hp _ (sub_ne_zero.mpr (hs.ne hj.symm))]
  simpa only [prod_const,card_univ] using prod_congr (s₁ := univ) rfl (fun i _ ↦ h i)

end BUFM.Dwork.Fermat

end
end


-- Positive.DetSquare
section


/-! # Descent of the determinant as an odd power -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {A : Type v} [CommMonoid A] {g : ZMod m → A} {Q : A}

theorem square_identity (hs : Function.Injective s) (h₀ : g 0 = 1)
    (hp : ∀ z, z ≠ 0 → g z * g (-z) = Q) {d : A}
    (hd : d * Q^Fintype.card ι = allLines s g) :
    d^2 * (Q^2 * Q^(Fintype.card ι-1))^Fintype.card ι =
      ((∏ i, g (s i))^2 * Q^(m-1))^Fintype.card ι := by
  have he := congrArg (· ^ 2) (line_product hs g)
  dsimp only at he
  rw [← hd,mul_pow,mul_pow,cross_square hs h₀ hp,pow_right_comm Q,
    pow_right_comm ((∏ i, g (s i)) * ∏ z, g z),mul_pow _ _ 2,full_square h₀ hp] at he
  rw [mul_pow,← mul_assoc,he]

theorem odd_power_criterion {k : Type u} [Field k] {d c : k} {n : ℕ}
    (hn : Odd n) (hd : d ≠ 0) (h : d^2 = c^n) : ∃ z : k, z^n = d := by
  obtain ⟨r,rfl⟩ := hn
  refine ⟨d/c^r,?_⟩
  rw [div_pow,pow_right_comm c,← h,pow_succ,pow_mul,mul_comm, mul_div_cancel_right₀]
  exact pow_ne_zero _ (pow_ne_zero _ hd)

end BUFM.Dwork.Fermat

end
end


-- Positive.DeterminantPower
section


/-! # Extracting a root in the local coefficient field -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {k L : Type v} [Field k] [Field L] {g : ZMod m → L}
    {Q d c : k}

theorem determinant_power (hs : Function.Injective s) (hn : Odd (Fintype.card ι))
    (a : k →+* L) (h₀ : g 0 = 1) (hp : ∀ z, z ≠ 0 → g z * g (-z) = a Q)
    (hQ : Q ≠ 0) (hd : d ≠ 0)
    (ht : a d * a Q ^ Fintype.card ι = allLines s g)
    (hc : a c = ∏ i, g (s i)) :
    ∃ z : k, z^Fintype.card ι = d := by
  have he : d^2 * (Q^2 * Q^(Fintype.card ι-1))^Fintype.card ι =
      (c^2 * Q^(m-1))^Fintype.card ι := by
    apply a.injective
    simp only [map_pow,map_mul,hc]
    exact square_identity hs h₀ hp ht
  apply odd_power_criterion (c := (c^2 * Q^(m-1)) / (Q^2 * Q^(Fintype.card ι-1))) hn hd
  rw [div_pow,eq_div_iff (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hQ))),he]

theorem det_root_unit {z : k} {n : ℕ} (h : ∃ x : k, x^n = z) (hz : z ≠ 0) (hn : 0 < n) :
    ∃ x : kˣ, x.val^n = z := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨Units.mk0 x (fun he ↦ hz (by rw [he,zero_pow hn.ne'])),rfl⟩

end BUFM.Dwork.Fermat

end
end


-- Positive.GaussOpposites
section



/-! # Products of Gauss sums for inverse characters of odd order -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

def gauss (χ : AddChar (ZMod m) (MulChar F L)) (ψ : AddChar F L) (x : ZMod m) :=
  if x = 0 then (1 : L) else -gaussSum (χ x) ψ

omit [Fintype F] [NeZero m] in
theorem at_minus (ho : Odd m) (χ : AddChar (ZMod m) (MulChar F L)) (z : ZMod m) :
    χ z (-1) = 1 := by
  let y := (two ho).inv * z
  have he : z = y + y := by
    rw [← two_mul,← two_val ho]
    unfold y
    rw [← mul_assoc,(two ho).val_inv,one_mul]
  rw [he,χ.map_add_eq_mul,MulChar.mul_apply,← map_mul,neg_mul_neg,one_mul,map_one]

omit [Fintype F] [NeZero m] in
theorem character_nontrivial (hc : Function.Injective χ) {x : ZMod m} (hx : x ≠ 0) :
    χ x ≠ 1 := fun he ↦ hx (hc (he.trans χ.map_zero_eq_one.symm))

omit [NeZero m] in
theorem opposite (hc : Function.Injective χ) (ho : Odd m) (hψ : ψ.IsPrimitive)
    (z : ZMod m) (hz : z ≠ 0) : gauss χ ψ z * gauss χ ψ (-z) = Fintype.card F := by
  have h := gaussSum_mul_gaussSum_eq_card (character_nontrivial hc hz) hψ
  have ht := gaussSum_mulShift (χ z)⁻¹ ψ (-1)
  rw [Units.val_neg,Units.val_one,← χ.map_neg_eq_inv,at_minus ho,one_mul,← ψ.inv_mulShift] at ht
  simp only [gauss,if_neg hz,if_neg (neg_ne_zero.mpr hz),neg_mul_neg]
  rw [← ht,χ.map_neg_eq_inv]
  exact h

end BUFM.Dwork.Fermat

end
end


-- Positive.ProductFourier
section


/-! # Expansion of the product over the additive frequencies -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

theorem sum_to_prod {M A : Type*} [AddCommMonoid M] [CommMonoid A]
    (f : AddChar M A) (x : ι → M) : f (∑ i, x i) = ∏ i, f (x i) := by
  suffices ∀ I : Finset ι, f (∑ i ∈ I, x i) = ∏ i ∈ I, f (x i) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,f.map_zero_eq_one]
  | @insert i I hi ih => rw [sum_insert hi,prod_insert hi,f.map_add_eq_mul,ih]

def jacobi (X : ι → MulChar F L) :=
  ∑ x : ι → F, if ∑ i, x i = 0 then ∏ i, X i (x i) else 0

theorem fourier_line (X : ι → MulChar F L) (ψ : AddChar F L) (a : F) :
    (∏ i, gaussSum (X i) (ψ.mulShift a)) =
      ∑ x : ι → F, (∏ i, X i (x i)) * ψ (a * ∑ i, x i) := by
  unfold gaussSum
  rw [Fintype.prod_sum (κ := fun _ ↦ F)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_mul_distrib,Finset.mul_sum,sum_to_prod]
  rfl

theorem fourier_sum (X : ι → MulChar F L) (hψ : ψ.IsPrimitive) :
    (∑ a, ∏ i, gaussSum (X i) (ψ.mulShift a)) = Fintype.card F * jacobi X := by
  simp_rw [fourier_line]
  rw [sum_comm,jacobi,Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum,AddChar.sum_mulShift _ hψ]
  split <;> simp [mul_comm]

end BUFM.Dwork.Fermat

end
end


-- Positive.ConstantFrequency
section


/-! # Independence of the nonzero additive frequency -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

omit [Fintype F] [NeZero m] in
theorem eval_product (X : ι → MulChar F L) (a : Fˣ) :
    (∏ i, X i) a = ∏ i, X i a := by
  suffices ∀ I : Finset ι, (∏ i ∈ I, X i) a = ∏ i ∈ I, X i a from this _
  intro I
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,MulChar.one_apply_coe]
  | @insert i I hi ih => rw [prod_insert hi,prod_insert hi,MulChar.mul_apply,ih]

omit [NeZero m] in
theorem same_frequency (χ : AddChar (ZMod m) (MulChar F L)) (hs : ∑ i, s i = 0)
    (ψ : AddChar F L) {a : F} (ha : a ≠ 0) :
    (∏ i, gaussSum (χ (s i)) (ψ.mulShift a)) = ∏ i, gaussSum (χ (s i)) ψ := by
  let u := Units.mk0 a ha
  have he : ∏ i, χ (s i) u = 1 := by
    rw [← eval_product (fun i ↦ χ (s i)),← sum_to_prod,hs,χ.map_zero_eq_one,MulChar.one_apply_coe]
  have hh := prod_congr (s₁ := univ) rfl (fun i _ ↦ gaussSum_mulShift (χ (s i)) ψ u)
  rw [prod_mul_distrib,he,one_mul] at hh
  exact hh

omit [NeZero m] in
theorem zero_frequency [Nonempty ι] (hc : Function.Injective χ) (hn : ∀ i, s i ≠ 0)
    (ψ : AddChar F L) :
    (∏ i, gaussSum (χ (s i)) (ψ.mulShift 0)) = 0 := by
  let i := Classical.arbitrary ι
  apply Finset.prod_eq_zero (mem_univ i)
  rw [AddChar.mulShift_zero]
  simpa [gaussSum] using MulChar.sum_eq_zero_of_ne_one (character_nontrivial hc (hn i))

end BUFM.Dwork.Fermat

end
end
