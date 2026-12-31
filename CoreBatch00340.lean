import CoreBatch00331
import CoreBatch00332
import BUFM.TraceCone
import BUFM.ContinuousDifferential
import BUFM.OrbitTypes
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Fixed


-- Positive.ContinuousSecondClasses
section



/-! # Continuous second cohomology as a subgroup of cochains modulo boundaries -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

def ZTwo (A : Action G M) : AddSubgroup (G → G → M) where
  carrier := {a | LC₂ a ∧ a ∈ AtReal.second A}
  zero_mem' := ⟨IsLocallyConstant.const _,(AtReal.second A).zero_mem⟩
  add_mem' hx hy := ⟨hx.1.add hy.1,(AtReal.second A).add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨hx.1.neg,(AtReal.second A).neg_mem hx.2⟩

abbrev HTwo (A : Action G M) : Type u := ↥(coho (twoBoundaries A) (ZTwo A))
abbrev qTwo (A : Action G M) := cl (twoBoundaries A) (ZTwo A)
abbrev LTwo (A : Action G M) (S : Places G V) := ∀ v, HTwo (A.comp (S.i v))
abbrev LZTwo (A : Action G M) (S : Places G V) := ∀ v, ↥(ZTwo (A.comp (S.i v)))

theorem two_order (A : Action G M) : Nat.card (HTwo A) = h₂ A := by
  have e : (coho (twoBoundaries A) (ZTwo A) : Set _) =
      (QuotientAddGroup.mk' (twoBoundaries A)) ''
      {b | LC₂ b ∧ ∀ g h k, d₂ A b g h k = 0} := by
    ext v
    exact ⟨fun ⟨a,ha⟩ ↦ ⟨a.val,a.property,ha⟩,fun ⟨a,ha,hb⟩ ↦ ⟨⟨a,ha⟩,hb⟩⟩
  rw [h₂,← e]
  rfl

theorem ltwo_order [Fintype V] (A : Action G M) (S : Places G V) :
    Nat.card (LTwo A S) = H₂ A S := by
  simp only [LTwo,Nat.card_pi,two_order,H₂]

def localTwo (A : Action G M) (S : Places G V) : LZTwo A S →+ LTwo A S where
  toFun z v := qTwo _ (z v)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem localTwo_onto (A : Action G M) (S : Places G V) :
    Function.Surjective (localTwo A S) := by
  intro z
  choose y hy using fun v ↦ onto _ _ (z v)
  exact ⟨y,funext hy⟩

end BUFM.CompactSupport.Segment

end
end


-- Positive.ForgetCompactSupport
section



/-! # The natural map from compactly supported to ordinary second cohomology -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

def globalPart (A : Action G M) (S : Places G V) : compactCycles A S →+ ZTwo A where
  toFun x := ⟨x.val.1, x.property.global_lc,x.property.closed⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem globalPart_vanish (u : compactCycles A S) (h : qc A S u = 0) :
    qTwo A (globalPart A S u) = 0 := by
  obtain ⟨f,hf,x,he⟩ := (zero_iff u).mp h
  exact (zero_iff _).mpr ⟨f,hf,congrArg Prod.fst he⟩

def toOrdinary (A : Action G M) (S : Places G V) : HcTwo A S →+ HTwo A :=
  descent (qc A S) (onto _ _) ((qTwo A).comp (globalPart A S)) globalPart_vanish

theorem toOrdinary_apply (u : compactCycles A S) :
    toOrdinary A S (qc A S u) = qTwo A (globalPart A S u) := descent_apply _ _ _ _ _

end BUFM.CompactSupport.Segment

end
end


-- Positive.CompactThirdClasses
section


/-! # The image of the shifted differential and compactly supported third classes -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

def thirdBounds (A : Action G M) (S : Places G V) : AddSubgroup (Third S M) where
  carrier := {t | ∃ f, LC₂ f ∧ ∃ z : LocalOne S M, (∀ i, IsLocallyConstant (z i)) ∧
    t = dCompact A S f z}
  zero_mem' := by
    refine ⟨0,IsLocallyConstant.const _,0,fun _ ↦ IsLocallyConstant.const _,Prod.ext ?_ ?_⟩
    · funext g h k
      simp [dCompact,d₂]
    funext v g h
    simp [dCompact,d₁]
  add_mem' := by
    rintro x y ⟨f,hf,z,hz,rfl⟩ ⟨g,hg,w,hw,rfl⟩
    refine ⟨f+g,hf.add hg,z+w,fun i ↦ (hz i).add (hw i),Prod.ext ?_ ?_⟩
    · funext a b c
      simp only [Prod.fst_add,dCompact,d₂,Pi.add_apply,map_add]
      abel
    funext v a b
    simp only [Prod.snd_add,dCompact,d₁,Pi.add_apply,map_add]
    abel
  neg_mem' := by
    rintro x ⟨f,hf,z,hz,rfl⟩
    refine ⟨-f,hf.neg,-z,fun i ↦ (hz i).neg,Prod.ext ?_ ?_⟩
    · funext a b c
      simp only [Prod.fst_neg,dCompact,d₂,Pi.neg_apply,map_neg]
      abel
    funext v a b
    simp only [Prod.snd_neg,dCompact,d₁,Pi.neg_apply,map_neg]
    abel

abbrev HCThree (A : Action G M) (S : Places G V) : Type u :=
  ↥(coho (thirdBounds A S) (thirdCycles A S))
abbrev qThree (A : Action G M) (S : Places G V) :=
  cl (thirdBounds A S) (thirdCycles A S)

end BUFM.CompactSupport.Segment

end
end


-- Positive.SecondLocalization
section


/-! # Restriction of continuous two-cochains and the second localization map -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

def resTwo (A : Action G M) (S : Places G V) : ZTwo A →+ LZTwo A S where
  toFun z v := ⟨fun g k ↦ z.val (S.i v g) (S.i v k),
    z.property.1.comp_continuous (((S.cont v).comp continuous_fst).prodMk
      ((S.cont v).comp continuous_snd)),by
        intro g h k
        simpa only [d₂,map_mul (S.i v),MonoidHom.comp_apply] using
          z.property.2 (S.i v g) (S.i v h) (S.i v k)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem resTwo_vanish (z : ZTwo A) (h : qTwo A z = 0) :
    localTwo A S (resTwo A S z) = 0 := by
  obtain ⟨f,hf,he⟩ := (zero_iff z).mp h
  funext v
  apply (zero_iff (B := twoBoundaries (A.comp (S.i v))) (resTwo A S z v)).mpr
  refine ⟨f ∘ S.i v,hf.comp_continuous (S.cont v),?_⟩
  funext g k
  change z.val (S.i v g) (S.i v k) = _
  simp only [he,d₁,Function.comp_apply,map_mul,MonoidHom.comp_apply]

def locTwo (A : Action G M) (S : Places G V) : HTwo A →+ LTwo A S :=
  descent (qTwo A) (onto _ _) ((localTwo A S).comp (resTwo A S)) resTwo_vanish

theorem locTwo_apply (z : ZTwo A) :
    locTwo A S (qTwo A z) = localTwo A S (resTwo A S z) := descent_apply _ _ _ _ _

end BUFM.CompactSupport.Segment

end
end


-- Positive.BrauerCochains
section



/-! # Cochains in the multiplicative group of the algebraic closure -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {D : Type u} [Group D] [TopologicalSpace D] {n : ℕ} [NeZero n]
    {l : D →* GK K} {χ : D → ZMod n} {β ξ : AlgebraicClosure K}
open CompactSupport.Segment

abbrev Scalars (K : Type u) [Field K] := Additive (AlgebraicClosure K)ˣ
def valSc (x : Scalars K) : AlgebraicClosure K := (Additive.toMul x).val

theorem sc_injective : Function.Injective (valSc (K := K)) :=
  fun _ _ e ↦ Additive.toMul.injective (Units.ext e)

def algebraic (l : D →* GK K) : Action D (Scalars K) where
  toFun g := MonoidHom.toAdditive
    (Units.map (actOn (l g)).toAlgHom.toRingHom.toMonoidHom)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    rw [map_mul]
    rfl

omit [TopologicalSpace D] in
theorem scalar_action (g : D) (x : Scalars K) :
    valSc (algebraic l g x) = actOn (l g) (valSc x) := rfl

theorem valSc_add (x y : Scalars K) : valSc (x+y) = valSc x * valSc y := rfl
theorem valSc_sub (x y : Scalars K) : valSc (x-y) = valSc x / valSc y := by
  rw [valSc,toMul_sub,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val]
  exact (div_eq_mul_inv _ _).symm

omit [Group D] in
theorem sc_lc {f : D → Scalars K} (h : IsLocallyConstant (valSc ∘ f)) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open] at h ⊢
  intro g
  obtain ⟨U,hU,hg,he⟩ := h g
  exact ⟨U,hU,hg,fun x hx ↦ sc_injective (he x hx)⟩

end BUFM.Primes.NormSymbol

end
end


-- Positive.CompactConnectingTwo
section



/-! # The local-to-compact homomorphism from degree two to degree three -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

def includeTwo (A : Action G M) (S : Places G V) : LZTwo A S →+ thirdCycles A S where
  toFun z := ⟨(0,fun v ↦ (z v).val),IsLocallyConstant.const _,fun v ↦ (z v).property.1,
    fun _ _ _ _ ↦ by simp [d₃],fun v ↦ (z v).property.2⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero _).symm rfl)

theorem includeTwo_vanish (z : LZTwo A S) (h : localTwo A S z = 0) :
    qThree A S (includeTwo A S z) = 0 := by
  have hn (v : V) : ∃ f, IsLocallyConstant f ∧ (z v).val = d₁ (A.comp (S.i v)) f :=
    (zero_iff (B := twoBoundaries (A.comp (S.i v))) (z v)).mp (congrFun h v)
  choose f hf he using hn
  rw [qThree,zero_iff]
  refine ⟨0,IsLocallyConstant.const _, -f,fun v ↦ (hf v).neg,Prod.ext ?_ ?_⟩
  · funext g h k
    exact (by simp [d₂] : (0 : M) = d₂ A 0 g h k)
  funext v g k
  change (z v).val g k = 0 - d₁ (A.comp (S.i v)) (-f v) g k
  simp only [he,d₁,Pi.neg_apply,map_neg]
  abel

def connectTwo (A : Action G M) (S : Places G V) : LTwo A S →+ HCThree A S :=
  descent (localTwo A S) (localTwo_onto A S)
    ((qThree A S).comp (includeTwo A S)) includeTwo_vanish

theorem connectTwo_apply (z : LZTwo A S) :
    connectTwo A S (localTwo A S z) = qThree A S (includeTwo A S z) :=
  descent_apply _ _ _ _ _

end BUFM.CompactSupport.Segment

end
end


-- Positive.CupCharacterOnClasses
section



/-! # The cup character on compactly supported degree two -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000
variable [IsTopologicalGroup G] {t : ClassTrace D S}
    {tr : Trace (W := W) S} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

def rawCup (tr : Trace (W := W) S) (y : cocycles (dual A D)) :
    compactCycles A S →+ Circle where
  toFun x := pairing A D S tr x.val y.val
  map_add' x z := pairing_add_left tr x.val z.val y.val
  map_zero' := by
    have h := pairing_add_left (A := A) (D := D) tr 0 0 y.val
    rw [zero_add] at h
    exact add_eq_left.mp h.symm

theorem cup_zero (ht : KillsBounds D S tr) (ha : IsLocallyConstant A)
    (hd : IsLocallyConstant D) (y : cocycles (dual A D))
    (x : compactCycles A S) (hx : qc A S x = 0) : rawCup tr y x = 0 :=
  ht.left ha hd y.property ((zero_iff _).mp hx)

def cupCharacter (ht : KillsBounds D S tr) (ha : IsLocallyConstant A)
    (hd : IsLocallyConstant D) (y : cocycles (dual A D)) : HcTwo A S →+ Circle :=
  (qc A S).liftOfSurjective (onto _ _) ⟨rawCup tr y, fun x h ↦ cup_zero ht ha hd y x h⟩

theorem cupCharacter_apply (ht : KillsBounds D S tr) (y : cocycles (dual A D))
    (x : compactCycles A S) :
    cupCharacter ht ha hd y (qc A S x) = pairing A D S tr x.val y.val :=
  by simp [cupCharacter,qc,rawCup]

end BUFM.CompactSupport.Segment

end
end


-- Positive.ExactAtLocalTwo
section


/-! # Exactness at the product of the local second cohomology groups -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

theorem local_two_exact (A : Action G M) (S : Places G V) :
    (connectTwo A S).ker = (locTwo A S).range := by
  ext z
  obtain ⟨y,rfl⟩ := localTwo_onto A S z
  rw [AddMonoidHom.mem_ker,connectTwo_apply,qThree,zero_iff]
  constructor
  · rintro ⟨f,hf,x,hx,he⟩
    let u : ZTwo A := ⟨f,hf,fun g h k ↦
      congrFun (congrFun (congrFun (congrArg Prod.fst he.symm) g) h) k⟩
    refine ⟨qTwo A u,?_⟩
    rw [locTwo_apply]
    funext v
    apply (same_iff (B := twoBoundaries (A.comp (S.i v))) (resTwo A S u v) (y v)).mpr
    refine ⟨x v,hx v,?_⟩
    funext g k
    have hu : (y v).val g k = f (S.i v g) (S.i v k) - d₁ (A.comp (S.i v)) (x v) g k :=
      congrFun (congrFun (congrFun (congrArg Prod.snd he) v) g) k
    change f (S.i v g) (S.i v k) - (y v).val g k = _
    rw [hu,sub_sub_cancel]
  · rintro ⟨w,hw⟩
    obtain ⟨u,rfl⟩ := onto _ _ w
    rw [← zero_iff,← show connectTwo A S (localTwo A S y) = _ from connectTwo_apply y,
      ← hw,locTwo_apply,connectTwo_apply,qThree,zero_iff]
    refine ⟨u.val,u.property.1,0,fun _ ↦ IsLocallyConstant.const _,Prod.ext ?_ ?_⟩
    · funext g h k
      exact (u.property.2 g h k).symm
    funext v g k
    change u.val (S.i v g) (S.i v k) = _ - d₁ (A.comp (S.i v)) 0 g k
    simp [d₁]

end BUFM.CompactSupport.Segment

end
end


-- Positive.DegreeZeroEvaluation
section


/-! # Evaluation of compact degree-three cocycles by an invariant Tate functional -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

omit [TopologicalSpace G] in
theorem inv_equivariant (x : invariants (dual A D)) :
    ∀ g m, x.val (A g m) = D g (x.val m) := by
  intro g m
  have h := dual_eval A D g x.val m
  rw [(mem_invariants _).mp x.property] at h
  exact h

def pushThree (x : M →+ W) (a : Third S M) : Third S W :=
  (fun g h k ↦ x (a.1 g h k),fun v g h ↦ x (a.2 v g h))

theorem pushThree_cycle (x : invariants (dual A D)) {a : Third S M} (ha : ThirdCycle A S a) :
    ThirdCycle D S (pushThree x.val a) := by
  refine ⟨ha.global_lc.comp x.val,fun v ↦ (ha.local_lc v).comp x.val,?_,?_⟩
  · intro g h k l
    simpa only [pushThree,d₃,map_add,map_sub,inv_equivariant x,map_zero] using
      congrArg x.val (ha.closed g h k l)
  intro v g h k
  simpa only [pushThree,d₂,map_add,map_sub,MonoidHom.comp_apply,inv_equivariant x] using
    congrArg x.val (ha.compatible v g h k)

theorem pushThree_boundary (x : invariants (dual A D)) (f : G → G → M) (z : LocalOne S M) :
    pushThree x.val (dCompact A S f z) =
      dCompact D S (fun g h ↦ x.val (f g h)) (fun v g ↦ x.val (z v g)) := by
  apply Prod.ext
  · funext g h k
    simp only [pushThree,dCompact,d₂,map_add,map_sub,inv_equivariant x]
  funext v g h
  simp only [pushThree,dCompact,d₁,map_add,map_sub,MonoidHom.comp_apply,inv_equivariant x]

end BUFM.CompactSupport.Segment

end
end


-- Positive.TateThirdLocalization
section



/-! # Surjectivity at the right end from Tate's high-degree localization theorem -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

def DegreeThreeInjective (A : Action G M) (S : Places G V) : Prop :=
  ∀ a, LC₃ a → (∀ g h k l, d₃ A a g h k l = 0) →
    (∀ v, ∃ b, LC₂ b ∧ ∀ g h k, d₂ (A.comp (S.i v)) b g h k =
      a (S.i v g) (S.i v h) (S.i v k)) → ∃ f, LC₂ f ∧ d₂ A f = a

theorem last_surjective [IsTopologicalGroup G] (ha : IsLocallyConstant A)
    (hi : DegreeThreeInjective A S) : Function.Surjective (connectTwo A S) := by
  intro a
  obtain ⟨t,rfl⟩ := onto _ _ a
  obtain ⟨f,hf,he⟩ := hi t.val.1 t.property.global_lc t.property.closed
    (fun v ↦ ⟨t.val.2 v,t.property.local_lc v,t.property.compatible v⟩)
  let b : thirdCycles A S :=
    ⟨dCompact A S f 0,compact_third ha hf (fun _ ↦ IsLocallyConstant.const _)⟩
  have hz : (t-b).val.1 = 0 := sub_eq_zero.mpr he.symm
  let z : LZTwo A S := fun v ↦ ⟨(t-b).val.2 v,(t-b).property.local_lc v,fun g h k ↦
    ((t-b).property.compatible v g h k).trans (by rw [hz]; rfl)⟩
  have h : includeTwo A S z = t-b := Subtype.ext (Prod.ext hz.symm rfl)
  have hb : qThree A S b = 0 := (zero_iff _).mpr
    ⟨f,hf,0,fun _ ↦ IsLocallyConstant.const _,rfl⟩
  exact ⟨localTwo A S z,by rw [connectTwo_apply,h,map_sub,hb,sub_zero]⟩

end BUFM.CompactSupport.Segment

end
end


-- Positive.CocycleFixingField
section




/-! # The fixed field of the open stabilizer of a continuous multiplicative cocycle -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport CompactSupport.Segment Reduction IntermediateField
variable {D K : Type u} [Group D] [TopologicalSpace D] [Field K] [CharZero K]
    {l : D →* GK K} {z : D → Scalars K}
set_option synthInstance.maxHeartbeats 100000

def stabilizer (hz : Z₁ (algebraic l) z) : Subgroup D where
  carrier := {g | z g = 0}
  one_mem' := hz.unit
  mul_mem' := fun {x y} hx hy ↦ by
    change z (x*y) = 0
    rw [hz.rule,show z x = 0 from hx,show z y = 0 from hy,map_zero,zero_add]
  inv_mem' := fun {x} hx ↦ by
    have e := hz.rule x⁻¹ x
    rw [inv_mul_cancel,hz.unit,show z x = 0 from hx,map_zero,add_zero] at e
    exact e.symm

variable {U : Subgroup D}

def constants (l : D →* GK K) (U : Subgroup D) : IntermediateField K (AlgebraicClosure K) :=
  fixedField (U.map l)

omit [CharZero K] [TopologicalSpace D] in
theorem fixed (x : constants l U) (u : U) :
    actOn (l u.val) x.val = x.val :=
  (mem_fixedField_iff _ _).mp x.property _ ⟨_,u.property,rfl⟩

theorem recover_subgroup [CompactSpace D] (hl : Continuous l) (hi : Function.Injective l)
    (hU : IsClosed (U : Set D)) {g : D}
    (hg : ∀ x : constants l U, actOn (l g) x.val = x.val) : g ∈ U := by
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hc : IsClosed (U.map l : Set (GK K)) := (hU.isCompact.image hl).isClosed
  have e : (constants l U).fixingSubgroup = U.map l :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.map l,hc⟩
  have h : l g ∈ (constants l U).fixingSubgroup :=
    (mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ hg ⟨x,hx⟩
  rw [e] at h
  obtain ⟨x,hx,q⟩ := h
  exact hi q ▸ hx

end BUFM.Primes.NormSymbol

end
end


-- Positive.CupOnBothClasses
section


/-! # Descent in the second argument of the compact cup product -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000
variable [IsTopologicalGroup G] {t : ClassTrace D S}
    {tr : Trace (W := W) S} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

def cupOnCycles (ht : KillsBounds D S tr) (ha : IsLocallyConstant A)
    (hd : IsLocallyConstant D) : cocycles (dual A D) →+ (HcTwo A S →+ Circle) where
  toFun := cupCharacter ht ha hd
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := onto _ _ x
    rw [cupCharacter_apply]
    have h := pairing_add_right (A := A) (D := D) tr x.val 0 0
    rw [zero_add] at h
    exact add_eq_left.mp h.symm
  map_add' y z := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := onto _ _ x
    rw [AddMonoidHom.add_apply,cupCharacter_apply,cupCharacter_apply,cupCharacter_apply]
    exact pairing_add_right tr _ _ _

theorem cupOnCycles_zero (ht : KillsBounds D S tr) (y : cocycles (dual A D))
    (hy : qOne (dual A D) y = 0) : cupOnCycles ht ha hd y = 0 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := onto _ _ x
  change cupCharacter ht ha hd y (qc A S x) = 0
  rw [cupCharacter_apply]
  obtain ⟨m,hm⟩ := (zero_iff y).mp hy
  rw [← hm]
  exact ht.right ha hd x.property m

def dualCup (t : ClassTrace D S) (ha : IsLocallyConstant A)
    (hd : IsLocallyConstant D) : HOne (dual A D) →+ (HcTwo A S →+ Circle) :=
  descent (qOne (dual A D)) (onto _ _)
    (cupOnCycles (ClassTrace.Extends.kills t.extension.choose_spec hd) ha hd)
    (cupOnCycles_zero _)

theorem dualCup_apply (y : cocycles (dual A D)) (x : compactCycles A S) :
    dualCup t ha hd (qOne (dual A D) y) (qc A S x) =
      t.inv ⟨cup A D S x.val y.val,compact_product ha hd x.property y.property⟩ := by
  unfold dualCup
  rw [descent_apply]
  exact (cupCharacter_apply (ha := ha) (hd := hd)
    (ClassTrace.Extends.kills t.extension.choose_spec hd) y x).trans (t.extension.choose_spec _ _)

end BUFM.CompactSupport.Segment

end
end


-- Positive.ExactAtCompactTwo
section


/-! # Exactness at the second compactly supported cohomology group -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

def corrected (u : compactCycles A S) {f : G → M} (hf : IsLocallyConstant f)
    (he : u.val.1 = d₁ A f) : LZOne A S := fun v ↦
  ⟨u.val.2 v - f ∘ S.i v, (u.property.local_lc v).sub (hf.comp_continuous (S.cont v)),by
    intro g k
    have eq := u.property.compatible v g k
    rw [he] at eq
    simp only [d₁,Pi.sub_apply,map_sub,Function.comp_apply,map_mul (S.i v),
      MonoidHom.comp_apply] at eq ⊢
    refine Eq.trans ?_ (sub_eq_zero.mpr eq)
    abel⟩

theorem compact_two_exact (A : Action G M) (S : Places G V) :
    (toOrdinary A S).ker = (connectOne A S).range := by
  ext z
  obtain ⟨u,rfl⟩ := onto _ _ z
  rw [AddMonoidHom.mem_ker,toOrdinary_apply,qTwo,zero_iff]
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨localOne A S (corrected u hf he),?_⟩
    rw [connectOne_apply,eq_comm,qc,same_iff]
    refine ⟨f,hf,0,Prod.ext ?_ ?_⟩
    · exact (sub_zero u.val.1).trans he
    funext v g
    change u.val.2 v g - (u.val.2 v g - f (S.i v g)) =
      f (S.i v g) - d₀ (A.comp (S.i v)) 0 g
    simp [d₀]
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := localOne_onto A S x
    rw [← zero_iff,← toOrdinary_apply,← hx,connectOne_apply,toOrdinary_apply]
    exact map_zero (qTwo A)

end BUFM.CompactSupport.Segment

end
end


-- Positive.ExactAtGlobalTwo
section



/-! # Exactness at the ordinary second cohomology group -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

theorem global_two_exact (A : Action G M) (S : Places G V) :
    (locTwo A S).ker = (toOrdinary A S).range := by
  ext z
  obtain ⟨u,rfl⟩ := onto _ _ z
  rw [AddMonoidHom.mem_ker,locTwo_apply]
  constructor
  · intro h
    have he (v : V) : (resTwo A S u v).val ∈ twoBoundaries (A.comp (S.i v)) :=
      (zero_iff (B := twoBoundaries (A.comp (S.i v))) (resTwo A S u v)).mp (congrFun h v)
    change ∀ v, ∃ f, IsLocallyConstant f ∧ (resTwo A S u v).val =
      d₁ (A.comp (S.i v)) f at he
    choose f hf hh using he
    let x : compactCycles A S := ⟨(u.val,f),u.property.1,hf,u.property.2,
      fun v g k ↦ congrFun (congrFun (hh v).symm g) k⟩
    exact ⟨qc A S x,toOrdinary_apply x⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := onto _ _ x
    rw [← locTwo_apply,← hx,toOrdinary_apply,locTwo_apply]
    funext v
    apply (zero_iff (B := twoBoundaries (A.comp (S.i v)))
      (resTwo A S (globalPart A S y) v)).mpr
    exact ⟨y.val.2 v,y.property.local_lc v,
      (funext fun g ↦ funext (y.property.compatible v g)).symm⟩

end BUFM.CompactSupport.Segment

end
end


-- Positive.DegreeThreeCompactCup
section


/-! # The degree-three duality map, given by the same trace -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000
variable {t : ClassTrace D S}

def evaluateThree (t : ClassTrace D S) (a : thirdCycles A S) : invariants (dual A D) →+ Circle where
  toFun x := t.inv ⟨_,pushThree_cycle x a.property⟩
  map_zero' := (congrArg t.inv (show (⟨_,pushThree_cycle (0 : invariants (dual A D))
    a.property⟩ : thirdCycles D S) = 0 from rfl)).trans (map_zero t.inv)
  map_add' x y := map_add t.inv ⟨_,pushThree_cycle x a.property⟩ ⟨_,pushThree_cycle y a.property⟩

def traceThree (t : ClassTrace D S) (A : Action G M) :
    thirdCycles A S →+ (invariants (dual A D) →+ Circle) where
  toFun := evaluateThree t
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    refine (congrArg t.inv ?_).trans (map_zero t.inv)
    apply Subtype.ext
    apply Prod.ext
    · funext g h k
      exact map_zero x.val
    funext v g h
    exact map_zero x.val
  map_add' a b := by
    apply AddMonoidHom.ext
    intro x
    refine (congrArg t.inv ?_).trans (map_add t.inv
      ⟨_,pushThree_cycle x a.property⟩ ⟨_,pushThree_cycle x b.property⟩)
    apply Subtype.ext
    apply Prod.ext
    · funext g h k
      exact map_add x.val _ _
    funext v g h
    exact map_add x.val _ _

theorem traceThree_zero (a : thirdCycles A S) (h : qThree A S a = 0) :
    traceThree t A a = 0 := by
  obtain ⟨f,hf,z,hz,he⟩ := (zero_iff _).mp h
  apply AddMonoidHom.ext
  intro x
  have hb : pushThree x.val a.val = _ :=
    (congrArg (pushThree x.val) he).trans (pushThree_boundary x _ _)
  have hc := pushThree_cycle x a.property
  rw [hb] at hc
  exact (congrArg t.inv (Subtype.ext hb)).trans (t.boundaries
    (fun g k ↦ x.val (f g k)) (fun v g ↦ x.val (z v g)) (hf.comp x.val)
    (fun v ↦ (hz v).comp x.val) hc)

def dualThree (t : ClassTrace D S) (A : Action G M) :
    HCThree A S →+ (invariants (dual A D) →+ Circle) :=
  descent (qThree A S) (onto _ _) (traceThree t A) traceThree_zero

end BUFM.CompactSupport.Segment

end
end


-- Positive.DistinctConjugates
section



/-! # Linear independence of the embeddings indexed by left cosets -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport CompactSupport.Segment Reduction IntermediateField
variable {D K : Type u} [Group D] [TopologicalSpace D] [Field K] [CharZero K]
    {l : D →* GK K} {z : D → Scalars K}
set_option synthInstance.maxHeartbeats 100000

variable {U : Subgroup D}
def embedding (l : D →* GK K) (U : Subgroup D) (q : D ⧸ U) :
    constants l U →* AlgebraicClosure K :=
  (actOn (l q.out)).toAlgHom.toRingHom.toMonoidHom.comp
    (constants l U).val.toRingHom.toMonoidHom

theorem embedding_injective [CompactSpace D] (hl : Continuous l) (hi : Function.Injective l)
    (hU : IsClosed (U : Set D)) : Function.Injective (embedding l U) := by
  intro a b e
  have eq : a.out⁻¹ * b.out ∈ U := by
    apply recover_subgroup hl hi hU
    intro x
    apply (actOn (l a.out)).injective
    change actOn (l a.out * l (a.out⁻¹ * b.out)) x.val = _
    rw [← map_mul,mul_inv_cancel_left]
    exact DFunLike.congr_fun e.symm x
  exact (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.mpr eq).trans
    (QuotientGroup.out_eq' b))

theorem nonzero_average [CompactSpace D] (hl : Continuous l) (hi : Function.Injective l)
    (hU : IsClosed (U : Set D)) [Fintype (D ⧸ U)] (w : D ⧸ U → Scalars K) :
    ∃ x : constants l U, ∑ q, valSc (w q) * embedding l U q x ≠ 0 := by
  have h := (linearIndependent_monoidHom (constants l U) (AlgebraicClosure K)).comp
    _ (embedding_injective hl hi hU)
  by_contra! hh
  have e : ∑ q, valSc (w q) • (⇑(embedding l U q)) = 0 := by
    ext x
    rw [Finset.sum_apply]
    exact hh x
  let q : D ⧸ U := (1 : D)
  exact (Additive.toMul (w q)).ne_zero (Fintype.linearIndependent_iff.mp h _ e q)

end BUFM.Primes.NormSymbol

end
end
