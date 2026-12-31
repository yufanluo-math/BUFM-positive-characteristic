import CNPotential

/- Source COCommon.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

omit [CharZero K] in
/-- A character in the cosocle also occurs in the socle of a
finite-dimensional module acted on by commuting endomorphisms.
The proof only uses the two subspaces and a dimension descent. -/
theorem joint_kernel {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A : X → Module.End K M) (hc : ∀ i j x, A i (A j x) = A j (A i x))
    (W U : Submodule K M) (hU : U < W)
    (hk : ∀ i, ∀ x ∈ W, A i x ∈ U) : ∃ x ∈ W, x ≠ 0 ∧ ∀ i, A i x = 0 := by
  suffices H : ∀ n : ℕ, ∀ W U : Submodule K M, U < W →
      (∀ i, ∀ x ∈ W, A i x ∈ U) → finrank K W ≤ n →
      ∃ x ∈ W, x ≠ 0 ∧ ∀ i, A i x = 0 from H _ W U hU hk le_rfl
  intro n
  induction n with
  | zero =>
    intro W U hu _ hn
    exact (not_lt_of_ge hn (lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt_finrank_of_lt hu))).elim
  | succ n ih =>
    intro W U hu hk hn
    by_cases h : ∀ i, ∀ x ∈ W, A i x = 0
    · obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt hu
      exact ⟨x,hx,fun e ↦ hx' (e.symm ▸ U.zero_mem),fun i ↦ h i x hx⟩
    push_neg at h
    obtain ⟨i,x,hx,hi⟩ := h
    suffices H : ∃ W' U' : Submodule K M, W' < W ∧ U' < W' ∧
        ∀ j, ∀ y ∈ W', A j y ∈ U' by
      obtain ⟨W',U',hw,hu',ha⟩ := H
      obtain ⟨y,hy,hy',he⟩ := ih W' U' hu' ha
        (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hw).trans_le hn))
      exact ⟨y,hw.le hy,hy',he⟩
    let L := LinearMap.ker (A i)
    by_cases H : W ⊓ L ≤ U
    · refine ⟨W.map (A i),U.map (A i),lt_of_le_of_lt ?_ hu,
        ⟨Submodule.map_mono hu.le,?_⟩,?_⟩
      · rintro _ ⟨y,hy,rfl⟩
        exact hk i y hy
      · intro he
        apply hu.2
        intro y hy
        obtain ⟨z,hz,hzy⟩ := he (show A i y ∈ W.map (A i) from ⟨y,hy,rfl⟩)
        have hd : y - z ∈ W ⊓ L :=
          ⟨W.sub_mem hy (hu.le hz),LinearMap.mem_ker.mpr (by rw [map_sub,hzy,sub_self])⟩
        simpa only [sub_add_cancel] using U.add_mem (H hd) hz
      · rintro j _ ⟨y,hy,rfl⟩
        exact ⟨A j y,hk j y hy,hc i j y⟩
    · refine ⟨W ⊓ L,U ⊓ L,⟨inf_le_left,fun e ↦ hi (e hx).2⟩,
        ⟨inf_le_inf_right _ hu.le,fun e ↦ H (e.trans inf_le_left)⟩,?_⟩
      rintro j y ⟨hy,hy'⟩
      have hz := LinearMap.mem_ker.mp hy'
      exact ⟨hk j y hy,LinearMap.mem_ker.mpr (by rw [hc i j,hz,map_zero])⟩

#print axioms joint_kernel

end Attach.Lifting
end BUFM.LLC
end


/- Source CORow.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

omit [CharZero K] in
theorem right_eigen {Z : Type u} (P : Matrix Z J K)
    (T : X → Matrix J J K) (b : X → K)
    (ha : ∃ i j, P i j ≠ 0) (hp : ∀ x, P * T x = b x • P)
    (hc : ∀ x y, Commute (T x) (T y)) :
    ∃ v : J → K, v ≠ 0 ∧ ∀ x, T x *ᵥ v = b x • v := by
  let B := fun x ↦ T x - b x • (1 : Matrix J J K)
  have hB (x y : X) : Commute (B x) (B y) :=
    ((hc x y).sub_right ((Commute.one_right _).smul_right _)).sub_left
      ((Commute.one_left _).smul_left _)
  have hk : LinearMap.ker P.mulVecLin < ⊤ := by
    refine ⟨le_top,fun h ↦ ?_⟩
    obtain ⟨i,j,hij⟩ := ha
    have hv := LinearMap.mem_ker.mp
      (h (show Pi.single j (1 : K) ∈ (⊤ : Submodule K (J → K)) from trivial))
    rw [mulVecLin_apply,mulVec_single,MulOpposite.op_one,one_smul] at hv
    exact hij (congrFun hv i)
  have comm (i j : X) (x : J → K) :
      (B i).mulVecLin ((B j).mulVecLin x) = (B j).mulVecLin ((B i).mulVecLin x) := by
    rw [mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
      mulVec_mulVec,mulVec_mulVec,(hB i j).eq]
  have h (i : X) (x : J → K) (_ : x ∈ (⊤ : Submodule K (J → K))) :
      (B i).mulVecLin x ∈ LinearMap.ker P.mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
    rw [show P * B i = 0 by
      rw [show B i = _ from rfl,Matrix.mul_sub,hp,Matrix.mul_smul,
        Matrix.mul_one,sub_self],zero_mulVec]
  obtain ⟨v,_,hv,he⟩ := joint_kernel (fun i ↦ (B i).mulVecLin) comm _ _ hk h
  exact ⟨v,hv,fun x ↦ by simpa only [B,mulVecLin_apply,sub_mulVec,smul_mulVec_assoc,
    one_mulVec,sub_eq_zero] using he x⟩

theorem integral_eigen (h : OverBase T) (h₀ : RingHom.ker T ≤ RingHom.ker t)
    (hf : t.comp (algebraMap S V) = f) (hP : Decomposition (fun _ ↦ i) P)
    (hi : Function.Injective i)
    (x : X → V) (b : E → X → K)
    (he : ∀ y e, P e * i.mapMatrix (f.mapMatrix (T (x y))) = b e y • P e)
    :
    ∃ v : J → O, v ≠ 0 ∧ ∀ y, f.mapMatrix (T (x y)) *ᵥ v = t (x y) • v := by
  obtain ⟨e,hb⟩ := constituent h h₀ hf hP x b he
  let A := fun y ↦ i.mapMatrix (f.mapMatrix (T (x y)))
  have hc (u v : X) : Commute (A u) (A v) :=
    (((Commute.all (x u) (x v)).map T).map f.mapMatrix).map i.mapMatrix
  obtain ⟨v,hv,hv'⟩ := right_eigen (P e) A (b e) (hP.active e) (fun y ↦ he y e) hc
  refine Control.integral_vector hi hv (fun y ↦ ?_)
  rw [←hb]
  exact hv' y

#print axioms integral_eigen

end Attach.Lifting
end BUFM.LLC
end


/- Source COPrimitive.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

variable [PreValuationRing O]

omit [DecidableEq J] in
theorem primitive {v : J → O} (hv : v ≠ 0) :
    ∃ (x : J → O) (i : J), x i = 1 ∧ v = v i • x ∧ v i ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have step (s : Finset J) : ∃ j, v j ≠ 0 ∧ ∀ k ∈ s, v j ∣ v k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i,hi,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨a,ha,he⟩ := ih
      rcases ValuationRing.dvd_total (v a) (v j) with h | h
      · exact ⟨a,ha,(Finset.forall_mem_insert j s _).mpr ⟨h,he⟩⟩
      · exact ⟨j,fun hn ↦ ha (zero_dvd_iff.mp (hn ▸ h)),(Finset.forall_mem_insert j s _).mpr
          ⟨dvd_refl _,fun k hk ↦ h.trans (he k hk)⟩⟩
  obtain ⟨j,hj,h⟩ := step Finset.univ
  choose x hx using fun k ↦ h k (Finset.mem_univ k)
  exact ⟨x,j,mul_left_cancel₀ hj ((hx j).symm.trans (mul_one _).symm),funext hx,hj⟩

omit [DecidableEq J] in
theorem primitive_vector (A : X → Matrix J J O) (a : X → O)
    {v : J → O} (hv : v ≠ 0) (h : ∀ y, A y *ᵥ v = a y • v) :
    ∃ x : J → O, (∃ j, x j = 1) ∧ ∀ y, A y *ᵥ x = a y • x := by
  obtain ⟨x,i,hi,he,hv'⟩ := primitive hv
  refine ⟨x,⟨i,hi⟩,fun y ↦ ?_⟩
  have h' := h y
  rw [he,mulVec_smul,smul_comm (a y)] at h'
  exact smul_right_injective (J → O) hv' h'

theorem every_level {R : Type v} [CommRing R] (f : O →+* R)
    (A : X → Matrix J J O) (a : X → O)
    {v : J → O} (hv : v ≠ 0) (h : ∀ y, A y *ᵥ v = a y • v) :
    ∃ x : J → R, (∃ j, IsUnit (x j)) ∧ ∀ y, f.mapMatrix (A y) *ᵥ x = f (a y) • x := by
  obtain ⟨x,⟨i,hi⟩,he⟩ := primitive_vector A a hv h
  refine ⟨f ∘ x,⟨i,by rw [Function.comp_apply,hi,map_one]; exact isUnit_one⟩,fun y ↦ ?_⟩
  funext j
  rw [RingHom.mapMatrix_apply,←RingHom.map_mulVec,he,Pi.smul_apply,smul_eq_mul,map_mul]
  rfl

#print axioms every_level

end Attach.Lifting
end BUFM.LLC
end


/- Source COStable.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Filter
variable [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S} (M : System V J I)
    {m : Ideal O} [IsHausdorff m O] {d : ℕ}

omit [IsDomain S] in
theorem stable_eigen
    (h₀ : RingHom.ker M.op ≤ RingHom.ker t)
    (hb : t.comp (algebraMap S V) = f)
    (hf : maximalIdeal S ≤ Ideal.comap f m)
    (hP : Decomposition (fun _ ↦ i) P)
    (hi : Function.Injective i)
    (x : X → V) (a : X → Matrix J J O) (b : E → X → K)
    (ha : ∀ y, StableAt f m M.act (x y) (a y))
    (he : ∀ y e, P e * i.mapMatrix (a y) = b e y • P e) :
    ∃ v : J → O, v ≠ 0 ∧ ∀ y, a y *ᵥ v = t (x y) • v := by
  have h (y e) : P e * i.mapMatrix (f.mapMatrix (M.op (x y))) = b e y • P e := by
    rw [specialized M hf (ha y)]
    exact he y e
  obtain ⟨v,hv,ht⟩ := integral_eigen M.over_base h₀ hb hP hi x b h
  exact ⟨v,hv,fun y ↦ by rw [←specialized M hf (ha y)]; exact ht y⟩

variable [Nonempty J]
theorem one_branch {Z : Ideal V} (hz : Z.IsPrime) (hd : ringKrullDim S = d)
    (he : ringKrullDim (V ⧸ Z) = d)
    (h : Z ≤ RingHom.ker M.op) :
    RingHom.ker M.op = Z := by
  obtain ⟨P,hP⟩ := Ideal.nonempty_minimalPrimes (RingHom.ker_ne_top M.op)
  have e := eq_prime_of_equal_dim hz (h.trans hP.1.2) he
    ((M.dimension_op hP).trans hd)
  exact le_antisymm (hP.1.2.trans e.ge) h

theorem domain [IsDomain V] (hd : ringKrullDim S = d) (he : ringKrullDim V = d) :
    RingHom.ker M.op = ⊥ := by
  apply one_branch M Ideal.bot_prime hd _ bot_le
  exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot V)).trans he

theorem moving_branch [IsLocalRing V] [IsNoetherianRing V] {g : Set V}
    (hz : (Ideal.span g).IsPrime) (hd : ringKrullDim S = d)
    (he : ringKrullDim (V ⧸ Ideal.span g) = d)
    (ha : ∀ y ∈ g, ∃ f : ℕ → V, Converges f y ∧ ∀ᶠ n in atTop, M.act n (f n) = 0)
    (ht : ∀ y ∈ g, t y = 0) :
    RingHom.ker M.op ≤ RingHom.ker t := by
  have h : Ideal.span g ≤ RingHom.ker M.op := by
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨f,hf,hm⟩ := ha y hy
    exact M.limit_zero hf hm
  rw [one_branch M hz hd he h]
  exact Ideal.span_le.mpr ht

#print axioms stable_eigen
#print axioms moving_branch

end Attach.Lifting
end BUFM.LLC
end


/- Source COControl.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Filter
variable [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {J' : Type u} [Fintype J'] [DecidableEq J']
    {M : System V J I} {N : System V J' I} {L : Ideal S}

/-- In comparing systems the ranks may differ, and no common bases are
needed. A nilpotence implication on finite quotients suffices. -/
def Controls (L : Ideal S) (M : System V J I) (N : System V J' I) : Prop :=
  ∀ x : V, ∃ r : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop, ∀ h : I n ≤ maximalIdeal S ^ k ⊔ L,
    descend h (M.act n x) = 0 → (descend h (N.act n x))^r = 0

theorem Controls.power (c : Controls L M N) {x : V} (hx : proj L (M.op x) = 0) :
    ∃ r : ℕ, proj L (N.op x)^r = 0 := by
  obtain ⟨r,hr⟩ := c x
  refine ⟨r,?_⟩
  rw [←map_pow]
  ext i j
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply ideal_closed L
  intro k
  obtain ⟨n,⟨h₁,hM⟩,⟨h₂,hN⟩,he⟩ :=
    ((M.matches_op x k).and ((N.matches_op x k).and ((hr k).filter_mono track_le))).exists
  let h₀ : I n ≤ maximalIdeal S ^ k ⊔ L := h₁.trans le_sup_left
  have hcomp {J : Type u} [Fintype J] [DecidableEq J]
      {B : Matrix J J (S ⧸ I n)} {C : Matrix J J S}
      {h : I n ≤ maximalIdeal S ^ k} (hb : descend h B = proj _ C) :
      descend h₀ B = proj _ C := by
    obtain ⟨X,hX⟩ := proj_surjective (I n) B
    rw [←hX,descend_proj] at hb ⊢
    exact proj_eq_of_le le_sup_left hb
  have ht := he h₀ (by
    rw [hcomp hM]
    exact (proj_eq_of_le le_sup_right (hx.trans (map_zero _).symm)).trans (map_zero _))
  rw [hcomp hN,←map_pow] at ht
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Matrix.ext_iff.mpr ht i j)

theorem Controls.prime {π : S} (c : Controls (Ideal.span {π}) M N)
    {P : Ideal V} (hp : P.IsPrime) (hq : algebraMap S V π ∈ P)
    (hs : RingHom.ker N.op ≤ P) : RingHom.ker M.op ≤ P := by
  rw [ker_reduction_at_prime M.op M.over_base π P hp hq]
  rw [ker_reduction_at_prime N.op N.over_base π P hp hq] at hs
  intro x hx
  obtain ⟨r,hr⟩ := c.power (x:=x) (RingHom.mem_ker.mp hx)
  apply hp.mem_of_pow_mem r
  apply hs
  rw [RingHom.mem_ker,map_pow]
  exact hr

theorem controls_of_congruent {N : System V J I} (h : Congruent L M.act N.act) :
    Controls L M N := by
  refine fun x ↦ ⟨1,fun k ↦ ?_⟩
  filter_upwards [h x] with n hn h₀ hM
  obtain ⟨A,hA⟩ := proj_surjective (I n) (M.act n x)
  obtain ⟨B,hB⟩ := proj_surjective (I n) (N.act n x)
  rw [←hA,←hB,descend_proj,descend_proj] at hn
  rw [←hA,descend_proj] at hM
  rw [pow_one,←hB,descend_proj,←proj_eq_of_le (sup_le h₀ le_sup_right) hn,hM]

#print axioms Controls.prime

end Attach.Lifting
end BUFM.LLC
end


/- Source COCharacteristic.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Filter
variable [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {J' : Type u} [Fintype J'] [DecidableEq J']
    {M : System V J I} {N : System V J' I} {L : Ideal S}

open Polynomial
theorem vanishes {R : Type v} [CommRing R] {A : Matrix J J R}
    {B : Matrix J' J' R} {r : ℕ} (hd : B.charpoly ∣ A.charpoly ^ r)
    (h : A = 0) : B ^ (Fintype.card J * r) = 0 := by
  have hz : A.charpoly = Polynomial.X ^ Fintype.card J := by
    rw [h,charpoly,charmatrix,map_zero,sub_zero,Matrix.scalar_apply,det_diagonal,
      Finset.prod_const,Finset.card_univ]
  rw [hz,←pow_mul] at hd
  obtain ⟨p,hp⟩ := hd
  have h₁ := congrArg (aeval B) hp
  rw [map_pow,aeval_X,map_mul,aeval_self_charpoly,zero_mul] at h₁
  exact h₁

theorem descend_twice {A B C : Ideal S} (h : A ≤ B) (l : B ≤ C)
    (X : Matrix J J (S ⧸ A)) : descend l (descend h X) = descend (h.trans l) X := by
  obtain ⟨Y,rfl⟩ := proj_surjective _ X
  rw [descend_proj,descend_proj,descend_proj]

theorem controls_of_divisibility
    (h : ∀ x : V, ∃ r : ℕ, ∀ᶠ n in atTop,
      (descend (show I n ≤ I n ⊔ L from le_sup_left) (N.act n x)).charpoly ∣
      (descend (show I n ≤ I n ⊔ L from le_sup_left) (M.act n x)).charpoly ^ r) :
    Controls L M N := by
  intro x
  obtain ⟨r,hr⟩ := h x
  refine ⟨Fintype.card J * r,fun k ↦ ?_⟩
  filter_upwards [hr] with n hn h₀ hx
  let a := show I n ⊔ L ≤ maximalIdeal S ^ k ⊔ L from sup_le h₀ le_sup_right
  have he := Polynomial.map_dvd (Ideal.Quotient.factor a) hn
  rw [Polynomial.map_pow,←charpoly_map,←charpoly_map] at he
  change (descend a (descend le_sup_left (N.act n x))).charpoly ∣
      (descend a (descend le_sup_left (M.act n x))).charpoly ^ r at he
  rw [descend_twice,descend_twice] at he
  exact vanishes he hx

#print axioms controls_of_divisibility

end Attach.Lifting
end BUFM.LLC
end


/- Source COFactor.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Filter
variable [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {J' : Type u} [Fintype J'] [DecidableEq J']
    {M : System V J I} {N : System V J' I} {L : Ideal S}

/-- A quotient of a direct sum of first-type modules suffices. The
number of maps and the maps themselves may vary with the level. -/
theorem controls_of_quotient
    (h : ∀ᶠ n in atTop,
      ∃ (T : Type u) (_ : Fintype T)
        (A : T → Matrix J' J (S ⧸ (I n ⊔ L)))
        (B : T → Matrix J J' (S ⧸ (I n ⊔ L))),
       (∑ t, A t * B t) = 1 ∧
         ∀ x t, descend le_sup_left (N.act n x) * A t =
           A t * descend le_sup_left (M.act n x)) :
    Controls L M N := by
  refine fun x ↦ ⟨1,fun k ↦ ?_⟩
  filter_upwards [h] with n hn h₀ hx
  obtain ⟨T,hT,A,B,hs,he⟩ := hn
  let a := show I n ⊔ L ≤ maximalIdeal S ^ k ⊔ L from sup_le h₀ le_sup_right
  let f := Ideal.Quotient.factor a
  have hs' : (∑ t, (A t).map f * (B t).map f) = 1 := by
    have h' := congrArg f.mapMatrix hs
    rw [map_sum,map_one] at h'
    simpa only [RingHom.mapMatrix_apply,Matrix.map_mul] using h'
  have he' (t) : descend h₀ (N.act n x) * (A t).map f =
      (A t).map f * descend h₀ (M.act n x) := by
    have h' := congrArg (Matrix.map · f) (he x t)
    dsimp only at h'
    rw [Matrix.map_mul,Matrix.map_mul] at h'
    change descend a (descend le_sup_left (N.act n x)) * _ =
      _ * descend a (descend le_sup_left (M.act n x)) at h'
    rwa [descend_twice,descend_twice] at h'
  rw [pow_one,←mul_one (descend h₀ _),←hs',Matrix.mul_sum]
  exact Finset.sum_eq_zero fun t _ ↦ by
    rw [←Matrix.mul_assoc,he',hx,Matrix.mul_zero,Matrix.zero_mul]

#print axioms controls_of_quotient

end Attach.Lifting
end BUFM.LLC
end


/- Source COHorizontal.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Filter
variable [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {J' : Type u} [Fintype J'] [DecidableEq J']
    {M : System V J I} {N : System V J' I} {L : Ideal S}

variable [IsDomain S] [IsLocalRing V] [IsNoetherianRing V] {d : ℕ}
    {π : S} {g₁ gχ : Set V} {Q : Ideal V}

theorem through_prime
    (M : System V J I) (hd : ringKrullDim S = d)
    (hQ : Q.IsPrime) (hk : RingHom.ker M.op ≤ Q)
    (h₁ : (Ideal.span g₁).IsPrime)
    (d₁ : ringKrullDim (V ⧸ Ideal.span g₁) = d)
    (hrel : ∀ y ∈ g₁, ∃ (b : V) (f : ℕ → V), b ∉ Q ∧
      Converges f (b*y) ∧ ∀ᶠ n in atTop, M.act n (f n) = 0) :
    RingHom.ker M.op ≤ Ideal.span g₁ := by
  obtain ⟨P,hP,hpq⟩ := Ideal.exists_minimalPrimes_le hk
  have hin : Ideal.span g₁ ≤ P := by
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨b,f,hb,hf,hy⟩ := hrel y hy
    exact (hP.1.1.mem_or_mem (hP.1.2 (M.limit_zero hf hy))).resolve_left
      (fun hb' ↦ hb (hpq hb'))
  exact hP.1.2.trans (eq_prime_of_equal_dim h₁ hin d₁ ((M.dimension_op hP).trans hd)).ge

/-- The auxiliary system can have a different rank. If its branch is
irreducible and the first system is cut out on an open neighbourhood
of one common special prime, no initial characteristic-zero point or
comparison of whole special fibres is needed. -/
theorem switch_branch [Nonempty J']
    (hd : ringKrullDim S = d)
    (h : Controls (Ideal.span {π}) M N)
    (hQ : Q.IsPrime) (hp : algebraMap S V π ∈ Q)
    (hχ : (Ideal.span gχ).IsPrime) (dχ : ringKrullDim (V ⧸ Ideal.span gχ) = d)
    (aχ : ∀ y ∈ gχ, ∃ f : ℕ → V, Converges f y ∧ ∀ᶠ n in atTop, N.act n (f n) = 0)
    (hq : gχ ⊆ Q)
    (h₁ : (Ideal.span g₁).IsPrime) (d₁ : ringKrullDim (V ⧸ Ideal.span g₁) = d)
    (a₁ : ∀ y ∈ g₁, ∃ (b : V) (f : ℕ → V), b ∉ Q ∧
      Converges f (b*y) ∧ ∀ᶠ n in atTop, M.act n (f n) = 0)
    (ht : ∀ y ∈ g₁, t y = 0) :
    RingHom.ker M.op ≤ RingHom.ker t := by
  have hc : Ideal.span gχ ≤ RingHom.ker N.op := by
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨f,hf,hy⟩ := aχ y hy
    exact N.limit_zero hf hy
  have he : RingHom.ker N.op ≤ Q := by
    rw [one_branch N hχ hd dχ hc]
    exact Ideal.span_le.mpr hq
  exact (through_prime M hd hQ (h.prime hQ hp he) h₁ d₁ a₁).trans
    (Ideal.span_le.mpr ht)

#print axioms switch_branch

end Attach.Lifting
end BUFM.LLC
end


/- Source COPoint.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

open LargeResidual Patch IsLocalRing
namespace Operators
variable {J : Type u} [Fintype J] [DecidableEq J] {U : Set (Place K)}
    {a : Highest.Weight K (Fintype.card ι)}
    (T : Operators Y D a U J)
    {S R : Type u} [CommRing S] [CommRing R]
    [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S} {d : ℕ}
    {σ₀ : S →+* V.D}

theorem tests_of_integral (h : T.eigensystem r (RingHom.id _)) : T.tests r := by
  obtain ⟨v,hv,hh⟩ := h
  intro W _ k
  obtain ⟨x,hx,he⟩ := Lifting.every_level (Ideal.Quotient.mk (maximalIdeal V.D ^ k)) T.act
    (fun v ↦ (r (reference v.val).φ⁻¹).val.trace) hv hh
  exact ⟨x,hx,fun y _ ↦ he y⟩

theorem tests_iff : T.tests r ↔ T.eigensystem r (RingHom.id _) :=
  ⟨T.tests_integral,T.tests_of_integral⟩

variable [Algebra S R] (M : System R J I) {e : R →+* V.D}

omit [IsDomain S] in
theorem supported
    (h : RingHom.ker M.op ≤ RingHom.ker e)
    (hσ : maximalIdeal S ≤ Ideal.comap (e.comp (algebraMap S R)) (maximalIdeal V.D))
    (w : U → R)
    (hs : ∀ v, StableAt (e.comp (algebraMap S R)) (maximalIdeal V.D)
      M.act (w v) (T.act v))
    (hg : ∀ v, e (w v) = (r (reference v.val).φ⁻¹).val.trace) :
    T.tests r := by
  obtain ⟨x,hx,he⟩ := Lifting.stable_eigen M h rfl hσ T.dec (closure_injective V.D)
    w T.act T.eigen hs (fun v e ↦ T.scalar e v)
  apply T.tests_of_integral
  exact ⟨x,hx,fun v ↦ by rw [←hg v]; exact he v⟩

theorem smooth_point [Nonempty J] [IsDomain R]
    (hd : ringKrullDim S = d) (he : ringKrullDim R = d)
    (hσ : maximalIdeal S ≤ Ideal.comap (e.comp (algebraMap S R)) (maximalIdeal V.D))
    (w : U → R)
    (hs : ∀ v, StableAt (e.comp (algebraMap S R)) (maximalIdeal V.D)
      M.act (w v) (T.act v))
    (hg : ∀ v, e (w v) = (r (reference v.val).φ⁻¹).val.trace) :
    T.tests r :=
  T.supported M (by rw [Lifting.domain M hd he]; exact bot_le) hσ w hs hg

theorem prime_point [Nonempty J] [IsLocalRing R] [IsNoetherianRing R] {g : Set R}
    (hz : (Ideal.span g).IsPrime) (hd : ringKrullDim S = d)
    (he : ringKrullDim (R ⧸ Ideal.span g) = d)
    (ha : ∀ y ∈ g, ∃ f : ℕ → R, Converges f y ∧ ∀ᶠ n in atTop, M.act n (f n) = 0)
    (ht : ∀ y ∈ g, e y = 0)
    (hσ : maximalIdeal S ≤ Ideal.comap (e.comp (algebraMap S R)) (maximalIdeal V.D))
    (w : U → R)
    (hs : ∀ v, StableAt (e.comp (algebraMap S R)) (maximalIdeal V.D)
      M.act (w v) (T.act v))
    (hg : ∀ v, e (w v) = (r (reference v.val).φ⁻¹).val.trace) :
    T.tests r :=
  T.supported M (Lifting.moving_branch M hz hd he ha ht) hσ w hs hg

#print axioms tests_iff
#print axioms supported
#print axioms prime_point

end Operators
end Precision
end Attach
end BUFM.LLC
end


/- Source COTwo.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

open LargeResidual Patch IsLocalRing
namespace Operators
variable {J : Type u} [Fintype J] [DecidableEq J] {U : Set (Place K)}
    {a : Highest.Weight K (Fintype.card ι)}
    (T : Operators Y D a U J)
    {S R : Type u} [CommRing S] [CommRing R]
    [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S} {d : ℕ}
    {σ₀ : S →+* V.D}

variable [Algebra S R] [IsLocalRing R] [IsNoetherianRing R]
    {M : System R J I} {e : R →+* V.D}
    {J' : Type u} [Fintype J'] [DecidableEq J'] [Nonempty J']
    {N : System R J' I} {π : S} {g₁ gχ : Set R} {Q : Ideal R}

theorem two_types
    (hd : ringKrullDim S = d)
    (h : Lifting.Controls (Ideal.span {π}) M N)
    (hQ : Q.IsPrime) (hp : algebraMap S R π ∈ Q)
    (hχ : (Ideal.span gχ).IsPrime) (dχ : ringKrullDim (R ⧸ Ideal.span gχ) = d)
    (aχ : ∀ y ∈ gχ, ∃ f : ℕ → R, Converges f y ∧ ∀ᶠ n in atTop, N.act n (f n) = 0)
    (hq : gχ ⊆ Q)
    (h₁ : (Ideal.span g₁).IsPrime) (d₁ : ringKrullDim (R ⧸ Ideal.span g₁) = d)
    (a₁ : ∀ y ∈ g₁, ∃ (b : R) (f : ℕ → R), b ∉ Q ∧
      Converges f (b*y) ∧ ∀ᶠ n in atTop, M.act n (f n) = 0)
    (ht : ∀ y ∈ g₁, e y = 0)
    (hσ : maximalIdeal S ≤ Ideal.comap (e.comp (algebraMap S R)) (maximalIdeal V.D))
    (w : U → R)
    (hs : ∀ v, StableAt (e.comp (algebraMap S R)) (maximalIdeal V.D)
      M.act (w v) (T.act v))
    (hg : ∀ v, e (w v) = (r (reference v.val).φ⁻¹).val.trace) :
    T.tests r :=
  T.supported M (Lifting.switch_branch hd h hQ hp hχ dχ aχ hq h₁ d₁ a₁ ht) hσ w hs hg

#print axioms two_types

end Operators
end Precision
end Attach
end BUFM.LLC
end

