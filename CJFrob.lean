import BUFM.FinitePatch
import BUFM.ScalarOrder
import BUFM.StableWord
import BUFM.System
import BUFM.TraceEigen
import CoreBatch00108

/- Source CJSupport.lean -/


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

open Polynomial

/-- Every value of a character of the operator algebra occurs on the
specialized lattice itself. The specialization need not be flat. -/
theorem eigen_on_fibre (h : OverBase T) (h₀ : RingHom.ker T ≤ RingHom.ker t)
    (hf : t.comp (algebraMap S V) = f) (x : V) :
    ∃ v : J → O, v ≠ 0 ∧ f.mapMatrix (T x) *ᵥ v = t x • v := by
  have hT : T.comp (algebraMap S V) = algebraMap S (Matrix J J S) := by
    ext s : 1
    rw [RingHom.comp_apply,h,Algebra.algebraMap_eq_smul_one]
  let p := (T x).charpoly
  have hz : eval₂ (algebraMap S V) x p ∈ RingHom.ker T := by
    rw [RingHom.mem_ker,hom_eval₂,hT,← aeval_def]
    exact Matrix.aeval_self_charpoly _
  have hx := RingHom.mem_ker.mp (h₀ hz)
  rw [hom_eval₂,hf,eval₂_eq_eval_map,show p = (T x).charpoly from rfl,
      ← charpoly_map,charpoly,eval_det,matPolyEquiv_charmatrix,eval_sub,eval_X,eval_C] at hx
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
  rw [sub_mulVec] at he
  refine ⟨v,hv,(sub_eq_zero.mp he).symm.trans ?_⟩
  change algebraMap O (Matrix J J O) (t x) *ᵥ v = _
  rw [Algebra.algebraMap_eq_smul_one,smul_mulVec_assoc,one_mulVec]

#print axioms eigen_on_fibre

end Attach.Lifting
end BUFM.LLC
end


/- Source CJFinite.lean -/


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

omit [DecidableEq J] [CharZero K] [IsDomain O] in
/-- The number of constituents needed to detect vectors is no larger than
the rank of the lattice, even if the original index type is infinite. -/
theorem finite_rows (h : Decomposition (fun _ ↦ i) P) :
    ∃ B : Finset E, B.card ≤ Fintype.card J ∧
      ∀ v : J → O, (∀ e ∈ B, P e *ᵥ (i ∘ v) = 0) → v = 0 := by
  let s : Set (J → K) := {v | ∃ (e : E) (y : Y e), P e y = v}
  obtain ⟨L,hL,hc,hs,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K s
  have hh : ∀ v : L, ∃ (e : E) (y : Y e), P e y = v.val := fun v ↦ hL v.prop
  choose p y hy using hh
  refine ⟨L.attach.image p,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_attach,hc]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi K)
  intro v hv
  apply h.detects
  intro e
  funext a
  have he : (P e a) ∈ Submodule.span K (L : Set (J → K)) := by
    rw [hs]
    exact Submodule.subset_span (show P e a ∈ s from ⟨e,a,rfl⟩)
  change P e a ⬝ᵥ (i ∘ v) = 0
  generalize P e a = x at he ⊢
  induction he using Submodule.span_induction with
  | mem x hx =>
    let z : L := ⟨x,hx⟩
    have ha := hv (p z) (Finset.mem_image_of_mem p (Finset.mem_attach _ _))
    change z.val ⬝ᵥ (i ∘ v) = _
    rw [←hy]
    exact congrFun ha (y z)
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,zero_add]
  | smul c x _ hx => rw [smul_dotProduct,hx,smul_zero]

#print axioms finite_rows

end Attach.Lifting
end BUFM.LLC
end


/- Source CJSeparate.lean -/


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

private theorem avoids_one {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ n : ℕ in atTop, a + n • b ≠ 0 := by
  by_cases hb : b = 0
  · simp [hb,h.resolve_right (not_ne_iff.mpr hb)]
  by_cases h₀ : ∃ m : ℕ, a + m • b = 0
  · obtain ⟨m,hm⟩ := h₀
    filter_upwards [eventually_ne_atTop m] with n hn
    intro he
    have h' := add_left_cancel (he.trans hm.symm)
    rw [nsmul_eq_mul,nsmul_eq_mul] at h'
    exact hn (Nat.cast_injective (mul_right_cancel₀ hb h'))
  exact Eventually.of_forall (not_exists.mp h₀)

/-- Simultaneous separation by integral linear combinations. -/
theorem choose_separating (W : AddSubmonoid (E → K)) (B : Finset E)
    (h : ∀ e ∈ B, ∃ b ∈ W, b e ≠ 0) : ∃ b ∈ W, ∀ e ∈ B, b e ≠ 0 := by
  induction B using Finset.induction_on with
  | empty => exact ⟨_,W.zero_mem,by simp⟩
  | @insert e B _ ih =>
    obtain ⟨a,ha,he⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    obtain ⟨b,hb,h'⟩ := h e (Finset.mem_insert_self _ _)
    have H : ∀ᶠ n : ℕ in atTop, ∀ i ∈ insert e B, a i + n • b i ≠ 0 := by
      refine (eventually_all_finset _).mpr fun i hi ↦ avoids_one ?_
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact .inr h'
      · exact .inl (he i hi)
    obtain ⟨n,hn⟩ := H.exists
    exact ⟨a+n • b,W.add_mem ha (W.nsmul_mem hb n),hn⟩

#print axioms choose_separating

end Attach.Lifting
end BUFM.LLC
end


/- Source CJPacket.lean -/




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

def differences (P : ∀ e, Matrix (Y e) J K) (i : O →+* K) (f : S →+* O) (T : V →+* Matrix J J S) (t : V →+* O) : AddSubmonoid (E → K) where
  carrier := {a | ∃ x : V, ∀ e, P e * i.mapMatrix (f.mapMatrix (T x)) =
    (i (t x) + a e) • P e}
  zero_mem' := ⟨0,fun _ ↦ by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x+y,fun e ↦ ?_⟩
    rw [map_add,map_add,map_add,Matrix.mul_add,hx,hy,←add_smul,map_add,map_add,Pi.add_apply]
    congr 1
    exact add_add_add_comm _ _ _ _

omit [CharZero K] [IsDomain O] in
theorem projected_value {B : Matrix J J O} {v : J → O} {a : O}
    {e : E} {b : K} (hv : B *ᵥ v = a • v)
    (hn : P e *ᵥ (i ∘ v) ≠ 0) (he : P e * i.mapMatrix B = b • P e) :
    b = i a := by
  have h : i.mapMatrix B *ᵥ (i ∘ v) = i a • (i ∘ v) := by
    funext j
    rw [RingHom.mapMatrix_apply,←RingHom.map_mulVec,hv]
    exact i.map_mul _ _
  have he' : (b - i a) • (P e *ᵥ (i ∘ v)) = 0 := by
    rw [sub_smul,sub_eq_zero,←Matrix.smul_mulVec_assoc,←he,←mulVec_mulVec,h,mulVec_smul]
  exact sub_eq_zero.mp ((smul_eq_zero.mp he').resolve_right hn)

/-- A single constituent of the actual projection sees the full character,
even when different test operators have different eigenvectors. -/
theorem constituent (h : OverBase T) (h₀ : RingHom.ker T ≤ RingHom.ker t)
    (hf : t.comp (algebraMap S V) = f) (hP : Decomposition (fun _ ↦ i) P)
    (x : X → V) (b : E → X → K)
    (he : ∀ y e, P e * i.mapMatrix (f.mapMatrix (T (x y))) = b e y • P e) :
    ∃ e : E, ∀ y : X, b e y = i (t (x y)) := by
  by_contra! H
  obtain ⟨B,_,hB⟩ := finite_rows hP
  obtain ⟨a,ha,han⟩ := choose_separating (differences P i f T t) B (by
    intro e _
    obtain ⟨y,hy⟩ := H e
    refine ⟨fun d ↦ b d y - i (t (x y)),⟨x y,fun d ↦ ?_⟩,sub_ne_zero.mpr hy⟩
    rw [he,add_comm,sub_add_cancel])
  obtain ⟨z,hz⟩ := ha
  obtain ⟨v,hv,he⟩ := eigen_on_fibre h h₀ hf z
  apply hv
  refine hB v fun d hd ↦ ?_
  by_contra hn
  exact han d hd (add_left_cancel ((projected_value he hn (hz d)).trans (add_zero _).symm))

#print axioms constituent

end Attach.Lifting
end BUFM.LLC
end


/- Source CJHorizontal.lean -/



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

variable [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S} (M N : System V J I)
    {D : Type u} [CommRing D] [IsDomain D] {m : Ideal D} [IsHausdorff m D]
    {L : Type u} {i₀ : L} {Z₁ Zχ : Ideal R} {C₁ C : L → Ideal R} {Cχ : Ideal R}
    {U : Ideal R → Prop} {d δ : ℕ} {π : S} {e₀ : R →+* D}

/-- Lift from an eigensystem with coefficients in any integral domain D.
In particular D may be the residue field. The target is a horizontal
point, so it need not contain a special-fibre component. -/
theorem horizontal
    (hπ : Congruent (Ideal.span {π}) M.act N.act)
    (σ : S →+* D) (hσ : maximalIdeal S ≤ Ideal.comap σ m)
    (A : V → Matrix J J D) (hA : Specializes σ m M.act A)
    (v : J → D) (hv : v ≠ 0) (hEigen : ∀ x, A x *ᵥ v = e₀ (j x) • v)
    (hd : ringKrullDim S = d)
    (G : Comparison i₀ Z₁ Zχ (RingHom.ker e₀) (C i₀) C₁ C Cχ
      (j (algebraMap S V π)) U (d+δ))
    (h₁ : M.RelativeDimension j U δ) (hχ : N.RelativeDimension j U δ)
    (l₁ : ∀ P : Ideal R, P.IsPrime → U P → M.support j ≤ P → Z₁ ≤ P)
    (lχ : ∀ P : Ideal R, P.IsPrime → U P → N.support j ≤ P → Zχ ≤ P)
    (horiz : ∀ P ∈ Z₁.minimalPrimes, P ≤ C i₀ → P ≤ RingHom.ker e) :
    RingHom.ker M.op ≤ RingHom.ker (e.comp j) := by
  have h₀ : M.support j ≤ RingHom.ker e₀ := by
    apply Ideal.map_le_iff_le_comap.mpr
    rw [RingHom.comap_ker]
    exact initial_point hσ M.matches_op hA (e₀.comp j) v hv hEigen
  have hs : M.support j ≤ C i₀ := by
    apply transfer_support i₀ C G.up (M.pure hd h₁) (N.pure hd hχ)
      G.z₁ G.zχ l₁ lχ (M.same_special_support N π hπ j) G.special
      (RingHom.ker_isPrime e₀) G.initial h₀ _ _ G.path₁
    · intro P hp hw
      obtain ⟨k,rfl⟩ := G.path₀ P hp hw
      exact ⟨k,G.contained₁ k⟩
    · intro k P hp hc
      rw [G.uniqueχ k P hp hc]
      exact G.containedχ
  haveI := (G.special i₀).1
  obtain ⟨P,hP,hc⟩ := Ideal.exists_minimalPrimes_le hs
  have h' := minimalPrime_of_open_comparison G.up (M.pure hd h₁) G.z₁ l₁ hP
    (G.up hP.1.1 hc (G.special i₀).2.2)
  rw [←RingHom.comap_ker]
  exact Ideal.map_le_iff_le_comap.mp (hP.1.2.trans (horiz P h' hc))

#print axioms horizontal

end Attach.Lifting
end BUFM.LLC
end


/- Source CJLimit.lean -/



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
    [Finite (ResidueField S)] {I : ℕ → Ideal S} (M : System V J I)
    {m : Ideal O} [IsHausdorff m O]

omit [IsDomain O] in
theorem specialized (hf : maximalIdeal S ≤ Ideal.comap f m)
    {x : V} {B : Matrix J J O} (h : StableAt f m M.act x B) :
    f.mapMatrix (M.op x) = B := by
  apply matrix_eq_of_precisions m
  intro k
  obtain ⟨n,⟨_,hn⟩,A,hA,he⟩ :=
    ((M.matches_op x k).and ((h k).filter_mono track_le)).exists
  rw [←hA,descend_proj] at hn
  rw [←he]
  have hmap : maximalIdeal S ^ k ≤ Ideal.comap f (m^k) := by
    rw [←Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf) k
  ext a b
  apply Ideal.Quotient.eq.mpr
  have hx := hmap (Ideal.Quotient.eq.mp (Matrix.ext_iff.mpr hn.symm a b))
  change f _ ∈ m^k at hx
  rw [map_sub] at hx
  exact hx

/-- The prescribed Hecke operators may be given just by tests at
independent finite levels. Only the distinguished words are tested. -/
theorem projected_constituent
    (h₀ : RingHom.ker M.op ≤ RingHom.ker t)
    (hb : t.comp (algebraMap S V) = f)
    (hf : maximalIdeal S ≤ Ideal.comap f m)
    (hP : Decomposition (fun _ ↦ i) P)
    (x : X → V) (a : X → Matrix J J O) (b : E → X → K)
    (ha : ∀ y, StableAt f m M.act (x y) (a y))
    (he : ∀ y e, P e * i.mapMatrix (a y) = b e y • P e) :
    ∃ e : E, ∀ y : X, b e y = i (t (x y)) := by
  apply constituent M.over_base h₀ hb hP x b
  intro y e
  rw [specialized M hf (ha y)]
  exact he y e

#print axioms projected_constituent

end Attach.Lifting
end BUFM.LLC
end


/- Source CJFrob.lean -/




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

open RawRing
variable {Γ B G ι : Type u} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S} (M N : System (RawRing S Γ B) J I)
    {D : Type u} [CommRing D] [IsDomain D] {m : Ideal D} [IsHausdorff m D]
    {p : Ideal O} [IsHausdorff p O] {L : Type u} {i₀ : L} {Z₁ Zχ : Ideal R}
    {C₁ C : L → Ideal R} {Cχ : Ideal R} {U : Ideal R → Prop} {d δ : ℕ}
    {π : S} {e₀ : R →+* D} {s : G → O} {q : X → ℕ} {u : X → Oˣ}
    {A : X → ℕ → Matrix J J O} {x : X → G}

/-- Horizontal lifting from one eigenline, possibly modulo the coefficient
prime, to the entire trace of a single constituent of the fixed level.
The distinguished words suffice on any dense set of Frobenius elements. -/
theorem lift_trace
    (a : S →+* R) (z : Γ → R)
    (hπ : Congruent (Ideal.span {π}) M.act N.act)
    (hσ : maximalIdeal S ≤ Ideal.comap (e₀.comp a) m)
    (v : J → D) (hv : v ≠ 0)
    (hFrame : ∀ n b, M.act n (frame b) = 0)
    (hEigen : ∀ g : Γ, EigenAt (e₀.comp a) m M.act
      (e₀.comp (readAt a z (fun _ : B ↦ 0))) v (symbol g))
    (hd : ringKrullDim S = d)
    (G₀ : Comparison i₀ Z₁ Zχ (RingHom.ker e₀) (C i₀) C₁ C Cχ
      (a π) U (d+δ))
    (h₁ : M.RelativeDimension (readAt a z (fun _ ↦ 0)) U δ)
    (hχ : N.RelativeDimension (readAt a z (fun _ ↦ 0)) U δ)
    (l₁ : ∀ P : Ideal R, P.IsPrime → U P → M.support (readAt a z (fun _ ↦ 0)) ≤ P → Z₁ ≤ P)
    (lχ : ∀ P : Ideal R, P.IsPrime → U P → N.support (readAt a z (fun _ ↦ 0)) ≤ P → Zχ ≤ P)
    (horiz : ∀ P ∈ Z₁.minimalPrimes, P ≤ C i₀ → P ≤ RingHom.ker e)
    (hf : maximalIdeal S ≤ Ideal.comap (e.comp a) p)
    (D₀ : FixedSpectrum ι i x q u A s) (hx : DenseRange x)
    (w : X → Γ)
    (ha : ∀ y, StableAt (e.comp a) p M.act (symbol (w y)) (normalizedFirst u A y))
    (s' : G → O) (h' : Continuous (i ∘ s')) (hz : ∀ y, e (z (w y)) = s' (x y)) :
    ∃ d : D₀.E, ∀ g : G, (D₀.r d g).trace = i (s' g) := by
  let j := readAt a z (fun _ : B ↦ 0)
  have h₀ : ∀ c, (e₀.comp j) (algebraMap S _ c) = (e₀.comp a) c := by
    intro c
    rw [RingHom.comp_apply,show j _ = _ from on_base _]
    rfl
  have hB : ∀ b, (e₀.comp j) (frame b) = 0 := by
    intro b
    rw [RingHom.comp_apply,show j _ = _ from on_frame _,map_zero]
  obtain ⟨E,hE,hv'⟩ := trace_eigen h₀ hFrame hB hEigen
  have hG : Comparison i₀ Z₁ Zχ (RingHom.ker e₀) (C i₀) C₁ C Cχ
      (j (algebraMap S _ π)) U (d+δ) := by
    rw [show j _ = _ from on_base _]
    exact G₀
  have hs := horizontal M N hπ _ hσ E hE v hv hv' hd hG h₁ hχ l₁ lχ horiz
  have hb : (e.comp j).comp (algebraMap S _) = e.comp a := by
    ext c : 1
    rw [RingHom.comp_apply,RingHom.comp_apply,show j _ = _ from on_base _]
    rfl
  obtain ⟨d,hd⟩ := projected_constituent M hs hb hf D₀.dec
    (fun y ↦ symbol (w y)) _ (fun d y ↦ (D₀.r d (x y)).trace) ha D₀.trace
  have hct : Continuous (D₀.r d) := continuous_matrix (D₀.cont d)
  refine ⟨d,fun g ↦ congrFun (hx.equalizer hct.matrix_trace h' ?_) g⟩
  funext y
  change (D₀.r d (x y)).trace = i (s' (x y))
  rw [hd,RingHom.comp_apply,show j _ = _ from on_trace _,hz]

#print axioms lift_trace

end Attach.Lifting
end BUFM.LLC
end

