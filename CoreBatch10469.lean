import CoreBatch10455
import CoreBatch10453
import CoreBatch10321


-- Positive.TheExtraPrimeAfterTheQuadraticRestrictionAndTheSymplecticLift
section



/-! # All blocks over the CM extension on the indicated polarized lattice -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]

variable [CharZero R.D] {E : Type u} [Field E] {e : FractionRing R.D →+* E}
    {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})
open Specialization
theorem odd_at_all_places {q : ℕ} {E' : Type u} [Field E'] [CharZero E']
    {j : FractionRing R.D →+* E'} (hp : p ≠ 2) (hn₀ : 2 ≤ n) (hc : RealLift φ c)
    (hf : SinglePrime.FullInertia F p)
    (hr : RealBase L) (hn : Nonreal N) (hd : Module.finrank L N = 2)
    (ha : (W.tower Q).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (ht : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x)
    (b : CoefficientsAt Y R) (m : OddIsometry P c W b.f b.κ w J)
    (h₀ : letI := matrixOrder (doubles V)
          InitialPeriods e b.κ (w.comp Q.emb))
    (hw : letI := matrixOrder (doubles V)
          A₀.realizes Q b.κ (w.comp Q.emb))
    (hb : letI := matrixOrder (doubles V)
          BlocksOver q (scalarExtension j w)) : PointAt q A₀ Y := by
  letI := matrixOrder (doubles V)
  obtain ⟨σ,B,x,t,hs,a,h₁,h₂⟩ := Y.odd_from_periods hp hn₀ hc hf hr hn hd ha ht b m h₀
  apply a.pointAt A₀ b h₁ h₂
  have h₃ := odd_centering (n := oddRankAny V) hp hs t
  rw [seedFactor_comp] at h₃
  apply InitialSource.with_blocks hw h₃ _ h₁.pairing (hb.restrict Q)
  refine ⟨B,1,IsLocallyConstant.const _,?_⟩
  rw [twist_re]
  change rebasis B (twist (w.comp Q.emb) (t.r.comp Q.emb)) = _
  rw [twist_pair,show t.r.comp Q.emb * 1 = t.r.comp Q.emb by ext g : 1; simp]
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ChoosingAnOddInitialPointWithTheWholeFurtherPrime
section




/-! # Initial points in the odd construction retaining a fresh prime at all prolongations -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]


open OrderedFlag
variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open Specialization
include E₀ in
theorem odd_with_blocks (G : Correspondence A₀) (D₀ : SymplecticConstruction A₀)
    (M : Approximation.{u}) (bad : Set ℕ) (hb' : bad.Finite) (hf : SinglePrime.FullInertia F p)
    (hp : p ≠ 2) (hn : 2 ≤ n) (hc : RealLift φ c) (hF : Module.finrank ℚ F = 1) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≠ p ∧ q ∉ bad ∧ PointAt q A₀.polarized.models Y := by
  letI := matrixOrder (doubles V)
  obtain ⟨a,b⟩ := rational_rank (V := V) hn
  have h₂ : 2 ≤ Fintype.card (doubles V) := by obtain ⟨i,hi⟩ := b; omega
  obtain ⟨hl,hm,hJ,hd⟩ := Y.rational_target hc hp
  rw [rational_multiplier] at hm
  obtain ⟨B,hB,hg,hb⟩ := Y.odd_avoidance
  obtain ⟨q,hq,hq₂,hqp,hbad,H⟩ := D₀.specialize_blocks E₀ M hp hF a b hl hm hJ hB hg hb'
  refine ⟨q,hq,hq₂,hqp,hbad,?_⟩
  cases H with
  | point W hr hw κ f h roots large w J u he ha hrep hform j T ht hs _ hblocks Z hT =>
    obtain ⟨N,_,_,_,_,_,Q,hi,hD,hQ,heps⟩ := hb _ W hw
    obtain ⟨hcm,E,_,e,h₀⟩ := ht.over_CM E₀ G hT hs Z h₂ Q hr hi hD
    exact Y.odd_at_all_places A₀.polarized.models hp hn hc hf hr hi hD hQ heps
      ⟨f,large,κ,h,roots⟩ (J:=J) ⟨he,ha,u,hrep,hform⟩ h₀ hcm hblocks
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Extended755.E204
section


/-! # The two embeddings determined by a split place. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

variable [IsGalois K L] (E : Arithmetic.{u}) (hs : SplitAt J v)

def branch (w : Fibre L v) : L →+* F v := Split.branch E hs w.property

def reverse (w : Fibre L v) : F w.val ≃+* F v := Split.reverse E hs w.property

theorem branch_mem (w : Fibre L v) (a : OK L) :
    a ∈ w.val.val ↔ ¬ IsUnit ((Split.iso E hs w.property).symm (incl w.val.val a)) := by
  have he := Split.incl_mem w.val 1 a
  rw [pow_one,pow_one] at he
  rw [← he,isUnit_map_iff]
  rfl

theorem branch_injective : Function.Injective (branch E hs) := by
  intro w r e
  apply Subtype.ext
  apply Subtype.ext
  ext a
  have he := DFunLike.congr_fun e (algebraMap (OK L) L a)
  unfold branch at he
  rw [Split.branch_int,Split.branch_int,into_inj.eq_iff] at he
  rw [branch_mem E hs w,branch_mem E hs r,he]

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

variable [IsGalois K L] (E : Arithmetic.{u}) (hs : SplitAt J v)

include E hs in
theorem companion (hd : finrank K L = 2) (w : Fibre L v) :
    ∃ r : Fibre L v, r ≠ w ∧ ∀ s : Fibre L v, s ≠ w → s = r := by
  obtain ⟨e,_⟩ := SplitAt.enumerate E hs hd
  obtain ⟨i,rfl⟩ := e.surjective w
  have h : ∃ j : Fin 2, j ≠ i ∧ ∀ k, k ≠ i → k = j := by
    revert i
    decide
  obtain ⟨j,hj,hu⟩ := h
  refine ⟨e j,fun he ↦ hj (e.injective he),?_⟩
  intro s h
  obtain ⟨k,rfl⟩ := e.surjective s
  exact congrArg e (hu k (fun he ↦ h (congrArg e he)))

theorem other_branch (hd : finrank K L = 2) (hn : c ≠ 1)
    {w r : Fibre L v} (h : r ≠ w) :
    branch E hs r = (branch E hs w).comp c.toRingEquiv.toRingHom := by
  apply (Nonsplit.two_embeddings hd c hn _ _ ?_).resolve_left
  · exact fun he ↦ h (branch_injective E hs he)
  exact (Split.extends_base E hs r.property).trans (Split.extends_base E hs w.property).symm

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E205
section


/-! # Transport of integral matrices to the completion at a split prolongation. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

variable [IsGalois K L] (E : Arithmetic.{u}) (hs : SplitAt J v)

theorem reverse_int (w : Fibre L v) (x : F w.val) :
    reverse E hs w x ∈ integers v ↔ x ∈ integers w.val := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨Split.iso E hs w.property b, (reverse E hs w).injective ?_⟩
    unfold reverse
    rw [Split.reverse_int, RingEquiv.symm_apply_apply]
    exact hb
  rintro ⟨a,rfl⟩
  exact ⟨_,(Split.reverse_int E hs w.property a).symm⟩

theorem forward_int (w : Fibre L v) (x : F v) :
    (reverse E hs w).symm x ∈ integers w.val ↔ x ∈ integers v := by
  rw [← reverse_int E hs w, RingEquiv.apply_symm_apply]

def forward (w : Fibre L v) : GL ι (F v) →* GL ι (F w.val) :=
  GeneralLinearGroup.map (reverse E hs w).symm.toRingHom

theorem forward_level (w : Fibre L v) (x : GL ι (F v)) :
    throughout (forward E hs w x) ↔ throughout x := by
  unfold throughout
  rw [← map_inv]
  exact and_congr
    (forall_congr' fun i ↦ forall_congr' fun j ↦ forward_int E hs w (x.val i j))
    (forall_congr' fun i ↦ forall_congr' fun j ↦ forward_int E hs w ((x⁻¹).val i j))

theorem forward_rational (w : Fibre L v) (g : GL ι L) :
    forward E hs w (GeneralLinearGroup.map (branch E hs w) g) =
      GeneralLinearGroup.map (atField w.val) g :=
  Units.ext (Matrix.ext fun i j ↦ (reverse E hs w).symm_apply_apply (atField w.val (g.val i j)))

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E206
section


/-! # The transpose inverse on the second component at a split place. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

variable [IsGalois K L] (E : Arithmetic.{u}) (hs : SplitAt J v)

def orient (q w : Fibre L v) : GL ι (F v) →* GL ι (F v) :=
  if w = q then MonoidHom.id _ else Hermitian.dual.toMonoidHom

omit [IsGalois K L] in
theorem orient_level (q w : Fibre L v) (x : GL ι (F v)) :
    throughout (orient q w x) ↔ throughout x := by
  unfold orient
  split
  · exact Iff.rfl
  exact ⟨fun h ↦ ⟨fun i j ↦ h.2 j i,fun i j ↦ h.1 j i⟩,
    fun h ↦ ⟨fun i j ↦ h.2 j i,fun i j ↦ h.1 j i⟩⟩

include E hs in
theorem orient_companion (hd : finrank K L = 2) (q : Fibre L v)
    {w r : Fibre L v} (h : r ≠ w) (x : GL ι (F v)) (i j : ι) :
    (orient q r x).val j i = ((orient q w x)⁻¹).val i j := by
  obtain ⟨s,_,hu⟩ := companion E hs hd q
  unfold orient
  split_ifs with hr hw
  · exact (h (hr.trans hw.symm)).elim
  · rfl
  · rfl
  · exact (h ((hu r hr).trans (hu w (by assumption)).symm)).elim

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

variable [IsGalois K L] (E : Arithmetic.{u}) (hs : SplitAt J v)

theorem oriented_scalar (hd : finrank K L = 2) (hn : c ≠ 1)
    (q w : Fibre L v) (g : subgroup c.toRingEquiv ι) :
    orient q w (GeneralLinearGroup.map (branch E hs q) g.val) =
      GeneralLinearGroup.map (branch E hs w) g.val := by
  by_cases he : w = q
  · rw [orient,if_pos he,he]
    rfl
  rw [orient,if_neg he,other_branch E hs hd hn he]
  exact Hermitian.dual_unitary _ _

def switch (w r : Fibre L v) : Product L →+* F w.val :=
  (reverse E hs w).symm.toRingHom.comp
    ((reverse E hs r).toRingHom.comp (Pi.evalRingHom F r.val))

theorem switch_scalar (hd : finrank K L = 2) (hn : c ≠ 1)
    {w r : Fibre L v} (h : r ≠ w) (a : L) :
    switch E hs w r (principal L a) = atField w.val (c a) := by
  change (reverse E hs w).symm (branch E hs r a) = _
  rw [other_branch E hs hd hn h]
  exact (reverse E hs w).symm_apply_apply _

theorem switch_integral (w r : Fibre L v) (a : Product L) (ha : a ∈ integral L) :
    switch E hs w r a ∈ integers w.val :=
  (forward_int E hs w _).mpr ((reverse_int E hs r _).mpr (ha r.val))

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E207
section


/-! # Local coordinates at every unmarked place and their unitary relation. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

variable [IsGalois K L] (E : Arithmetic.{u}) (hs : SplitAt J v)

def split_matrix (q w : Fibre L v) : GL ι (F v) →* GL ι (F w.val) :=
  (forward E hs w).comp (orient q w)

theorem split_unitary (hd : finrank K L = 2) (q : Fibre L v) {w r : Fibre L v}
    (h : r ≠ w) (g : GL ι (F v)) (i j : ι) (a : Product L)
    (ha : a r.val = (split_matrix E hs q r g).val j i) :
    switch E hs w r a = ((split_matrix E hs q w g)⁻¹).val i j := by
  change (reverse E hs w).symm (reverse E hs r (a r.val)) = _
  rw [ha]
  change (reverse E hs w).symm
    (reverse E hs r ((reverse E hs r).symm ((orient q r g).val j i))) = _
  rw [RingEquiv.apply_symm_apply, orient_companion E hs hd q h]
  rfl

theorem split_level (q w : Fibre L v) (g : GL ι (F v)) :
    g ∈ (panel v).hyp ι ↔ throughout (split_matrix E hs q w g) :=
  (in_panel g).trans ((orient_level q w g).symm.trans (forward_level E hs w _).symm)

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

variable [IsGalois K L] (E : Arithmetic.{u}) (hs : SplitAt J v)

theorem spherical (hd : finrank K L = 2) (hn : c ≠ 1) (q : Fibre L v) :
    Nonempty (Coordinates v c
      (sphericalFactor c.toRingEquiv (placeTopology v) (branch E hs q) ι)) := by
  choose r hr _ using companion E hs hd
  refine ⟨⟨split_matrix E hs q,fun w ↦ switch E hs w (r w),?_,
    split_level E hs q,fun w ↦ switch_scalar E hs hd hn (hr w),
    fun w ↦ switch_integral E hs w (r w),?_⟩⟩
  · intro w g
    change forward E hs w (orient q w (GeneralLinearGroup.map (branch E hs q) g.val)) = _
    rw [oriented_scalar E hs hd hn,forward_rational]
  intro w g i j a ha
  exact split_unitary E hs hd q (hr w) g i j a (ha (r w))

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] (E : Arithmetic.{u}) (C : Catalogue S T)
    (A : Admissible J S ℓ) (hn : c ≠ 1)

theorem split_coordinates (hv : v ∉ S) (hs : SplitAt J v) :
    Nonempty (Coordinates v c (atSplit c C E A ι hn hv hs).M) :=
  spherical E hs A.degree hn ⟨_,Split.is_over (prime_above v).choose_spec J⟩

theorem unmarked_coordinates (hv : v ∉ S) :
    Nonempty (Coordinates v c (factors c C E A ι hn v).M) := by
  rw [factors,dif_neg hv]
  split
  · exact split_coordinates E C A hn hv _
  · exact inert_coordinates E C A hn _

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E208
section


/-! # Assembling the matrices of all local factors. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] {E : Arithmetic.{u}} {C : Catalogue S T}
    {A : Admissible J S ℓ}
    {D : Family E C A c ι}

def assemble (x : ∀ w : Place L, GL ι (F w)) : Matrix ι ι (Product L) :=
  Matrix.of (fun i j w ↦ (x w).val i j)

theorem assemble_one :
    assemble (1 : ∀ w : Place L, GL ι (F w)) = 1 := by
  ext i j w
  change (1 : Matrix ι ι (F w)) i j = _
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> rfl

theorem assemble_mul (x y : ∀ w : Place L, GL ι (F w)) :
    assemble (x*y) = assemble x * assemble y := by
  ext i j w
  change ((x w).val * (y w).val) i j = _
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_apply]
  rfl

def combine : (∀ w : Place L, GL ι (F w)) →* GL ι (Product L) where
  toFun x := ⟨assemble x,assemble x⁻¹,
    by rw [← assemble_mul,mul_inv_cancel,assemble_one],
    by rw [← assemble_mul,inv_mul_cancel,assemble_one]⟩
  map_one' := Units.ext assemble_one
  map_mul' x y := Units.ext (assemble_mul x y)

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] {E : Arithmetic.{u}} {C : Catalogue S T}
    {A : Admissible J S ℓ}
    {D : Family E C A c ι}

variable (P : ∀ v, Coordinates v c (D v).M)

def component (w : Place L) : D.bundle.H →* GL ι (F w) :=
  ((P (Reduction.below K w)).matrix ⟨w,rfl⟩).comp (D.bundle.ev _)

def action : D.bundle.H →* GL ι (Product L) :=
  combine.comp {
    toFun g w := component P w g
    map_one' := funext fun w ↦ map_one (component P w)
    map_mul' g h := funext fun w ↦ map_mul (component P w) g h }

def starOn : Product L →+* Product L where
  toFun a w := (P (Reduction.below K w)).reflect ⟨w,rfl⟩ a
  map_zero' := funext fun w ↦ map_zero ((P (Reduction.below K w)).reflect ⟨w,rfl⟩)
  map_one' := funext fun w ↦ map_one ((P (Reduction.below K w)).reflect ⟨w,rfl⟩)
  map_add' x y := funext fun w ↦ map_add ((P (Reduction.below K w)).reflect ⟨w,rfl⟩) x y
  map_mul' x y := funext fun w ↦ map_mul ((P (Reduction.below K w)).reflect ⟨w,rfl⟩) x y

theorem restrict_component (g : D.bundle.H) (w : Fibre L v) :
    component P w.val g = (P v).matrix w (D.bundle.ev v g) := by
  rcases w with ⟨w,rfl⟩
  rfl

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E209
section


/-! # The diagonal, conjugation and the integral subgroup in the product of completions. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] {E : Arithmetic.{u}} {C : Catalogue S T}
    {A : Admissible J S ℓ}
    {D : Family E C A c ι}

variable (P : ∀ v, Coordinates v c (D v).M)

theorem compatible : (model L).Compatible c.toRingEquiv.toRingHom (starOn P) where
  extends_scalar a := funext fun w ↦ (P (Reduction.below K w)).onScalar ⟨w,rfl⟩ a
  integral a h w := (P (Reduction.below K w)).preserves ⟨w,rfl⟩ a h

theorem unitary (g : D.bundle.H) : orthogonal (starOn P) (action P g) := by
  apply Matrix.ext
  intro i j
  funext w
  let v := Reduction.below K w
  refine (P v).unitary ⟨w,rfl⟩ (D.bundle.ev v g) i j ((action P g).val j i) ?_
  intro r
  exact congrArg (fun m : GL ι (F r.val) ↦ m.val j i) (restrict_component P g r)

theorem diagonal (g : subgroup c.toRingEquiv ι) :
    action P (D.diagonal g) = GeneralLinearGroup.map (principal L) g.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  funext w
  exact congrArg (fun m : GL ι (F w) ↦ m.val i j)
    ((P (Reduction.below K w)).rational ⟨w,rfl⟩ g)

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] {E : Arithmetic.{u}} {C : Catalogue S T}
    {A : Admissible J S ℓ}
    {D : Family E C A c ι}

variable (P : ∀ v, Coordinates v c (D v).M)

theorem finite_fibre (E : Arithmetic.{u}) (A : Admissible J S ℓ) (v : Place K) :
    Finite (Fibre L v) := by
  by_cases h : SplitAt J v
  · obtain ⟨e,_⟩ := h.enumerate E A.degree
    exact Finite.of_surjective e e.surjective
  let b := (Nonsplit.branch E A.degree (A.clean v) h).some
  exact Finite.of_surjective (fun _ : Unit ↦ (⟨b.place,b.above⟩ : Fibre L v))
    (fun w ↦ ⟨(),(only_place A.degree b w).symm⟩)

theorem level (g : D.bundle.H) (w : Fibre L v) :
    D.bundle.ev v g ∈ (D v).M.U ↔ throughout (component P w.val g) := by
  rw [restrict_component P g w]
  exact (P v).level w _

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] {E : Arithmetic.{u}} {C : Catalogue S T}
    {A : Admissible J S ℓ}
    {D : Family E C A c ι}

variable (P : ∀ v, Coordinates v c (D v).M)

theorem bounded_action (g : D.bundle.H) : (model L).bounded (action P g) := by
  apply bounded
  let S₀ := {v : Place K | D.bundle.ev v g ∉ (D v).M.U}
  have hs : S₀.Finite := eventually_cofinite.mp g.property
  have ht : ((fun w : Place L ↦ Reduction.below K w) ⁻¹' S₀).Finite := by
    apply hs.preimage'
    intro v _
    exact Set.finite_coe_iff.mp (finite_fibre E A v)
  filter_upwards [ht.eventually_cofinite_nmem] with w hw
  have hv : D.bundle.ev (Reduction.below K w) g ∈ (D (Reduction.below K w)).M.U :=
    not_not.mp hw
  exact (level P g (v:=Reduction.below K w) ⟨w,rfl⟩).mp hv

theorem base (g : D.bundle.H) (hg : (model L).imat (action P g).val)
    (hi : (model L).imat ((action P g)⁻¹).val) : g ∈ D.bundle.base := by
  intro v
  obtain ⟨w,hw,_⟩ := (D v).witness
  apply (level P g (v:=v) ⟨w,hw⟩).mpr
  exact ⟨fun i j ↦ hg i j w,fun i j ↦ hi i j w⟩

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E210
section


/-! # Finiteness of the class number for the definite unitary group. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] {E : Arithmetic.{u}} {C : Catalogue S T}
    {A : Admissible J S ℓ}
    {D : Family E C A c ι}

variable (P : ∀ v, Coordinates v c (D v).M)

theorem diagonal_range (z : GL ι L) (hz : orthogonal c.toRingEquiv.toRingHom z) :
    ∃ a ∈ D.Γ, action P a = GeneralLinearGroup.map (model L).embed z := by
  let g : subgroup c.toRingEquiv ι := ⟨z,Hermitian.membership.mpr hz.symm⟩
  exact ⟨D.diagonal g,⟨g,rfl⟩,diagonal P g⟩

include P in
theorem class_number [Nonempty ι] (hn : c ≠ 1) : D.classNumber := by
  let φ : L →+* ℂ := (Classical.arbitrary (InfinitePlace L)).embedding
  have hc : complexConjugation c.toRingEquiv.toRingHom :=
    Dwork.Hecke.conjugates_over_real A.real A.complex A.degree c hn
  exact ⟨D.bundle.base,D.bundle.base_compact,
    (model L).finite_classes (compatible P) hc φ (action P) D.Γ D.bundle.base
      (unitary P) (bounded_action P) (diagonal_range P) (base P)⟩

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] {E : Arithmetic.{u}} {C : Catalogue S T}
    {A : Admissible J S ℓ}
    {D : Family E C A c ι}

variable (P : ∀ v, Coordinates v c (D v).M)

/-- The definite class number statement used in the comparison theorem. -/
theorem class_numbers : ∀ (E : Arithmetic.{u}), ReferenceClassNumber E := by
  intro E K L _ _ _ _ _ _ J b ι _ _ _
  let D := canonical E (plain b.some.real) b.some.valid ι
  have h (v : Place K) : Nonempty (Coordinates v (involution b.some.valid) (D v).M) :=
    unmarked_coordinates E (plain b.some.real) b.some.valid
      (nontrivial b.some.valid) (v:=v) (fun h ↦ h)
  exact class_number (D:=D) (fun v ↦ (h v).some) (nontrivial b.some.valid)

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end
