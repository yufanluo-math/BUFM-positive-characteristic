import CoreBatch10004
import CoreBatch10005
import CoreBatch00248
import CoreBatch00751
import CoreBatch00306


-- Positive.ConjugateDenominators
section



/-! # Transport of the denominator test to a conjugate place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions
variable {w' : Place L}

theorem in_ring_test {x : L} (h : atField w x ∈ (into (O w)).range)
    {a b : OK L} (he : algebraMap (OK L) L a = algebraMap (OK L) L b * x)
    (n : ℕ) (hb : b ∈ w.val^n) : a ∈ w.val^n := by
  obtain ⟨z,hz⟩ := h
  apply_fun atField w at he
  rw [map_mul,atField_int,atField_int,← hz,← map_mul,into_inj.eq_iff] at he
  rw [← Split.incl_mem,he]
  exact Ideal.mul_mem_right _ _ ((Split.incl_mem w n b).mpr hb)

theorem relate [IsGalois K L] (h : Reduction.below K w = Reduction.below K w') :
    ∃ g : L ≃ₐ[K] L, ∀ a : OK L, ∀ n : ℕ, a ∈ w.val ^ n ↔
        Nonsplit.action g a ∈ w'.val ^ n := by
  haveI : (idealOf w).IsPrime := w.prop.1
  haveI : (idealOf w').IsPrime := w'.prop.1
  haveI : (idealOf w).LiesOver (idealOf (Reduction.below K w)) := ⟨rfl⟩
  haveI : (idealOf w').LiesOver (idealOf (Reduction.below K w)) := ⟨congrArg Subtype.val h⟩
  obtain ⟨a,ha⟩ := Ideal.exists_map_eq_of_isGalois (idealOf (Reduction.below K w))
    (idealOf w) (idealOf w') K L
  obtain ⟨g,rfl⟩ := (galRestrict (𝓞 K) K L (𝓞 L)).surjective a
  let f := galRestrict (𝓞 K) K L (𝓞 L) g
  refine ⟨g,fun x n ↦ ?_⟩
  have he : Nonsplit.action g x = f x := Subtype.ext (algebraMap_galRestrict_apply (B:=𝓞 L) (𝓞 K) g (show 𝓞 L from x)).symm
  rw [he]
  change x ∈ (idealOf w)^n ↔ f x ∈ (idealOf w')^n
  change Ideal.map f (idealOf w) = idealOf w' at ha
  rw [← ha,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f f.surjective]
  exact ⟨fun hx ↦ ⟨x,hx,rfl⟩,fun ⟨_,hy,hg⟩ ↦ f.injective hg ▸ hy⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.UnitaryDenominators
section



/-! # One integral branch at each downstairs place suffices for a unitary matrix -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

def boundedAt (w : Place L) (g : GL ι L) :=
  Integral (P:=panel w) (atField w) g

theorem entry_conjugate {g : subgroup c.toRingEquiv ι}
    (hb : boundedAt w g.val) (hd : finrank K L = 2) (hn : c ≠ 1) (i j : ι)
    (z : L ≃ₐ[K] L) : atField w (z (g.val.val i j)) ∈ (into (O w)).range := by
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  by_cases hz : z = 1
  · rw [hz]
    exact hb.1 i j
  have he : z = c := Dwork.Hecke.same_other (by
    rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hd]) hz hn
  have hi : g.val.inv j i = z (g.val.val i j) := by
    change (g.val⁻¹).val j i = _
    rw [membership.mp g.prop,he]
    rfl
  rw [← hi]
  exact hb.2 j i

theorem entry_integral (g : subgroup c.toRingEquiv ι)
    (hd : finrank K L = 2) (hn : c ≠ 1)
    (h : ∀ v : Place K, ∃ w : Place L, Reduction.below K w = v ∧ boundedAt w g.val)
    (i j : ι) : IsIntegral ℤ (g.val.val i j) := by
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  apply integral_of_test
  intro w a b he n hb
  obtain ⟨w',hw,hb'⟩ := h (Reduction.below K w)
  obtain ⟨z,hz⟩ := relate hw.symm
  apply (hz a n).mpr
  exact in_ring_test (entry_conjugate (g:=g) hb' hd hn i j z)
    ((congrArg z he).trans (map_mul z _ _)) n ((hz b n).mp hb)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SpecifiedSplitEmbedding
section




/-! # The integral test for the split coordinate at a specified prolongation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Completions
variable (E : Arithmetic.{u}) (hs : SplitAt J v)
    (hw : Reduction.below K w = v)

namespace Split
variable [IsGalois K L]
theorem branch_iff {a : L} :
    branch E hs hw a ∈ (into (O v)).range ↔ atField w a ∈ (into (O w)).range := by
  refine ⟨fun ⟨x,hx⟩ ↦ ?_,integral E hs hw⟩
  refine ⟨iso E hs hw x,(reverse E hs hw).injective ?_⟩
  rw [reverse_int,RingEquiv.symm_apply_apply]
  exact hx

theorem over_integral (g : GL ι L) :
    Integral (P:=panel v) (branch E hs hw) g ↔ boundedAt w g :=
  and_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ branch_iff E hs hw)
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ branch_iff E hs hw)

theorem in_standard (g : GL ι L) :
    GeneralLinearGroup.map (branch E hs hw) g ∈ (panel v).hyp ι ↔ boundedAt w g := by
  rw [← over_integral E hs hw]
  exact ⟨fun h ↦ ⟨Control.Panel.Place.hyp_entry h,
    Control.Panel.Place.hyp_entry (((panel v).hyp ι).inv_mem h)⟩,Integral.maps⟩

variable {l : RootIdeal K} (ha : Above l v)

def overRoot (J : FieldView K L) : Place L := (J.transfer_above ha).choose

omit [NumberField L] [IsGalois K L] in
theorem is_over (J : FieldView K L) : Reduction.below K (overRoot ha J) = v :=
  J.below_eq ha (J.transfer_above ha).choose_spec

def evaluate : L →+* (panel v).F := branch E hs (is_over ha J)

theorem eval_base : (evaluate E hs ha).comp (algebraMap K L) = atField v :=
  extends_base E hs _

end Split

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.DefiniteLocalData
section




/-! # A fixed family of prolongations and the two choices of reference level -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]

def rootAt (C : Catalogue S T) (v : Place K) (hv : v ∈ S) : RootIdeal K :=
  C.w (C.primes.symm ⟨v,hv⟩)

omit [NumberField K] in
theorem above (C : Catalogue S T) (v : Place K) (hv : v ∈ S) :
    Above (rootAt C v hv) v := by
  have h := C.above (C.primes.symm ⟨v,hv⟩)
  rw [Equiv.apply_symm_apply] at h
  exact h

omit [NumberField K] in
theorem agrees (C : Catalogue S T) (t : T) :
    rootAt C (C.primes t).val (C.primes t).prop = C.w t := by
  unfold rootAt
  rw [Subtype.coe_eta,Equiv.symm_apply_apply]

structure LocalData (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (c : L ≃ₐ[K] L) (ι : Type u) [Fintype ι] [LinearOrder ι] (v : Place K) where
  M : Factor c.toRingEquiv ι
  witness : ∃ w : Place L, Reduction.below K w = v ∧
    ∀ g, M.δ g ∈ M.U → boundedAt w g.val
  contains : v ∉ S → ∀ g, (∀ w : Place L, Reduction.below K w = v →
    boundedAt w g.val) → M.δ g ∈ M.U
  atS : ∀ hv : v ∈ S, Coordinate M (placeTopology v)
    (Split.evaluate E (A.split v hv) (above C v hv)) (OrdinaryGroup.full (panel v) ι 1)
  away : v ∉ S → ∀ hs : SplitAt J v, ∀ {w : RootIdeal K} (hw : Above w v),
    Coordinate M (placeTopology v) (Split.evaluate E hs hw) ((panel v).hyp ι)

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.DefiniteAtSplit
section


/-! # The specified Iwahori and hyperspecial factors at split primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


namespace Orientation
variable {F : Type u} [Field F] (σ : F ≃+* F)
    {P : Panel.Place.{u}} (D : PanelTopology P) (a b : F →+* P.F)
    (h : b ≠ a → b = a.comp σ.toRingHom)

def choose (a b : F →+* P.F) (h : b ≠ a → b = a.comp σ.toRingHom)
    (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Coordinate (sphericalFactor σ D a ι) D b (P.hyp ι) := by
  classical
  by_cases he : b = a
  · rw [he]
    exact unchanged _ _ _ _
  rw [h he]
  exact otherCoord _ _ _ _

end Orientation

variable (E C A c) (ι : Type u) [Fintype ι] [LinearOrder ι] (hn : c ≠ 1)

def atSource (hv : v ∈ S) : LocalData E C A c ι v where
  M := markedFactor c.toRingEquiv (placeTopology v)
    (Split.evaluate E (A.split v hv) (above C v hv)) ι
  witness := by
    let h := Split.is_over (above C v hv) J
    refine ⟨_,h,fun g hg ↦ (Split.in_standard E (A.split v hv) h g.val).mp ?_⟩
    exact OrdinaryGroup.below hg
  contains h := (h hv).elim
  atS _ := atLevel _ _ _ _
  away h := (h hv).elim

def atSplit (hv : v ∉ S) (hs : SplitAt J v) : LocalData E C A c ι v :=
  let l := (prime_above v).choose
  let hl : Above l v := (prime_above v).choose_spec
  let a := Split.evaluate E hs hl
  { M := sphericalFactor c.toRingEquiv (placeTopology v) a ι
    witness := ⟨_,Split.is_over hl J,fun g ↦ (Split.in_standard E hs (Split.is_over hl J) g.val).mp⟩
    contains := fun _ g h ↦ (Split.in_standard E hs (Split.is_over hl J) g.val).mpr
      (h _ (Split.is_over hl J))
    atS := fun h ↦ (hv h).elim
    away := by
      classical
      intro _ hs' w hw
      let b := Split.evaluate E hs' hw
      have he : b.comp (algebraMap K L) = a.comp (algebraMap K L) :=
        (Split.eval_base E hs' hw).trans (Split.eval_base E hs hl).symm
      exact Orientation.choose c.toRingEquiv (placeTopology v) a b
        (fun h ↦ (Nonsplit.two_embeddings A.degree c hn b a he).resolve_left h) ι }

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.DefiniteEverywhere
section


/-! # Construction of the reference factors at all finite places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


variable (E C A c) (ι : Type u) [Fintype ι] [LinearOrder ι] (hn : c ≠ 1)

def atInert (hs : ¬SplitAt J v) : LocalData E C A c ι v :=
  let b : Nonsplit.Branch J v := (Nonsplit.branch E A.degree (A.clean v) hs).some
  let h : ∀ x, atField b.place (c.toRingEquiv x) = b.conjugation (atField b.place x) := by
    have he := b.agrees A.degree c hn
    intro x
    exact (congrArg (atField b.place) (DFunLike.congr_fun he.symm x)).trans (b.equivariant x)
  { M := inertFactor (σ:=c.toRingEquiv) (τ:=b.conjugation)
      (placeTopology b.place) b.continuous_fraction_star (atField b.place) h ι
    witness := by
      refine ⟨_,b.above,fun g hg ↦ ?_⟩
      change GeneralLinearGroup.map (atField b.place) g.val ∈ (panel b.place).hyp ι at hg
      exact ⟨Panel.Place.hyp_entry hg,Panel.Place.hyp_entry (((panel b.place).hyp ι).inv_mem hg)⟩
    contains := fun _ _ hg ↦ Integral.maps (hg _ b.above)
    atS := fun hv ↦ (hs (A.split _ hv)).elim
    away := fun _ h ↦ (hs h).elim }

def factors (v : Place K) : LocalData E C A c ι v := by
  classical
  exact if hv : v ∈ S then atSource c C E A ι hv
    else if hs : SplitAt J v then atSplit c C E A ι hn hv hs
    else atInert c C E A ι hn hs

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.BoundedUnitaryMatrices
section


/-! # Archimedean row bounds and finiteness of the integral unitary matrices -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Dwork.Hecke

theorem row_norm {g : subgroup c.toRingEquiv ι}
    (hc : ActsAsConjugation (c.restrictScalars ℚ)) (φ : L →+* ℂ) (i : ι) :
    ∑ j, ‖φ (g.val.val i j)‖ ^ 2 = 1 := by
  have he : ∑ j, g.val.val i j * c (g.val.val i j) = 1 := by
    have h : (g.val.val * (g.val⁻¹).val) i i = (1 : Matrix ι ι L) i i :=
      congrArg (fun m : Matrix ι ι L ↦ m i i) g.val.val_inv
    rw [membership.mp g.prop,Matrix.one_apply_eq,Matrix.mul_apply] at h
    exact h
  apply_fun φ at he
  rw [map_sum,map_one] at he
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum,Complex.ofReal_one,← he]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [map_mul,show φ (c _) = _ from hc φ (g.val.val i j),Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem entry_bound (g : subgroup c.toRingEquiv ι)
    (hc : ActsAsConjugation (c.restrictScalars ℚ)) (i j : ι) (φ : L →+* ℂ) :
    ‖φ (g.val.val i j)‖ ≤ 1 := by
  have h : ‖φ (g.val.val i j)‖ ^ 2 ≤ 1 := by
    rw [← row_norm (g:=g) hc φ i]
    exact Finset.single_le_sum (f:=fun k ↦ ‖φ (g.val.val i k)‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  nlinarith

def bounded (K : Type u) [Field K] [NumberField K] [Algebra K L] (g : GL ι L) : Prop :=
  ∀ v : Place K, ∃ w : Place L, Reduction.below K w = v ∧ boundedAt w g

theorem finitely_many (hr : RealBase K) (hi : Nonreal L) (hd : finrank K L = 2)
    (hn : c ≠ 1) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    {g : subgroup c.toRingEquiv ι | bounded K g.val}.Finite := by
  let A := {x : L | IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ 1}
  have hf : A.Finite := Embeddings.finite_of_norm_le L ℂ 1
  let f (g : subgroup c.toRingEquiv ι) (i j : ι) := g.val.val i j
  have he : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Units.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j))
  have h : {a : ι → ι → L | ∀ i j, a i j ∈ A}.Finite :=
    Set.Finite.pi' (fun _ ↦ Set.Finite.pi' fun _ ↦ hf)
  refine (h.preimage he.injOn).subset (fun g hg i j ↦ ?_)
  exact ⟨entry_integral g hd hn hg i j,entry_bound g (conjugates_over_real hr hi hd c hn) i j⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.DefiniteDiagonal
section




/-! # The diagonal homomorphism into the restricted product of the local groups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Adeles
abbrev Family (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (c : L ≃ₐ[K] L) (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  ∀ v, LocalData E C A c ι v

theorem almost_bounded (g : GL ι L) :
    ∀ᶠ w in (cofinite : Filter (Place L)), boundedAt w g := by
  have h (A : Matrix ι ι L) : ∀ᶠ w : Place L in cofinite,
      ∀ i j, atField w (A i j) ∈ (into (O w)).range :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_integral _
  exact (h g.val).and (h g.inv)

theorem almost_all_fibres (K : Type u) [Field K] [NumberField K] [Algebra K L] (g : GL ι L) :
    ∀ᶠ v in (cofinite : Filter (Place K)), ∀ w : Place L,
      Reduction.below K w = v → boundedAt w g := by
  have h := (eventually_cofinite.mp (almost_bounded g)).image (Reduction.below K)
  filter_upwards [h.eventually_cofinite_nmem] with v hv w he
  by_contra hn
  exact hv ⟨w,hn,he⟩

namespace Family
variable (D : Family E C A c ι)

def bundle : Bundle (Place K) where
  G v := (D v).M.G
  K v := (D v).M.U
  op v := (D v).M.op
  cp v := (D v).M.cp

def diagonal : subgroup c.toRingEquiv ι →* D.bundle.H where
  toFun g := ⟨fun v ↦ (D v).M.δ g,by
    filter_upwards [A.finite.eventually_cofinite_nmem,almost_all_fibres K g.val] with v hv hg
    exact (D v).contains hv g hg⟩
  map_one' := D.bundle.eq fun v ↦ (map_one (D v).M.δ).trans (map_one (D.bundle.ev v)).symm
  map_mul' g h := D.bundle.eq fun v ↦ map_mul (D v).M.δ g h

theorem at_place (g) (v : Place K) :
    D.bundle.ev v (D.diagonal g) = (D v).M.δ g := rfl

end Family

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.DiscreteUnitaryImage
section


/-! # The rational subgroup is discrete and injects into each local factor -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Adeles

namespace Family
variable (D : Family E C A c ι)

theorem isolates_one {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (H U : Subgroup G) (ho : IsOpen (U : Set G))
    (h : ((H : Set G) ∩ (U : Set G)).Finite) : DiscreteTopology H := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let s := ((H : Set G) ∩ (U : Set G)) \ {1}
  have hc : IsClosed s := (h.subset Set.diff_subset).isClosed
  have he : {1} = (H.subtype ⁻¹' ((U : Set G) \ s)) := by
    ext x
    change x = 1 ↔ x.val ∈ U ∧ ¬((x.val ∈ H ∧ x.val ∈ U) ∧ x.val ≠ 1)
    constructor
    · rintro rfl
      exact ⟨U.one_mem,fun h ↦ h.2 rfl⟩
    rintro ⟨hx,hn⟩
    exact Subtype.ext (by_contra fun h ↦ hn ⟨⟨x.prop,hx⟩,h⟩)
  rw [he]
  exact (ho.sdiff hc).preimage continuous_subtype_val

abbrev Γ := D.diagonal.range

theorem separates (v : Place K) (g : D.bundle.H) (hg : g ∈ D.Γ) (he : D.bundle.ev v g = 1) :
    g = 1 := by
  obtain ⟨a,rfl⟩ := hg
  have h : (D v).M.δ a = 1 := he
  rw [(D v).M.inj (h.trans (map_one _).symm),map_one]

theorem finite_inter (hn : c ≠ 1) :
    ((D.Γ : Set D.bundle.H) ∩ (D.bundle.base : Set D.bundle.H)).Finite := by
  refine ((finitely_many A.real A.complex A.degree hn ι).image D.diagonal).subset ?_
  rintro _ ⟨⟨g,rfl⟩,hg⟩
  refine ⟨g,fun v ↦ ?_,rfl⟩
  obtain ⟨w,hw,h⟩ := (D v).witness
  exact ⟨w,hw,h g (hg v)⟩

theorem discrete (hn : c ≠ 1) : DiscreteTopology D.Γ :=
  isolates_one _ _ D.bundle.base_open (D.finite_inter hn)

end Family

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.FiniteClassesCompact
section



/-! # Finite class number gives a compact quotient of the finite adelic group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Adeles

namespace Family
variable (D : Family E C A c ι)

def finiteClasses : Prop :=
  ∃ s : Set D.bundle.H, s.Finite ∧ ∀ g, ∃ t ∈ s,
    ∃ k ∈ D.bundle.base, ∃ a ∈ D.Γ, g = k * t * a

theorem compact_quotient (h : D.finiteClasses) : CompactSpace (D.bundle.H ⧸ D.Γ) := by
  obtain ⟨s,hs,h⟩ := h
  let f (t k : D.bundle.H) : D.bundle.H ⧸ D.Γ := QuotientGroup.mk (k * t)
  have hc (t : D.bundle.H) : Continuous (f t) :=
    QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  have he : (Set.univ : Set (D.bundle.H ⧸ D.Γ)) =
      ⋃ t ∈ s, f t '' (D.bundle.base : Set D.bundle.H) := by
    symm
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨t,ht,k,hk,a,ha,rfl⟩ := h g
    exact Set.mem_iUnion₂.mpr ⟨t,ht,k,hk,(QuotientGroup.mk_mul_of_mem _ ha).symm⟩
  rw [← isCompact_univ_iff,he]
  exact hs.isCompact_biUnion (fun t _ ↦ D.bundle.base_compact.image (hc t))

def quotient (hn : c ≠ 1) (h : D.finiteClasses) : D.bundle.Uniform where
  Γ := D.Γ
  disc := D.discrete hn
  cocompact := D.compact_quotient h
  separates := D.separates

end Family

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ClassNumberAtBase
section


/-! # Passage from the arithmetic class number theorem to the chosen level -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Adeles

namespace Family
variable (D : Family E C A c ι)

/-- The finite-adelic assertion of Borel, Publ. Math. IHÉS 16 (1963), Theorem 5.1.
The compact subgroup is left unspecified, so that the statement requires no comparison
of a chosen integral model with the Iwahori conditions at the marked places. -/
def classNumber : Prop :=
  ∃ U : Subgroup D.bundle.H, IsCompact (U : Set D.bundle.H) ∧
  ∃ s : Set D.bundle.H, s.Finite ∧ ∀ g, ∃ t ∈ s, ∃ k ∈ U, ∃ a ∈ D.Γ, g = k * t * a

theorem to_base (h : D.classNumber) : D.finiteClasses := by
  obtain ⟨U,hU,s,hs,hh⟩ := h
  let openCoset (t : D.bundle.H) := {x : D.bundle.H | x * t⁻¹ ∈ D.bundle.base}
  have hop (t) : IsOpen (openCoset t) := D.bundle.base_open.preimage (continuous_mul_right t⁻¹)
  have hv : (U : Set D.bundle.H) ⊆ ⋃ t, openCoset t := by
    intro k _
    exact Set.mem_iUnion.mpr ⟨k,show k * k⁻¹ ∈ D.bundle.base by
      rw [mul_inv_cancel]; exact D.bundle.base.one_mem⟩
  obtain ⟨f,hf⟩ := hU.elim_finite_subcover openCoset hop hv
  refine ⟨_,(f.finite_toSet.prod hs).image (fun z ↦ z.1 * z.2),fun g ↦ ?_⟩
  obtain ⟨t,ht,k,hk,a,ha,rfl⟩ := hh g
  obtain ⟨r,hr,h⟩ := Set.mem_iUnion₂.mp (hf hk)
  exact ⟨_,⟨(r,t),⟨hr,ht⟩,rfl⟩,k * r⁻¹,h,a,ha,by
    change k*t*a = k*r⁻¹*(r*t)*a
    rw [← mul_assoc,inv_mul_cancel_right]⟩

end Family

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.TransportingAnOrientedCoordinateThroughEqualityOfEmbeddings
section



/-! # The opposite chart respects the matrix reindexing -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open ChangeBasis
variable {κ : Type u} [Fintype κ] [LinearOrder κ]

theorem reindex_second {F : Type u} [Field F] (σ : F ≃+* F)
    {P : Panel.Place.{u}} (D : PanelTopology P) (a : F →+* P.F)
    (e : ι ≃ κ) (g : GL ι P.F) :
    (otherCoord σ D a κ).e (gl e P.F g) = gl e P.F ((otherCoord σ D a ι).e g) := by
  apply Units.ext
  rfl

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.AChangeOfCoordinatesOnTheLocalDataOfTheDefiniteGroup
section



/-! # Conditions on one local change including all split coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open ChangeBasis
variable {κ : Type u} [Fintype κ] [LinearOrder κ]

structure Reindex (e : ι ≃ κ) (U : LocalData E C A c ι v) (V : LocalData E C A c κ v) where
  toMul : U.M.G ≃* V.M.G
  cont : Continuous toMul
  back : Continuous toMul.symm
  compact : ∀ g, toMul g ∈ V.M.U ↔ g ∈ U.M.U
  rational : ∀ g, toMul (U.M.δ g) = V.M.δ (unitary e c.toRingEquiv g)
  split : ∀ (hv : v ∉ S) (hs : SplitAt J v) {w : RootIdeal K} (hw : Above w v) (g : U.M.G),
    (V.away hv hs hw).e (toMul g) = gl e (panel v).F ((U.away hv hs hw).e g)

def changeInert (e : ι ≃ κ) (hn : c ≠ 1) (hs : ¬SplitAt J v) :
    Reindex e (atInert c C E A ι hn hs) (atInert c C E A κ hn hs) := by
  let b := (Nonsplit.branch E A.degree (A.clean v) hs).some
  letI := (placeTopology b.place).top
  refine ⟨unitary e b.conjugation,continuous_unitary e b.conjugation,
    continuous_unitary e.symm b.conjugation,fun g ↦ ?_,fun g ↦ ?_, fun _ h ↦ (hs h).elim⟩
  · exact hyp (panel b.place) e g.val
  · rfl

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ReindexingTheTwoOrientationsOfASphericalFactor
section


/-! # Commutation before specializing the two field embeddings -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open ChangeBasis
variable {κ : Type u} [Fintype κ] [LinearOrder κ]

namespace Orientation
variable {F : Type u} [Field F] (σ : F ≃+* F)
    {P : Panel.Place.{u}} (D : PanelTopology P) (a b : F →+* P.F)
    (h : b ≠ a → b = a.comp σ.toRingHom)

theorem both (h : b ≠ a → b = a.comp σ.toRingHom) (e : ι ≃ κ) (g : GL ι P.F) :
    (choose σ D a b h κ).e (gl e P.F g) =
      gl e P.F ((choose σ D a b h ι).e g) := by
  by_cases he : b = a
  · subst b
    simp only [choose,dif_pos rfl]
    rfl
  · have hb := h he
    subst b
    simp only [choose,dif_neg he]
    exact reindex_second σ D a e g

end Orientation

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ReindexingBothEmbeddingsAtASplitFinitePlace
section



/-! # Both orientations of the spherical isomorphism commute with reindexing -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open ChangeBasis
variable {κ : Type u} [Fintype κ] [LinearOrder κ]

def changeSplit (e : ι ≃ κ) (hn : c ≠ 1) (hv : v ∉ S) (hs : SplitAt J v) :
    Reindex e (atSplit c C E A ι hn hv hs) (atSplit c C E A κ hn hv hs) := by
  letI := (placeTopology v).top
  refine ⟨gl e (panel v).F,continuous_gl e,continuous_gl e.symm,hyp (panel v) e,
    fun _ ↦ rfl, ?_⟩
  intro _ hs' w hw g
  let a := Split.evaluate E hs (prime_above v).choose_spec
  let b := Split.evaluate E hs' hw
  have he : b.comp (algebraMap K L) = a.comp (algebraMap K L) :=
    (Split.eval_base E hs' hw).trans (Split.eval_base E hs (prime_above v).choose_spec).symm
  exact Orientation.both c.toRingEquiv (placeTopology v) a b
    (fun h ↦ (Nonsplit.two_embeddings A.degree c hn b a he).resolve_left h) e g

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.TheSplitCoordinateDependsOnlyOnTheUpperEmbedding
section


/-! # Orientation of a split coordinate at a specified upper embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


variable (E C A c) (ι : Type u) [Fintype ι] [LinearOrder ι] (hn : c ≠ 1)


open scoped Classical
namespace Orientation
variable {F : Type u} [Field F] {P : Panel.Place} (σ : F ≃+* F)
  (D : PanelTopology P) (a b : F →+* P.F)

theorem same {b' : F →+* P.F} (h : b ≠ a → b = a.comp σ.toRingHom)
    (h' : b' ≠ a → b' = a.comp σ.toRingHom) (hb : b = b') :
    (choose σ D a b h ι).e = (choose σ D a b' h' ι).e := by
  subst b'
  rfl

end Orientation

theorem branch_same (hs : SplitAt J v) {x y : Place L}
    (hx : Reduction.below K x = v) (hy : Reduction.below K y = v) (he : x = y) :
    Split.branch E hs hx = Split.branch E hs hy := by
  subst y
  rfl

theorem eval_same (hs : SplitAt J v) {w w' : RootIdeal K} (hw : Above w v)
    (hw' : Above w' v) (he : Split.overRoot hw J = Split.overRoot hw' J) :
    Split.evaluate E hs hw = Split.evaluate E hs hw' :=
  branch_same E hs _ _ he

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end
