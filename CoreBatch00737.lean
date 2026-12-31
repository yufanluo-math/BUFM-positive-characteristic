import CoreBatch00734
import CoreBatch00733
import CoreBatch00198
import CoreBatch00201
import CoreBatch00202
import CoreBatch00726
import BUFM.PrincipalDepth
import BUFM.QuadraticSign
import BUFM.OpenAvoidance
import BUFM.ResidualCut
import Mathlib.Data.Rat.Lemmas


-- Positive.LiftSplitPlace
section



/-! # An identical copy of the local degree at each lift of a split place -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

variable [IsGalois L A] {m : ℕ}

def SplitAt (R : FieldView L A) (v : Place L) : Prop :=
  ∀ l, Above l v → decomp l ≤ R.emb.range

omit [Fact p.Prime] in
theorem SplitAt.enumerate (E : Arithmetic.{u}) (h : SplitAt R v)
    (hm : Module.finrank L A = m) :
    ∃ e : Fin m ≃ Fibre A v, ∀ j, Sites.degree (e j).val = Sites.degree v := by
  classical
  obtain ⟨l,hl⟩ := prime_above v
  have hs := split_size E R hl (h _ hl)
  haveI := Nat.finite_of_card_ne_zero (hs.trans_ne Module.finrank_pos.ne')
  letI := Fintype.ofFinite (Fibre A v)
  let e : Fin m ≃ Fibre A v := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hs,hm])
  exact ⟨e,fun j ↦ split_degree E R hl (e j).property (h _ hl)⟩

omit [IsGalois L A] [Fact p.Prime] in
theorem lift_prime (x : atPrime L p) (y : Fibre A x.val) : y.val ∈ atPrime A p := by
  apply (FieldView.residue_below (F := L) y.val p).mp
  rw [y.property]
  exact x.property

end Completions

end BUFM.PositiveBG

end
end


-- Positive.SplitCopies
section


/-! # Realization of all repeated degree lists by a single split extension -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

variable {m : ℕ}

omit [Fact p.Prime] in
theorem split_equiv (e : ∀ v : atPrime L p, Fin m ≃ Fibre A v.val) :
    ∃ w : Fin m × atPrime L p ≃ atPrime A p,
      ∀ j v, (w (j,v)).val = (e v j).val := by
  let f := fun a : Fin m × atPrime L p ↦
    (⟨(e a.2 a.1).val,lift_prime a.2 (e a.2 a.1)⟩ : atPrime A p)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,v⟩ ⟨j,w⟩ h
      have he : (e v i).val = (e w j).val := congrArg (fun x : atPrime A p ↦ x.val) h
      have ht : v = w := Subtype.ext ((e v i).property.symm.trans
        ((congrArg (Reduction.below L) he).trans (e w j).property))
      subst w
      exact Prod.ext ((e v).injective (Subtype.ext he)) rfl
    intro y
    let v : atPrime L p := ⟨Reduction.below L y.val,
      (FieldView.residue_below y.val p).mpr y.property⟩
    obtain ⟨i,hi⟩ := (e v).surjective ⟨y.val,rfl⟩
    exact ⟨(i,v),Subtype.ext (congrArg (fun z : Fibre A v.val ↦ z.val) hi)⟩
  exact ⟨Equiv.ofBijective f hf,fun _ _ ↦ rfl⟩

theorem split_copies [IsGalois L A] (E : Arithmetic.{u}) (R : FieldView L A)
    (h : ∀ v : atPrime L p, SplitAt R v.val) (hm : Module.finrank L A = m) :
    Sites.Copies m (primeDegree A p) := by
  classical
  choose e he using fun v ↦ (h v).enumerate E hm
  obtain ⟨w,hw⟩ := split_equiv e
  letI := (atPrime_finite L p).fintype
  let k := Fintype.card (atPrime L p)
  let u := (Fintype.equivFin (atPrime L p)).symm
  refine ⟨k,((Equiv.refl _).prodCongr u).trans w,fun i j b ↦ ?_⟩
  change Sites.degree (w (i,u b)).val = Sites.degree (w (j,u b)).val
  rw [hw,hw,he,he]

end Completions

end BUFM.PositiveBG

end
end


-- Positive.SolublePrescription
section




/-! # Two prescribed-completion theorems as explicit external inputs -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

def RealBase (L : Type u) [Field L] := ∀ (ψ : L →+* ℂ) (x : L), star (ψ x) = ψ x

/-- Equality of the subgroups in each decomposition group says that
the completions are the prescribed Galois extensions. A change of
prolongation does not affect the condition, since each T v is normal. -/
def Prescribed (R : FieldView L A) (S : Set (Place L))
    (T : Place L → OpenNormalSubgroup (GK L)) : Prop :=
  ∀ v ∈ S, ∀ l, Above l v → ∀ g ∈ decomp l,
    g ∈ R.emb.range ↔ g ∈ (T v).toSubgroup

/-- The totally real specializations of BLGGT, Annals of Mathematics
179 (2014), Lemmas A.2.1 and A.2.2. Real places are required to split.
The local input at a finite place is the extension cut out on the
decomposition group by the indicated open normal subgroup. -/
structure SolubleLaws.{a} : Prop where
  localize : ∀ (L : Type a) [Field L] [NumberField L], RealBase L →
    ∀ B : AlgebraicField L, FiniteDimensional L B → IsGalois L B →
    ∀ S : Set (Place L), S.Finite → ∀ T : Place L → OpenNormalSubgroup (GK L),
    ∃ (A : Type a) (_ : Field A) (_ : NumberField A) (_ : Algebra L A)
      (_ : IsGalois L A) (R : FieldView L A), IsSolvable (A ≃ₐ[L] A) ∧
      RealBase A ∧ R.subfield.fieldRange ⊓ B = ⊥ ∧ Prescribed R S T
  cyclic : ∀ (A : Type a) [Field A] [NumberField A], RealBase A →
    ∀ B : AlgebraicField A, FiniteDimensional A B → IsGalois A B →
    ∀ S : Set (Place A), S.Finite → ∀ m : ℕ, 0 < m →
    ∃ (K : Type a) (_ : Field K) (_ : NumberField K) (_ : Algebra A K)
      (_ : IsGalois A K) (V : FieldView A K), IsCyclic (K ≃ₐ[A] K) ∧
      Module.finrank A K = m ∧ RealBase K ∧ V.subfield.fieldRange ⊓ B = ⊥ ∧
      ∀ v ∈ S, SplitAt V v

end Completions

end BUFM.PositiveBG

end
end


-- Positive.PrescribedDegree
section


/-! # Deriving the local degrees and congruences from equality of local subgroups -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

variable {y : Place A} {m : RootIdeal A}

omit [Fact p.Prime] [NumberField L] [NumberField A] in
theorem Prescribed.relindex (h : Prescribed R S T) (hv : v ∈ S) (hl : Above l v) :
    R.emb.range.relindex (decomp l) = (T v).toSubgroup.relindex (decomp l) := by
  have he : R.emb.range.subgroupOf (decomp l) = (T v).toSubgroup.subgroupOf (decomp l) :=
    Subgroup.ext fun g ↦ h _ hv _ hl _ g.property
  rw [Subgroup.relindex,Subgroup.relindex,he]

omit [Fact p.Prime] in
theorem Prescribed.degree [IsGalois L A] (h : Prescribed R S T) (E : Arithmetic.{u})
    (hv : v ∈ S) (hl : Above l v) (hy : Reduction.below L y = v) :
    Sites.degree y = Sites.degree v * (T v).toSubgroup.relindex (decomp l) := by
  rw [galois_degree E R hl hy,h.relindex hv hl]

omit [Fact p.Prime] in
theorem Prescribed.trivialOn (h : Prescribed R S T)
    (hy : Reduction.below L y ∈ S) (hm : Above m y) :
    TrivialOn R m (T (Reduction.below L y)) := fun g hg ↦
  (h _ hy _ (R.above_below hm) _ (R.decomp_down hg)).mp ⟨g,rfl⟩

omit [Fact p.Prime] in
theorem Prescribed.lower [IsGalois L A] (h : Prescribed R S T) (E : Arithmetic.{u})
    (ht : ∀ v ∈ S, LargeOn (T v) S t) (hy : Reduction.below L y ∈ S) :
    t ≤ Sites.degree y := by
  obtain ⟨l,hl⟩ := prime_above (Reduction.below L y)
  rw [h.degree E hy hl rfl]
  exact (ht _ hy _ hy _ hl).trans (Nat.le_mul_of_pos_left _ (degree_positive _))

end Completions

end BUFM.PositiveBG

end
end


-- Positive.OrderOfChoices
section



/-! # Freezing the p-adic fields before imposing the old residue congruences -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

open Sites

structure Targets (U : OpenNormalSubgroup (GK L)) (S : Set (Place L))
    (T : Place L → OpenNormalSubgroup (GK L)) (p t D b h : ℕ) [Fact p.Prime] : Prop where
  small : ∀ v, (T v).toSubgroup ≤ U.toSubgroup
  large : ∀ v ∈ S, LargeOn (T v) S t
  roots : ∀ v, Precision (T v) p 2
  upper : ∀ v ∈ S, Primes.below v = p → degree v * (T v).toSubgroup.index ≤ D
  old : ∀ v, Primes.below v ≠ p → Precision (T v) p (b+h)

theorem choose_targets (E : Arithmetic.{u}) (hf : S.Finite) (U : OpenNormalSubgroup (GK L))
    (p t n b₀ h : ℕ) [Fact p.Prime] :
    ∃ D b, b₀ ≤ b ∧ Control.sizeBound p D n ≤ b ∧ ∃ T, Targets U S T p t D b h := by
  obtain ⟨W,hW,hw⟩ := uniformly U hf (E.fields.frobenius L) t
  obtain ⟨P,hP,hp⟩ := refine_level W p 2
  obtain ⟨D,hD⟩ := (hf.image (fun v ↦ degree v * P.toSubgroup.index)).exists_le
  let b := max b₀ (Control.sizeBound p D n)
  obtain ⟨B,hB,hq⟩ := refine_level P p (b+h)
  let T := fun v : Place L ↦ if Primes.below v = p then P else B
  have ht (v : Place L) : (T v).toSubgroup ≤ P.toSubgroup := by
    dsimp [T]
    split
    · exact le_rfl
    exact hB
  refine ⟨D,b,le_max_left _ _,le_max_right _ _,T,fun v ↦ (ht v).trans (hP.trans hW),
    fun v _ ↦ hw.mono ((ht v).trans hP) (finite_index _),fun v g hg ↦ hp _ (ht v hg),?_,?_⟩
  · intro v hv he
    rw [show T v = P from if_pos he]
    exact hD _ (Set.mem_image_of_mem _ hv)
  intro v hv
  rwa [show T v = B from if_neg hv]

end Completions

end BUFM.PositiveBG

end
end


-- Positive.LocalSpecification
section



/-! # The local specification is stable under completely split base change -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

open CutAt Sites
variable {D h : ℕ}

structure Specification (R : FieldView L A) (U : OpenNormalSubgroup (GK L))
    (d : Set ℕ) (p t D b h : ℕ) [Fact p.Prime] : Prop where
  small : LocallySplit R U d
  large : ∀ v ∈ atField A d, t ≤ degree v
  upper : ∀ v ∈ atField A d, Primes.below v = p → degree v ≤ D
  roots : ∀ v ∈ atField A d, ∀ l, Above l v → ∀ g ∈ decomp l,
    toZModPow 2 (cyclotomic A p g) = 1
  old : ∀ v ∈ atField A d, Primes.below v ≠ p → ∀ l, Above l v → ∀ g ∈ decomp l,
    toZModPow (b+h) (cyclotomic A p g) = 1

theorem Targets.specialize [IsGalois L A] (a : Targets U (atField L d) T p t D b h)
    (E : Arithmetic.{u}) (w : Prescribed R (atField L d) T) :
    Specification R U d p t D b h := by
  refine ⟨?_,fun _ hy ↦ w.lower E a.large ((down L _).mpr hy),?_,?_,?_⟩
  · intro y hy m hm g hg
    exact a.small _ (w.trivialOn ((down L y).mpr hy) hm _ hg)
  · intro y hy he
    obtain ⟨l,hl⟩ := prime_above (Reduction.below L y)
    have hs := (down L y).mpr hy
    rw [w.degree E hs hl rfl]
    let H := T (Reduction.below L y)
    haveI : H.toSubgroup.Normal := H.isNormal'
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (finite_index H)
      (H.toSubgroup.relindex_dvd_index_of_normal _))).trans
        (a.upper _ hs ((same L y).trans he))
  · intro y hy m hm g hg
    exact (a.roots _).inherit (w.trivialOn ((down L y).mpr hy) hm) hg
  intro y hy he m hm g hg
  exact (a.old _ (by rw [same]; exact he)).inherit (w.trivialOn ((down L y).mpr hy) hm) hg

end Completions

end BUFM.PositiveBG

end
end


-- Positive.SpecificationTower
section


/-! # Persistence of all prescribed local conditions along the split step -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

open CutAt Sites
variable {D h : ℕ}

omit [NumberField L] in
theorem Specification.tower [IsGalois A K] (a : Specification R U d p t D b h)
    (E : Arithmetic.{u}) (V : FieldView A K) (hs : ∀ v ∈ atField A d, SplitAt V v) :
    Specification (R.tower V) U d p t D b h := by
  have eq (v : Place K) (hv : v ∈ atField K d) : degree v = degree (Reduction.below A v) := by
    obtain ⟨l,hl⟩ := prime_above (Reduction.below A v)
    exact split_degree E V hl rfl (hs _ ((down A v).mpr hv) _ hl)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv l hl g hg
    rw [← R.tower_emb]
    exact a.small _ ((down A v).mpr hv) _ (V.above_below hl) _ (V.decomp_down hg)
  · intro v hv
    rw [eq v hv]
    exact a.large _ ((down A v).mpr hv)
  · intro v hv he
    rw [eq v hv]
    exact a.upper _ ((down A v).mpr hv) ((same A v).trans he)
  · intro v hv l hl g hg
    change toZModPow 2 (epsilon K p g).val = 1
    rw [← V.cyclotomic]
    exact a.roots _ ((down A v).mpr hv) _ (V.above_below hl) _ (V.decomp_down hg)
  intro v hv he l hl g hg
  change toZModPow (b+h) (epsilon K p g).val = 1
  rw [← V.cyclotomic]
  exact a.old _ ((down A v).mpr hv) (by rw [same]; exact he) _
    (V.above_below hl) _ (V.decomp_down hg)

end Completions

end BUFM.PositiveBG

end
end


-- Positive.SpecificationPrimes
section




/-! # Recovery of the root fields and the norms at the auxiliary tame places -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

open CutAt Sites
variable {D h : ℕ}


open CyclicUnits
variable (a : Specification R U d p t D b h)

omit [NumberField L] in
include a in
theorem Specification.mu (y : Place A) (hy : y ∈ atField A d) {m : RootIdeal A} (hm : Above m y)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ 2) :
    ∃ z : AlgebraicClosure A, IsPrimitiveRoot z (p^k) ∧ ∀ g ∈ decomp m, actOn g z = z := by
  obtain ⟨z,hz⟩ := integral_root A p k
  haveI : Fact (1 < p^k) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'⟩
  refine ⟨z.val,hz.map_of_injective (f := (OK (AlgebraicClosure A)).subtype)
    Subtype.val_injective,fun g hg ↦ ?_⟩
  have he : toZModPow k (epsilon A p g).val = 1 :=
    one_iff.mpr ((pow_dvd_pow _ hk').trans (one_iff.mp (a.roots y hy m hm g hg)))
  exact (root_action g hz).trans (by rw [he,ZMod.val_one,pow_one])

omit [NumberField L] in
include a in
theorem Specification.congruence (E : Arithmetic.{u})
    {J : Type u} [Fintype J] (X : Catalogue (atField A d) J) : DeepOld X p b h := by
  intro i
  let y := (X.primes i).val
  have hy : Primes.below y ≠ p := below_ne.mpr (is_over_old i)
  obtain ⟨g,hg⟩ := E.fields.frobenius A _ _ (X.above i)
  have he := a.old _ (X.primes i).property hy _ (X.above i) g (frob_decomp hg)
  have hc : cyclotomic A p g = Primes.norm y := frobenius_law A p ⟨_,_,_,hg⟩ hy
  rw [hc,map_natCast] at he
  have hp : 1 ≡ Primes.norm y [MOD p^(b+h)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one,he])
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (positive_norm y).le).mp hp
  exact ⟨k,by rw [← hk,Nat.add_sub_of_le (positive_norm y).le]⟩

end Completions

end BUFM.PositiveBG

end
end


-- Positive.LiftAvoidance
section


/-! # A finite Galois field of avoidance before the split step -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

open Sites
variable {D h : ℕ}


open IntermediateField
omit [Fact p.Prime] in
theorem next_avoidance (R : FieldView L A) (hB : FiniteDimensional L B) :
    ∃ C : AlgebraicField A, FiniteDimensional A C ∧ IsGalois A C ∧ ∀ x ∈ B, R.e x ∈ C := by
  obtain ⟨C,hc,_,he⟩ := R.enlarge hB
    (show FiniteDimensional A (⊥ : AlgebraicField A) from inferInstance)
  let C' := normalClosure A C (AlgebraicClosure A)
  haveI : FiniteDimensional A C' := by unfold C'; infer_instance
  haveI : IsGalois A C' := by unfold C'; infer_instance
  exact ⟨C',inferInstance,inferInstance,fun x hx ↦ le_normalClosure C (he x hx)⟩

end Completions

end BUFM.PositiveBG

end
end


-- Positive.SolubleTower
section



/-! # The final real base as a soluble Galois step followed by a cyclic step -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

open CutAt Sites
variable {D h : ℕ}


/-- A certificate that a chosen real extension is a tower of the two
types used in soluble base change. It makes no normality assertion for
the composite. -/
inductive TwoSteps {L K : Type u} [Field L] [Field K] [Algebra L K] (V : FieldView L K) : Prop
  | via {A : Type u} [Field A] [NumberField A] [Algebra L A] [Algebra A K]
      [IsScalarTower L A K] [IsGalois L A] [IsGalois A K]
      (Y : FieldView L A) (Z : FieldView A K) (hr : RealBase A)
      (h₁ : IsSolvable (A ≃ₐ[L] A)) (h₂ : IsCyclic (K ≃ₐ[A] K)) (he : Y.tower Z = V)

structure Outcome (B : AlgebraicField L) (U : OpenNormalSubgroup (GK L)) (d : Set ℕ)
    (p t m D b h : ℕ) [Fact p.Prime] (R : FieldView L A) : Prop extends
    Specification R U d p t D b h where
  totally : RealBase A
  steps : TwoSteps R
  avoid : R.subfield.fieldRange ⊓ B = ⊥
  copies : Copies m (primeDegree A p)
  old_depth : 2*h ≤ b

end Completions

end BUFM.PositiveBG

end
end


-- Positive.FinalRealField
section


/-! # Realizing the numerical and intersection conditions in a common real field -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open Reduction.Avoidance
variable {B : AlgebraicField L} {T : Place L → OpenNormalSubgroup (GK L)}
    {V : FieldView A K}

open CutAt Sites
variable {D h : ℕ}


theorem SolubleLaws.real_field (Z : SolubleLaws.{u}) (E : Arithmetic.{u})
    (hr : RealBase L) (B : AlgebraicField L) (hB : FiniteDimensional L B) (hg : IsGalois L B)
    (U : OpenNormalSubgroup (GK L)) (hd : d.Finite) (hp : p ∈ d)
    (t n b₀ h : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (A : Type u) (_ : Field A) (_ : NumberField A) (_ : Algebra L A)
      (R : FieldView L A) (D b : ℕ), b₀ ≤ b ∧ Control.sizeBound p D n ≤ b ∧
      Outcome B U d p t m D b h R := by
  obtain ⟨D,b,hb,hn,T,hT⟩ := choose_targets E (RationalSet.finite L hd) U p t n (max b₀ (2*h)) h
  obtain ⟨A,_,_,_,_,R,hs,ha,hR,hw⟩ := Z.localize L hr B hB hg _ (RationalSet.finite L hd) T
  obtain ⟨C,hC,hg',hCB⟩ := next_avoidance R hB
  obtain ⟨K,_,_,_,_,V,hc,hm',hk,hV,hl⟩ := Z.cyclic A ha C hC hg' _ (RationalSet.finite A hd) m hm
  letI : Algebra L K := Algebra.compHom K (algebraMap L A)
  letI : IsScalarTower L A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨K,inferInstance,inferInstance,inferInstance,R.tower V,D,b,(max_le_iff.mp hb).1,hn,
    (hT.specialize E hw).tower E V hl,hk,.via R V ha hs hc rfl,R.avoids_tower V hR hV hCB,?_,(max_le_iff.mp hb).2⟩
  apply split_copies E V _ hm'
  intro v
  have he : Primes.below v.val = p := (not_iff_not.mp below_ne).mpr v.property
  exact hl v.val (show Primes.below v.val ∈ d from he.symm ▸ hp)

end Completions

end BUFM.PositiveBG

end
end


-- Positive.ConjugationOnCM
section




/-! # Real conjugation induces an automorphism of the absolute group of the CM field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes InfiniteGalois
universe u v w
set_option maxHeartbeats 1200000

variable {L N K : Type u} [Field L] [Field N] [Field K]
    [NumberField L] [NumberField N] [NumberField K] [Algebra L N] [Algebra L K]
    (Q : FieldView L N) (W : FieldView L K)

omit [NumberField N] in
theorem induced_action (h : Module.finrank L N = 2) (x : GK L) :
    ∃ σ : GK N →* GK N, ∀ y, Q.emb (σ y) * x = x * Q.emb y := by
  have hn : Q.emb.range.Normal := by
    rw [← quadratic_kernel h]
    infer_instance
  choose g hg using fun y : GK N ↦
    hn.conj_mem _ (show Q.emb y ∈ Q.emb.range from ⟨y,rfl⟩) x
  have hm (y z : GK N) : g (y*z) = g y * g z := by
    apply Q.injective
    rw [map_mul,hg,hg,hg,map_mul]
    group
  refine ⟨MonoidHom.mk' g hm,fun y ↦ ?_⟩
  change Q.emb (g y) * x = _
  rw [hg,mul_assoc,inv_mul_cancel, mul_one]

omit [NumberField L] [NumberField N] in
theorem choose_lift {x : GK L} {φ : L →+* ℂ} (h : RealLift φ x)
    (hr : BUFM.PositiveBG.Completions.RealBase N) :
    ∃ (y : GK N) (ψ : N →+* ℂ), RealLift ψ y ∧ Q.emb y = x := by
  obtain ⟨y,hy⟩ := Q.arch_fixed h hr
  obtain ⟨ψ,hψ⟩ := Q.lifts_real (x := y) (by rwa [hy])
  exact ⟨y,ψ,hψ,hy⟩

end BUFM.Reduction.FieldView

end
end


-- Positive.InitialCyclotomicAvoidance
section




/-! # One finite Galois avoidance field retaining the entire cyclotomic image -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

open Avoidance

theorem protect (M : Type u) [Field M] [NumberField M] (p : ℕ) [Fact p.Prime]
    (A : AlgebraicField M) (hA : FiniteDimensional M A) :
    ∃ B : AlgebraicField M, FiniteDimensional M B ∧ IsGalois M B ∧
      ∀ (N : Type u) [Field N] [NumberField N] [Algebra M N]
        (I : FieldView M N), I.subfield.fieldRange ⊓ B = ⊥ →
        I.subfield.fieldRange ⊓ A = ⊥ ∧ ∀ x : GK M, ∃ y, epsilon N p y = epsilon M p x := by
  obtain ⟨D,hD,_,hd⟩ := open_avoidance (j := MonoidHom.id (GK M)) p IsOpenMap.id (digit_lc M p)
  let W : AlgebraicField M := A ⊔ D
  let B := normalClosure M W (AlgebraicClosure M)
  haveI : FiniteDimensional M W := finiteDimensional_sup A D
  haveI : FiniteDimensional M B := by unfold B; infer_instance
  haveI : IsGalois M B := by unfold B; infer_instance
  have hw : W ≤ B := le_normalClosure _
  refine ⟨B,inferInstance,inferInstance,?_⟩
  intro N _ _ _ I hI
  have ht : I.subfield.fieldRange ⊓ D = ⊥ :=
    bot_unique ((inf_le_inf_left _ (le_trans le_sup_right hw)).trans hI.le)
  refine ⟨bot_unique ((inf_le_inf_left _ (le_trans le_sup_left hw)).trans hI.le),?_⟩
  intro x
  obtain ⟨y,_,_,_,he⟩ := hd N I ht x
  exact ⟨y,he⟩

end BUFM.Reduction.FieldView

end
end


-- Positive.NewSquareClass
section



/-! # An imaginary quadratic field outside any given finite extension -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000


variable {K : Type u} [Field K] [NumberField K]
open scoped IntermediateField

theorem primes_of_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : IsSquare (p*q)) : p = q := by
  obtain ⟨a,ha⟩ := hs
  have hd : p ∣ a*a := ha ▸ dvd_mul_right p q
  have he : p ∣ a := or_self_iff.mp (hp.dvd_mul.mp hd)
  obtain ⟨b,hb⟩ := he
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  have h := Nat.mul_left_cancel hp.pos
    (show p*q = p*(b*a) by rw [ha,← mul_assoc,← hb])
  rw [h]
  exact dvd_mul_of_dvd_right ⟨b,hb⟩ _

theorem nonsquare_normal (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ p : Nat.Primes, ∀ x : K, x^2 ≠ -(p.val : K) := by
  classical
  by_contra! h
  choose f hf using h
  let t (p : Nat.Primes) (g : K ≃ₐ[ℚ] K) : Bool := decide (g (f p) = f p)
  obtain ⟨p,q,hpq,ht⟩ := Finite.exists_ne_map_eq_of_infinite t
  have hu (p : Nat.Primes) (g : K ≃ₐ[ℚ] K) : g (f p) = f p ∨ g (f p) = -f p := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hf,map_neg,map_natCast]
  have hv : f p * f q ∈ (⊥ : IntermediateField ℚ K) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ K),
      fixingSubgroup_bot,mem_fixedField_iff]
    intro g _
    have he : g (f p) = f p ↔ g (f q) = f q := by
      simpa [t] using congrFun ht g
    rw [map_mul]
    by_cases hp : g (f p) = f p
    · rw [hp,he.mp hp]
    rw [(hu _ g).resolve_left hp,(hu _ g).resolve_left (mt he.mpr hp),neg_mul_neg]
  obtain ⟨r,hr⟩ := mem_bot.mp hv
  apply hpq
  apply Subtype.ext
  apply primes_of_square p.prop q.prop
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨r,?_⟩
  apply (algebraMap ℚ K).injective
  rw [map_mul,hr,← pow_two,mul_pow,hf,hf,neg_mul_neg,map_natCast,Nat.cast_mul]


end BUFM.Reduction.FieldView

end
end


-- Positive.ImaginaryRoot
section


/-! # Choosing a negative prime with no square root in a number field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000


variable {K : Type u} [Field K] [NumberField K]
open scoped IntermediateField

theorem nonsquare_prime (K : Type u) [Field K] [NumberField K] :
    ∃ p : Nat.Primes, ∀ x : K, x^2 ≠ -(p.val : K) := by
  let i := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  let L := i.fieldRange
  let B := normalClosure ℚ L (AlgebraicClosure K)
  haveI : FiniteDimensional ℚ L := by
    let e := AlgEquiv.ofInjectiveField i
    exact FiniteDimensional.of_surjective e.toLinearMap e.surjective
  haveI : FiniteDimensional ℚ B := by unfold B; infer_instance
  haveI : NumberField B := NumberField.of_module_finite ℚ B
  haveI : IsGalois ℚ B := by unfold B; infer_instance
  obtain ⟨p,hp⟩ := nonsquare_normal B
  refine ⟨p,?_⟩
  intro x hx
  have hi : i x ∈ L := ⟨x,rfl⟩
  apply hp ⟨i x,le_normalClosure L hi⟩
  apply Subtype.ext
  change i x ^ 2 = -((p.val : ℕ) : AlgebraicClosure K)
  rw [← map_pow,hx,map_neg,map_natCast]

omit [NumberField K] in
theorem imaginary_of_square {p : ℕ} (hp : 0 < p) {z : K} (hz : z^2 = -(p : K)) : Nonreal K := by
  intro φ
  refine ⟨z,?_⟩
  intro he
  have hm := Complex.mul_conj (φ z)
  change starRingEnd ℂ (φ z) = φ z at he
  rw [he,← pow_two,← map_pow,hz,map_neg,map_natCast] at hm
  have h := congrArg Complex.re hm
  rw [Complex.neg_re,Complex.natCast_re,Complex.ofReal_re] at h
  have hn := Complex.normSq_nonneg (φ z)
  have hpos : (0:ℝ) < p := by exact_mod_cast hp
  linarith

end BUFM.Reduction.FieldView

end
end


-- Positive.SimpleAvoidance
section


/-! # Degree two and disjointness of the imaginary extension -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000


variable {K : Type u} [Field K] [NumberField K]
open scoped IntermediateField

open Polynomial
variable {B : Type u} [Field B] [Algebra K B]

omit [NumberField K] in
theorem adjoin_negative {z : B} (hz : IsIntegral K z)
    (h : z ∉ (⊥ : IntermediateField K B)) {r : ℕ} (he : z^2 = -(r : B)) :
    finrank K K⟮z⟯ = 2 := by
  haveI := adjoin.finiteDimensional hz
  have hl : finrank K K⟮z⟯ ≠ 1 := by
    intro hh
    have hu := mem_adjoin_simple_self K z
    rw [IntermediateField.finrank_eq_one_iff.mp hh] at hu
    exact h hu
  have hp := finrank_pos (R := K) (M := ↥K⟮z⟯)
  have hd : aeval z (X^2 - C (-(r : K))) = 0 := by simp [he]
  have hu := natDegree_le_of_dvd (minpoly.dvd K z hd)
    (X_pow_sub_C_ne_zero (by decide : 0 < 2) _)
  rw [natDegree_X_pow_sub_C,← adjoin.finrank hz] at hu
  omega

omit [NumberField K] in
theorem disjoint_degree_two {L C : IntermediateField K B} [FiniteDimensional K L]
    (h : finrank K L = 2) (hn : ¬ L ≤ C) : L ⊓ C = ⊥ := by
  let i := inclusion (inf_le_left : L ⊓ C ≤ L)
  haveI := FiniteDimensional.of_injective i.toLinearMap i.injective
  have h₁ := LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) i.injective
  have he : finrank K ↥(L ⊓ C) ≠ finrank K L := by
    intro ha
    exact hn (eq_of_le_of_finrank_eq inf_le_left ha ▸ inf_le_right)
  have hl := finrank_pos (R := K) (M := ↥(L ⊓ C))
  exact IntermediateField.finrank_eq_one_iff.mp (by omega)

end BUFM.Reduction.FieldView

end
end
