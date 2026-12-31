import Positive.ContentUnderRelativeNorm
import CoreBatch10403
import CoreBatch10404
import CoreBatch10394
import CoreBatch10395
import CoreBatch10303
import CoreBatch00751
import CoreBatch10322
import CoreBatch10004
import CoreBatch00295
import CoreBatch10326
import CoreBatch10317
import CoreBatch00383
import CoreBatch10358
import CoreBatch10360


-- Positive.QuadraticReciprocityOnly
section




/-! # The finite quadratic character of the CM extension suffices -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


def QuadraticReciprocity.{a} : Prop :=
  ∀ {F L : Type a} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) (h : RealPart F J),
    ∃ δ : Ideles F →* ℚˣ, IsLocallyConstant δ ∧
      (∀ x : Fˣ, δ (diagonal F x) = normSign (signedNorm F x)) ∧
      ∀ t : Ideles L, δ (relNorm h t) = 1

theorem characters (I : QuadraticReciprocity.{u}) (G : GlobalReciprocity W) :
    CharacterLaws.{u} := by
  intro F L _ _ _ _ _ J h
  obtain ⟨δ,hδ,hx,ht⟩ := I J h
  let B := (G.symbol L h.imaginary).toGlobalSymbol
  let Q : Characters F J := {
    delta := δ
    modulus := (content F)⁻¹
    upstairs := (content L)⁻¹
    delta_cont := hδ
    modulus_cont := (smooth F).inv
    quadratic := hx
    absolute := fun x ↦ by rw [MonoidHom.inv_apply,principal_content]
    norms := fun t ↦ ⟨relNorm h t,relative h t,ht t,congrArg Inv.inv (relative_content B h t)⟩ }
  refine ⟨Q,fun v a ↦ ?_,fun v ↦ ?_⟩
  · change (content L (single v a))⁻¹ = 1
    rw [unit_content,inv_one]
  change ((content L (slot v (panel v).uniformizer))⁻¹).val = _
  rw [prime_content,Units.val_inv_eq_inv_val]
  rfl

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ConductorOfCMCharacter
section





/-! # The ray condition and the quadratic conductor for the unramified CM extension -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


variable {P : FieldView F L} (E : Arithmetic.{u}) (h : RealPart F J) (k : Over J w w)

def stableRay (J : L ≃ₐ[ℚ] L) (q : ℕ) : Subgroup (Ideles L) :=
  rayBase L q ⊓ (rayBase L q).comap (move J)

theorem stableRay_open (J : L ≃ₐ[ℚ] L) (q : ℕ) : IsOpen (stableRay J q : Set (Ideles L)) :=
  by
    exact (rayBase_open L q).inter ((rayBase_open L q).preimage (move_continuous J))

theorem stableRay_iff (q : ℕ) (t : Ideles L) :
    t ∈ stableRay J q ↔ t ∈ rayBase L q ∧ move J t ∈ rayBase L q := Iff.rfl

include h in
theorem stableRay_move (q : ℕ) (t : Ideles L) (ht : t ∈ stableRay J q) :
    move J t ∈ stableRay J q := by
  rw [stableRay_iff] at ht ⊢
  refine ⟨ht.2,?_⟩
  rw [move_twice h.conjugate t]
  exact ht.1

theorem stableRay_principal (q : ℕ) (hq : q.Prime) (x : Lˣ)
    (hx : diagonal L x ∈ stableRay J q) :
    ∃ u : (𝓞 L)ˣ, Dwork.Hecke.asUnit L u = x ∧ (q : 𝓞 L) ∣ u.val - 1 :=
  by
    have ht := (rayBase_iff L q _).mp ((stableRay_iff _ _).mp hx).1
    exact congruence_on_units hq ht.1 ht.2

include h in
theorem stableRay_away (q : ℕ) (hq : q.Prime) (u : Place F) (hu : Primes.below u ≠ q) :
    supported L u ≤ stableRay J q :=
  fun _ ht ↦ (stableRay_iff _ _).mpr ⟨supported_congruence hq hu ht,
    supported_congruence hq hu (supported_move h ht)⟩

include E h in
theorem conductor (hc : ∀ v, Nonsplit.Clear P v)
    {δ : Ideles F →* ℚˣ} (hδ : ∀ t, δ (relNorm h t) = 1) (q : ℕ)
    (x : Ideles F) (hx : base F L x ∈ stableRay J q) :
    δ x = 1 ∧ (content F)⁻¹ x = 1 := by
  have ht := (rayBase_iff L q _).mp ((stableRay_iff _ _).mp hx).1
  have hi := IdeleBase.recover (L:=L) x ht.1
  obtain ⟨z,_,hz⟩ := onto_units E h hc hi
  refine ⟨(congrArg δ hz).symm.trans (hδ z),?_⟩
  rw [MonoidHom.inv_apply,integral_eq_one hi,inv_one]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CanonicalCMCoordinates
section




/-! # Canonical finite idele data for an admissible CM field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


variable {P : FieldView F L} (E : Arithmetic.{u}) (h : RealPart F J) (k : Over J w w)

open DescentPrime CMOrientation
variable (I : QuadraticReciprocity.{u}) (G : GlobalReciprocity W)
    {S : Set (Place F)} {ℓ : ℕ}

def choiceCM (ha : Admissible P S ℓ) : L ≃ₐ[ℚ] L :=
  (cm_involution ha.real ha.complex ha.degree).choose

theorem realCM (ha : Admissible P S ℓ) : RealPart F (choiceCM ha) := by
  have ht : ActsAsConjugation (choiceCM ha) :=
    (cm_involution ha.real ha.complex ha.degree).choose_spec
  refine ⟨ha.degree,ha.real,ha.complex,ht,fun x ↦ ?_⟩
  let i := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  apply i.injective
  exact (ht i _).trans (ha.real (i.comp (algebraMap F L)) x)

def finite_data (hc : ∀ u, Nonsplit.Clear P u) : QuadraticData F J where
  base := IdeleBase.base F L
  action := move J
  delta := (I J h).choose
  modulus := (content F)⁻¹
  upstairs := (content L)⁻¹
  embedded := IdeleBase.on_diagonal F L
  equiv := ConjugateArtin.on_diagonal J
  fixed := IdeleBase.fixed h
  quadratic := (I J h).choose_spec.2.1
  absolute x := by rw [MonoidHom.inv_apply,principal_content]
  norms t := ⟨relNorm h t,relative h t,(I J h).choose_spec.2.2 t,
    congrArg Inv.inv (relative_content (G.symbol L h.imaginary).toGlobalSymbol h t)⟩
  ray := stableRay J
  opened := stableRay_open J
  stable := stableRay_move h
  integral := stableRay_principal
  conductor := conductor E h hc (I J h).choose_spec.2.2
  rayClasses q := finite_classes (G.symbol L h.imaginary).toGlobalSymbol _ (stableRay_open J q)

def coords (ha : Admissible P S ℓ) : Coordinates F L where
  c := choiceCM ha
  real := realCM ha
  fieldData := finite_data E (realCM ha) I G (P:=P) ha.clean
  injective := IdeleBase.injective F L
  U := supported L
  away := stableRay_away (realCM ha)

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleFactorTransport
section



/-! # Transport of a completed element to a place of the CM extension -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


open CMOrientation DescentPrime
variable {P : FieldView F L} {u₀ : Place F} (e : Reduction.below F w = u₀)

def up (e : Reduction.below F w = u₀) : (panel u₀).Fˣ →* (panel w).Fˣ :=
  (identify w).symm.toMonoidHom.comp ((Units.map (fields e).toMonoidHom).comp
    (identify u₀).toMonoidHom)

theorem up_value (x : (panel u₀).Fˣ) :
    (identify w (up e x)).val = fields e (identify u₀ x).val := by
  change (identify w ((identify w).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem identify_integer {x : (panel w).Fˣ} {a : O w} (he : x.val = into (O w) a) :
    (identify w x).val = (FiniteUnits.equiv w a).val := by
  change IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (O w)) (L:=fieldAt w)
    (FiniteUnits.equiv w) x.val = _
  rw [he]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O w))
    (L:=fieldAt w) (FiniteUnits.equiv w) a

theorem up_integer {x : (panel u₀).Fˣ} {a : O u₀} (he : x.val = into (O u₀) a) :
    (identify w (up e x)).val = (FiniteUnits.equiv w (Split.onO e a)).val := by
  rw [up_value,identify_integer he,on_integer]
  change (FiniteUnits.equiv w (Split.onO e ((FiniteUnits.equiv u₀).symm
    (FiniteUnits.equiv u₀ a)))).val = _
  rw [RingEquiv.symm_apply_apply]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.UnitAndPrimeTransport
section



/-! # The images of local units and a uniformizer under transport at a split place -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


open CMOrientation DescentPrime
variable {P : FieldView F L} {u₀ : Place F} (e : Reduction.below F w = u₀)

theorem up_unit (a : (O u₀)ˣ) :
    up e ((panel u₀).unitEmbed (unitsCopy u₀ a)) =
      (panel w).unitEmbed (unitsCopy w (Units.map (Split.onO e).toMonoidHom a)) := by
  apply (identify w).injective
  apply Units.ext
  exact (up_integer e (a:=a.val) rfl).trans (identify_integer (a:=Split.onO e a.val) rfl).symm

theorem uniformizer_ratio (E : Arithmetic.{u}) [IsGalois F L] (hs : SplitAt P u₀) :
    ∃ a : (O w)ˣ, up e (panel u₀).uniformizer =
      (panel w).uniformizer * (panel w).unitEmbed (unitsCopy w a) := by
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.associated_of_irreducible (O w) (π_irreducible w)
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (Split.uniformizer E hs e))
  refine ⟨a,(identify w).injective (Units.ext ?_)⟩
  rw [up_integer e (a:=π u₀) rfl,← ha]
  refine (identify_integer (a:=π w * a.val) ?_).symm
  rw [Units.val_mul,map_mul]
  rfl

theorem uniformizer_size (E : Arithmetic.{u}) [IsGalois F L] (hs : SplitAt P u₀) :
    content L (slot w (up e (panel u₀).uniformizer)) = q w := by
  obtain ⟨a,ha⟩ := uniformizer_ratio e E hs
  rw [ha,map_mul,slot_unit,map_mul,prime_content,unit_content,mul_one]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SupportOfSplitInclusions
section


/-! # The conjugation and support of the local ideles in the CM extension -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


open CMOrientation DescentPrime
variable {P : FieldView F L} {u₀ : Place F} (e : Reduction.below F w = u₀)

def putAt (u₀ : Place F) (w : Place L) : (panel u₀).Fˣ →* Ideles L :=
  if a : Reduction.below F w = u₀ then (slot w).comp (up a) else 1

include e in
theorem put_eq (x : (panel u₀).Fˣ) : putAt u₀ w x = slot w (up e x) := by
  rw [putAt,dif_pos e]
  rfl

theorem put_off (u₀ : Place F) (w : Place L) (x : (panel u₀).Fˣ) (y : Place L)
    (hy : y ≠ w) : (putAt u₀ w x).val (spectrum y) = 1 := by
  by_cases h : Reduction.below F w = u₀
  · rw [put_eq h,slot_off w y hy]
  rw [putAt,dif_neg h]
  rfl

include e in
theorem put_here (x : (panel u₀).Fˣ) :
    (component w (putAt u₀ w x)).val = fields e (identify u₀ x).val := by
  rw [put_eq e]
  exact (slot_here _ _).trans (up_value _ _)

include e in
theorem put_equiv (h : RealPart F J) (x : (panel u₀).Fˣ) :
    putAt u₀ (moved J.toRingEquiv w) x = move J (putAt u₀ w x) := by
  let g := over_moved J w
  have e' := (same_place h g).symm.trans e
  apply components
  intro y
  by_cases hy : y = moved J.toRingEquiv w
  · subst y
    rw [move_on_components g,put_here e',put_here e]
    exact (congrFun (IdeleBase.commute h g e e') _).symm
  let b := source_over J y
  have hn : source J y ≠ w := by
    intro he
    have hh : Over J w y := he ▸ b
    exact hy (g.unique hh)
  rw [move_on_components b]
  have hl : (component _ (putAt u₀ w x)).val = 1 := put_off _ _ _ _ hn
  rw [hl,map_one]
  exact put_off _ _ _ _ hy

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CanonicalSplitIdeles
section


/-! # The canonical pair of split ideles over the totally real place -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


open CMOrientation DescentPrime
variable {P : FieldView F L} {u₀ : Place F} (e : Reduction.below F w = u₀)

variable (E : Arithmetic.{u}) (I : QuadraticReciprocity.{u}) (G : GlobalReciprocity W)
    {S : Set (Place F)} {ℓ : ℕ}

include e in
theorem put_unit (x : (panel u₀).Fˣ) (hx : (panelVal u₀).order x = 0) :
    putAt u₀ w x ∈ supported L u₀ := by
  obtain ⟨a,rfl⟩ := LocalWeil.unit_of_zero (panelVal u₀) x hx
  obtain ⟨b,rfl⟩ := (unitsCopy u₀).surjective a
  rw [put_eq e,up_unit,slot_unit]
  exact show single w _ ∈ supported L u₀ from
    (congrArg (supported L) e) ▸ single_supported w _

include E in
theorem put_size (hs : SplitAt P u₀) (hd : finrank F L = 2)
    (he : Reduction.below F w = u₀) :
    ((content L)⁻¹ (putAt u₀ w (panel u₀).uniformizer)).val = (Primes.norm u₀ : ℚ)⁻¹ := by
  letI : Algebra.IsQuadraticExtension F L := ⟨hd⟩
  rw [MonoidHom.inv_apply,put_eq he,uniformizer_size he E hs,
    Units.val_inv_eq_inv_val,← PlaceRing.norm_same E hs he]
  rfl

def slots (ha : Admissible P S ℓ) : Slots P (coords E I G ha) where
  put := putAt
  equiv _ _ _ he x := put_equiv he (realCM ha) x
  size _ hs _ he := put_size E hs ha.degree he
  atUnit _ _ _ he x hx := put_unit he x hx

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.WeilGroupAtSplitPrimes
section



/-! # Frobenius and the full Weil group at an isomorphic completion -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


open CMOrientation DescentPrime
variable {P : FieldView F L} {u₀ : Place F} (e : Reduction.below F w = u₀)

open LocalWeil
variable (z : Frobenius F) (hs : SplitAt P z.v)

include hs in
omit [NumberField L] [NumberField F] in
theorem inertia_lifts : (inertia (P.transfer z.w)).map P.emb = inertia z.w := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact P.inert.mpr hg
  intro g hg
  obtain ⟨a,rfl⟩ := hs _ z.frob.1 (inertia_le _ hg)
  exact Subgroup.mem_map_of_mem _ (P.inert.mp hg)

include hs in
theorem frobenius_lifts (E : Arithmetic.{u}) [IsGalois F L] :
    ∃ a : GK L, P.emb a = z.φ ∧
      IsFrobenius (P.transfer z.w) (Split.overRoot z.frob.1 P) a := by
  obtain ⟨a,ha⟩ := hs _ z.frob.1 (frob_decomp z.frob)
  refine ⟨a,ha,(P.transfer_above z.frob.1).choose_spec,fun x ↦ ?_⟩
  have hn := norm_same E hs (Split.is_over z.frob.1 P)
  have hu := RelativeFrobenius.iterate z.frob 1
  rw [pow_one,pow_one,← ha] at hu
  have ht := RelativeFrobenius.action_up (Y:=P) hu x
  rw [← map_pow,Ideal.Quotient.eq] at ht
  exact ⟨_,ht,by rw [hn]; rfl⟩

include hs in
omit [NumberField L] [NumberField F] in
theorem weil_lifts {a : GK L} (he : P.emb a = z.φ)
    (ha : IsFrobenius (P.transfer z.w) (Split.overRoot z.frob.1 P) a) :
    (group (⟨_,_,a,ha⟩ : Frobenius L)).map P.emb = group z := by
  change (inertia (P.transfer z.w) ⊔ Subgroup.zpowers a).map P.emb = _
  rw [Subgroup.map_sup,inertia_lifts z hs,MonoidHom.map_zpowers,he]
  rfl

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ReciprocityAtIsomorphicCompletions
section


/-! # Naturality of inverse local reciprocity at isomorphic completions -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


open CMOrientation DescentPrime
variable {P : FieldView F L} {u₀ : Place F} (e : Reduction.below F w = u₀)

open LocalWeil

def Transport (W : LocalWeil.Reciprocity R) : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (P : FieldView F L) (z : Frobenius F) (_ : SplitAt P z.v)
    (a : GK L) (_ : P.emb a = z.φ)
    (ha : IsFrobenius (P.transfer z.w) (Split.overRoot z.frob.1 P) a)
    (g : group z) (g' : group (⟨_,_,a,ha⟩ : Frobenius L)), P.emb g'.val = g.val →
      up (Split.is_over z.frob.1 P) ((W.atFrob z).toUnits g) =
        (W.atFrob (⟨_,_,a,ha⟩ : Frobenius L)).toUnits g'

theorem split_artin (E : Arithmetic.{u}) [IsGalois F L]
    (T : Transport W) (B : ArtinCompatibility W L)
    (z : Frobenius F) (hs : SplitAt P z.v) (g : group z)
    {x : GK L} (hx : P.emb x = g.val) :
    B.ρ (putAt z.v (Split.overRoot z.frob.1 P) ((W.atFrob z).toUnits g)) =
      NormSymbol.projection _ x := by
  obtain ⟨a,he,ha⟩ := frobenius_lifts z hs E
  have hg := (le_of_eq (weil_lifts z hs he ha).symm) g.prop
  obtain ⟨y,hy,hy'⟩ := hg
  let z' : Frobenius L := ⟨_,_,a,ha⟩
  let g' : group z' := ⟨y,hy⟩
  have hxy : x = g'.val := P.injective (hx.trans hy'.symm)
  rw [put_eq (Split.is_over z.frob.1 P),T P z hs a he ha g g' hy',hxy]
  exact B.local_map z' g'

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.LocalArtinAndBaseNorm
section




/-! # Restriction of decomposition groups and the degree in the norm of a base element -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open Completions SinglePlace.Induction
variable {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (P : FieldView K L) (w : RootIdeal K)

def restrict : decomp (P.transfer w) →* decomp w :=
  (P.emb.comp (decomp (P.transfer w)).subtype).codRestrict _
    (fun g ↦ P.stabilizes.mpr g.prop)

theorem restrict_continuous : Continuous (restrict P w) :=
  (P.open_embedding.continuous.comp continuous_subtype_val).subtype_mk _

def restriction := mapAb (restrict P w) (restrict_continuous P w)

variable {P w}
omit [NumberField L] [NumberField K] in
theorem split_bijective (h : Above w v) (hs : SplitAt P v) :
    Function.Bijective (restrict P w) := by
  constructor
  · intro g g' he
    exact Subtype.ext (P.injective (congrArg Subtype.val he))
  intro g
  obtain ⟨y,hy⟩ := hs _ h g.prop
  exact ⟨⟨y,P.stabilizes.mp (hy.symm ▸ g.prop)⟩,Subtype.ext hy⟩

namespace Family
/-- Restriction of the direct symbol on an element of the ground field.
The exponent is the index of the upper decomposition group. -/
def BaseNorm (A : Family.{u}) : Prop :=
  ∀ {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (P : FieldView K L) {v : Place K} {w : RootIdeal K} (h : Above w v) (x : (panel v).Fˣ),
    restriction P w ((A.atPlace (Split.overRoot h P) (P.transfer w)
      (P.transfer_above h).choose_spec).recMap (CMNorm.up (Split.is_over h P) x)) =
      (A.atPlace v w h).recMap x ^ (restrict P w).range.index

variable {A : Family.{u}}

theorem transport (H : A.BaseNorm) : CMNorm.Transport A.weilSystem := by
  intro K L _ _ _ _ _ P z hs a _ ha g g' he
  let f : Frobenius L := ⟨_,_,a,ha⟩
  have hi := split_bijective z.frob.1 hs
  haveI := compact_decomp (P.transfer z.w)
  haveI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  apply (A.atPlace f.v f.w f.frob.1).injective
  apply ab_injective (restrict P z.w) (restrict_continuous P z.w) hi
  have eq := H P z.frob.1 ((A.weilSystem.atFrob z).toUnits g)
  rw [(MonoidHom.range_eq_top).mpr hi.2,Subgroup.index_top,pow_one,A.formula] at eq
  refine eq.trans ?_
  change fromWeil z g = restriction P z.w
    ((A.atPlace f.v f.w f.frob.1).recMap ((A.weilSystem.atFrob f).toUnits g'))
  rw [A.formula]
  exact congrArg (proj z.w) (show Subgroup.inclusion (inside z) g =
    restrict P z.w (Subgroup.inclusion (inside f) g') from Subtype.ext he.symm)

end Family

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.GlobalWithDirectSymbols
section



/-! # Local to global compatibility of the direct symbols gives all Weil comparisons -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open SinglePlace.Induction
def inclusion (w : RootIdeal K) :=
  mapAb (decomp w).subtype (show Continuous _ from continuous_subtype_val)

structure FiniteIdeles (A : Family.{u}) (K : Type u) [Field K] [NumberField K] where
  ρ : Ideles K →* TopologicalAbelianization (GK K)
  continuous : Continuous ρ
  surj : Function.Surjective ρ
  kernel : ∀ t, ρ t = 1 ↔ t ∈ closure (GlobalArtin.narrow K)
  factors : ∀ {v : Place K} {w : RootIdeal K} (h : Above w v) (x : (panel v).Fˣ),
    ρ (slot v x) = inclusion w ((A.atPlace v w h).recMap x)

namespace FiniteIdeles
variable {A : Family.{u}} (B : FiniteIdeles A K)

def system : GlobalArtin.Symbol A.weilSystem K where
  ρ := B.ρ
  continuous := B.continuous
  surj := B.surj
  kernel := B.kernel
  local_map z x := by
    rw [B.factors z.frob.1,A.formula]
    rfl

end FiniteIdeles

def Global (A : Family.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K], FiniteIdeles A K) :
    GlobalArtin.System A.weilSystem :=
  ⟨fun K _ _ ↦ (B K).system⟩

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.ClassicalTraceInputs
section




/-! # The classical inputs without a simultaneous choice of compact traces -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : Family.{u}} {K : Type u} [Field K] [NumberField K]

structure PoitouTate (P : Family.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], FiniteEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], GlobalEuler K p
  three : ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : LocalTraces P K, ∀ (p : ℕ) [Fact p.Prime], RightEnd I.invariants p
  cups : ∀ (p : ℕ) [Fact p.Prime], CompactCups K p

theorem PoitouTate.duality (H : PoitouTate P K) (h : Classes.HilbertClass K)
    (l : LocalGeneration K) : Duality P K := by
  obtain ⟨I,hi⟩ := H.exactness
  exact ⟨H.finite,H.global,H.three,I,fun p _ ↦
    common_trace h l (H.three p) (hi p) (H.cups p)⟩

end PlaceRing.DirectArtin

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ClassicalSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.PoitouTate P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

open SinglePlace.Induction PlaceRing.DirectArtin

theorem ClassicalSources.shared {P : Family.{u}} (E : ClassicalSources P)
    (B : ∀ (K : Type u) [Field K] [NumberField K], FiniteIdeles P K) : SharedSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).duality
    (GlobalArtin.hilbert (Global P B)) (E.localGen K),E.powers,E.borel,E.regular,
    E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.FiniteSourceDuality
section



/-! # Global duality on the original finite coefficient modules -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : Family.{u}} {K : Type u} [Field K] [NumberField K]

structure FiniteDuality (P : Family.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], FiniteEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], GlobalEuler K p
  three : ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : LocalTraces P K, ∀ (p : ℕ) [Fact p.Prime], RightEnd I.invariants p
  cups : ∀ (p : ℕ) [Fact p.Prime], CompactFirst.Duality K p

theorem FiniteDuality.read (H : FiniteDuality P K) (h : Classes.HilbertClass K)
    (l : LocalGeneration K) : PoitouTate P K :=
  ⟨H.finite,H.global,H.three,H.exactness,fun p _ ↦ (H.cups p).cups h l⟩

end PlaceRing.DirectArtin

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure CompactSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.FiniteDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

open SinglePlace.Induction PlaceRing.DirectArtin

theorem CompactSources.classical {P : Family.{u}} (E : CompactSources P)
    (B : ∀ (K : Type u) [Field K] [NumberField K], FiniteIdeles P K) : ClassicalSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).read
    (GlobalArtin.hilbert (Global P B)) (E.localGen K),E.powers,E.borel,E.regular,
    E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.AbsoluteLocalSources
section



/-! # Finite generation on the absolute groups of finite extensions of the p-adics -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure AbsoluteSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : PlaceRing.DirectArtin.AlgebraicUnits.LocalFinite.{a}
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.FiniteDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem AbsoluteSources.compact {P : PlaceRing.DirectArtin.Family.{u}}
    (E : AbsoluteSources P) : CompactSources P :=
  ⟨E.split,E.tame,E.localGen.generates,E.dual,E.powers,E.borel,E.regular,
    E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.CompleteFieldSources
section



/-! # Local group theorems stated over complete fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure CompleteFieldSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : PlaceRing.DirectArtin.AlgebraicUnits.LocalFinite.{a}
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.FiniteDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem CompleteFieldSources.absolute {P : PlaceRing.DirectArtin.Family.{u}}
    (E : CompleteFieldSources P) : AbsoluteSources P :=
  ⟨E.split,E.tame.quotients,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.CoefficientsInTheShiftedCone
section



/-! # Global arithmetic inputs in the shifted cone convention -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : Family.{u}} {K : Type u} [Field K] [NumberField K]

structure ShiftedDuality (P : Family.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], FiniteEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], GlobalEuler K p
  three : ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : LocalTraces P K, ∀ (p : ℕ) [Fact p.Prime], RightEnd I.invariants p
  cups : ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Shifted K p

theorem ShiftedDuality.finiteDuality (H : ShiftedDuality P K) : FiniteDuality P K :=
  ⟨H.finite,H.global,H.three,H.exactness,fun p _ ↦ (H.cups p).compact⟩

end PlaceRing.DirectArtin

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ShiftedSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : PlaceRing.DirectArtin.AlgebraicUnits.LocalFinite.{a}
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.ShiftedDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem ShiftedSources.fields {P : PlaceRing.DirectArtin.Family.{u}}
    (E : ShiftedSources P) : CompleteFieldSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).finiteDuality,E.powers,E.borel,E.regular,
    E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end
