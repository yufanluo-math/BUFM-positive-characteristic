import CoreBatch10382
import CoreBatch00744
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Pointwise
import CoreBatch10383
import CoreBatch10376
import CoreBatch10353
import CoreBatch00298
import BUFM.RaySequence
import BUFM.LocalPrimes


-- Positive.OpenSubgroupsOfIdeles
section



/-! # A basis of open subgroups inside the integral ideles -/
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

namespace IdeleOrder

theorem disconnected (v : Place L) : TotallyDisconnectedSpace (integers v)ˣ := by
  haveI := complete_disconnected v
  let f : (integers v)ˣ → O v := fun t ↦ (FiniteUnits.equiv v).symm t.val
  have hc : Continuous f := (symm_continuous v).comp Units.continuous_val
  have hi : Function.Injective f := (FiniteUnits.equiv v).symm.injective.comp Units.ext
  apply (totallyDisconnectedSpace_iff _).mpr
  intro s _ hs x hx y hy
  exact hi ((hs.image f hc.continuousOn).subsingleton ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩)

theorem top_local_units (v : Place L) : IsTopologicalGroup (integers v)ˣ := by
  haveI : ContinuousMul (integers v) := by
    constructor
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  infer_instance

theorem inside {U : Set (Ideles L)} (h : U ∈ 𝓝 1) :
    ∃ H : Subgroup (Ideles L), IsOpen (H : Set (Ideles L)) ∧ H ≤ (integralUnits L).range ∧
      (H : Set (Ideles L)) ⊆ U := by
  haveI (v : Place L) := compact_units v
  haveI (v : Place L) := top_local_units v
  haveI (v : Place L) := disconnected v
  have hm : integralUnits L ⁻¹' U ∈ 𝓝 1 :=
    (integralUnits_open L).continuous.tendsto 1 (by rwa [map_one])
  obtain ⟨T,hs,ho,h₁⟩ := mem_nhds_iff.mp hm
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho h₁
  refine ⟨N.toSubgroup.map (integralUnits L),
    (integralUnits_open L).isOpenMap _ N.toOpenSubgroup.isOpen',?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hs (hN hx)

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.NeighborhoodOfCharacters
section


/-! # General neighborhoods for a pair of locally constant characters -/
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

namespace IdeleOrder

variable {X Y : Type u} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]

theorem around_characters (i : X →* Y) (hi : IsInducing i) (a b : X →* ℚˣ)
    (ha : IsLocallyConstant a) (hb : IsLocallyConstant b) :
    ∃ V ∈ 𝓝 (1 : Y), ∀ x, i x ∈ V → a x = 1 ∧ b x = 1 := by
  let T : Set X := {x | a x = 1 ∧ b x = 1}
  have h : T ∈ 𝓝 1 :=
    ((ha.isOpen_fiber 1).inter (hb.isOpen_fiber 1)).mem_nhds ⟨map_one a,map_one b⟩
  rw [hi.nhds_eq_comap,map_one,Filter.mem_comap] at h
  obtain ⟨S,hS,he⟩ := h
  exact ⟨S,hS,fun _ hx ↦ he hx⟩

theorem invariant_subgroup (a : Y →* Y) (ha : Continuous a) (he : Function.Involutive a)
    (H : Subgroup Y) (ho : IsOpen (H : Set Y)) :
    ∃ U : Subgroup Y, IsOpen (U : Set Y) ∧ U ≤ H ∧ ∀ t ∈ U, a t ∈ U := by
  refine ⟨H ⊓ H.comap a,ho.inter (ho.preimage ha),inf_le_left,?_⟩
  intro t ht
  exact ⟨ht.2,show a (a t) ∈ H by rw [he t];exact ht.1⟩

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.StableIdeleNeighborhoods
section





/-! # Conjugation-stable neighborhoods for the two real-field characters -/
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

namespace IdeleOrder

open ConjugateArtin

/-- The inclusion of ideles, the quadratic character, and the modulus
characters on a CM field and its real subfield. -/
structure QuadraticInput (F : Type u) [Field F] [NumberField F] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) where
  base : Ideles F →* Ideles L
  delta : Ideles F →* ℚˣ
  modulus : Ideles F →* ℚˣ
  upstairs : Ideles L →* ℚˣ
  inducing : IsInducing base
  delta_cont : IsLocallyConstant delta
  modulus_cont : IsLocallyConstant modulus
  embedded : ∀ x, base (diagonal F x) = diagonal L (realIn F L x)
  fixed : ∀ y, move J (base y) = base y
  quadratic : ∀ x, delta (diagonal F x) = normSign (signedNorm F x)
  absolute : ∀ x, modulus (diagonal F x) = (normAbs (signedNorm F x))⁻¹
  norms : ∀ t, ∃ y, base y = move J t*t ∧ delta y = 1 ∧ modulus y = upstairs t

namespace QuadraticInput
variable (Q : QuadraticInput F J)

theorem common : ∃ V ∈ 𝓝 (1 : Ideles L),
    ∀ y, Q.base y ∈ V → Q.delta y = 1 ∧ Q.modulus y = 1 :=
  around_characters Q.base Q.inducing Q.delta Q.modulus Q.delta_cont Q.modulus_cont

theorem small (hr : ActsAsConjugation J) (q : ℕ) :
    ∃ U : Subgroup (Ideles L), IsOpen (U : Set (Ideles L)) ∧
      U ≤ (integralUnits L).range ∧ (U : Set (Ideles L)) ⊆ congruence L q ∧
      (∀ t ∈ U, move J t ∈ U) ∧ (∀ y, Q.base y ∈ U → Q.delta y = 1 ∧ Q.modulus y = 1) := by
  obtain ⟨V,hV,h⟩ := Q.common
  obtain ⟨H,ho,hi,hs⟩ := inside (inter_mem hV (congruence_mem L q))
  obtain ⟨U,hu,hsub,ha⟩ := invariant_subgroup (move J) (move_continuous J) (move_twice hr) H ho
  exact ⟨U,hu,hsub.trans hi,fun _ hx ↦ (hs (hsub hx)).2,ha,fun y hy ↦ h y (hs (hsub hy)).1⟩

end QuadraticInput

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SigmaCompactOpenImage
section




/-! # Openness of a surjective group homomorphism from a sigma-compact group -/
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

namespace IdeleOrder

open scoped Pointwise
variable {X Y : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [SigmaCompactSpace X] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [BaireSpace Y]

theorem open_image (f : X →* Y) (hc : Continuous f) (hs : Function.Surjective f) :
    IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  have hx' : (fun y ↦ x*y) ⁻¹' U ∈ 𝓝 (1 : X) :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hx)
  obtain ⟨V,hV,hcV,hsV,he⟩ := exists_closed_nhds_one_inv_eq_mul_subset hx'
  let T (a : X) := (fun b ↦ a⁻¹*b) ⁻¹' V
  obtain ⟨s,hS,ht⟩ := countable_cover_nhds_of_sigmaCompact (f:=T) (fun a ↦ by
    have hp : Continuous (fun b ↦ a⁻¹*b) := continuous_const.mul continuous_id
    exact hp.continuousAt (show V ∈ 𝓝 (a⁻¹ * a) by rwa [inv_mul_cancel]))
  haveI := hS.to_subtype
  let A (i : ℕ × s) := f '' (compactCovering X i.1 ∩ T i.2)
  have hA (i) : IsClosed (A i) :=
    (((isCompact_compactCovering X i.1).inter_right
      (hcV.preimage (continuous_const.mul continuous_id))).image hc).isClosed
  have hB : (⋃ i, A i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨g,rfl⟩ := hs y
    obtain ⟨n,hn⟩ := exists_mem_compactCovering g
    obtain ⟨a,ha,hg⟩ := Set.mem_iUnion₂.mp (show g ∈ ⋃ a ∈ s, T a by rw [ht];trivial)
    exact Set.mem_iUnion.mpr ⟨(n,⟨a,ha⟩),g,⟨hn,hg⟩,rfl⟩
  obtain ⟨i,y,hy⟩ := nonempty_interior_of_iUnion_of_closed hA hB
  obtain ⟨b,⟨_,hb⟩,rfl⟩ := interior_subset hy
  let ψ (y : Y) := f b * ((f x)⁻¹ * y)
  have hp : Continuous ψ := continuous_const.mul (continuous_const.mul continuous_id)
  refine mem_of_superset ((isOpen_interior.preimage hp).mem_nhds
    (show ψ (f x) ∈ interior (A i) by simpa [ψ] using hy)) ?_
  intro z hz
  obtain ⟨c,⟨_,hc⟩,ec⟩ := interior_subset (show ψ z ∈ interior (A i) from hz)
  have hb' : (i.2.val⁻¹ * b)⁻¹ ∈ V := by
    rw [← hsV,Set.mem_inv,inv_inv]
    exact hb
  have hmem : (i.2.val⁻¹ * b)⁻¹ * (i.2.val⁻¹ * c) ∈ V * V := ⟨_,hb',_,hc,rfl⟩
  rw [_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at hmem
  refine ⟨_,he hmem,?_⟩
  change f (x * (b⁻¹ * c)) = _
  rw [map_mul,map_mul,map_inv,ec]
  unfold ψ
  rw [inv_mul_cancel_left,mul_inv_cancel_left]

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.FiniteIdeleClasses
section



/-! # Finiteness of idele classes modulo any open subgroup -/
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

namespace IdeleOrder

variable (B : GlobalSymbol L (GK L))

theorem compact_target (L : Type u) [Field L] [NumberField L] :
    CompactSpace (TopologicalAbelianization (GK L)) := by
  haveI := compact_galois (K:=L)
  exact inferInstanceAs (CompactSpace (GK L ⧸ (commutator (GK L)).topologicalClosure))

theorem opened : IsOpenMap B.ρ := by
  haveI := ConjugateArtin.separated L
  haveI := compact_target L
  haveI := sigma_compact L
  haveI := top_ideles L
  exact open_image B.ρ B.continuous B.surj

include B in
theorem finite_classes (U : Subgroup (Ideles L)) (hU : IsOpen (U : Set (Ideles L))) :
    ∃ R : Finset (Ideles L), ∀ t : Ideles L,
      ∃ r ∈ R, ∃ x : Lˣ, ∃ u ∈ U, t = r * diagonal L x * u := by
  haveI := compact_target L
  haveI := top_ideles L
  let V (r : Ideles L) := B.ρ '' {x | r⁻¹ * x ∈ U}
  have ho (r) : IsOpen (V r) :=
    opened B _ (hU.preimage (continuous_const.mul continuous_id))
  have hy : Set.univ ⊆ ⋃ r, V r := by
    intro y _
    obtain ⟨r,rfl⟩ := B.surj y
    exact Set.mem_iUnion.mpr ⟨r,r,show r⁻¹*r ∈ U by rw [inv_mul_cancel];exact U.one_mem,rfl⟩
  obtain ⟨R,hR⟩ := isCompact_univ.elim_finite_subcover V ho hy
  refine ⟨R,fun t ↦ ?_⟩
  obtain ⟨r,hr,a,ha,he⟩ := Set.mem_iUnion₂.mp (hR (Set.mem_univ (B.ρ t)))
  let z := (r⁻¹ * t) * (r⁻¹ * a)⁻¹
  have hz : z ∈ closure (Set.range (diagonal L)) := by
    apply (B.kernel _).mp
    unfold z
    rw [map_mul,map_inv,map_mul,map_mul,he,mul_inv_cancel]
  let T := {x : Ideles L | x⁻¹ * (r⁻¹ * t) ∈ U}
  have ht : IsOpen T := hU.preimage (continuous_inv.mul continuous_const)
  have hm : z ∈ T := by
    change z⁻¹ * (r⁻¹ * t) ∈ U
    unfold z
    rwa [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨_,hu,x,rfl⟩ := mem_closure_iff.mp hz T ht hm
  refine ⟨r,hr,x,_,hu,?_⟩
  change t = r * diagonal L x * ((diagonal L x)⁻¹ * (r⁻¹ * t))
  rw [mul_assoc,mul_inv_cancel_left,mul_inv_cancel_left]

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RaysFromQuadraticCharacter
section



/-! # The ray data from the two absolute values and the quadratic character -/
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

namespace IdeleOrder

open ConjugateArtin
namespace QuadraticInput
variable (Q : QuadraticInput F J) (hr : ActsAsConjugation J) (B : GlobalSymbol L (GK L))

def data (Q : QuadraticInput F J) (hr : ActsAsConjugation J) (B : GlobalSymbol L (GK L)) :
    QuadraticData F J where
  base := Q.base
  action := move J
  delta := Q.delta
  modulus := Q.modulus
  upstairs := Q.upstairs
  embedded := Q.embedded
  equiv := on_diagonal J
  fixed := Q.fixed
  quadratic := Q.quadratic
  absolute := Q.absolute
  norms := Q.norms
  ray q := (Q.small hr q).choose
  opened q := (Q.small hr q).choose_spec.1
  stable q := (Q.small hr q).choose_spec.2.2.2.1
  integral q hq _ hx :=
    congruence_on_units hq ((Q.small hr q).choose_spec.2.1 hx)
      ((Q.small hr q).choose_spec.2.2.1 hx)
  conductor q := (Q.small hr q).choose_spec.2.2.2.2
  rayClasses q := finite_classes B _ (Q.small hr q).choose_spec.1

theorem integral : GlobalSymbol.Integral (Q.data hr B) :=
  ⟨1,(Q.small hr 1).choose_spec.2.1⟩

theorem local_action : SplitPlace.LocalAction (Q.data hr B) := by
  intro v w e
  have h : Over J w v := e
  exact ⟨h.field.toRingHom,h.field_continuous,fun t ↦ (move_on_components h t).symm⟩

end QuadraticInput

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdelesWithoutClassRepresentatives
section



/-! # The idelic input without ray subgroups or a choice of conjugation map -/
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

namespace IdeleOrder

def RealModuli.{a} : Prop :=
  ∀ {F L : Type a} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) (_ : RealPart F J),
    ∃ Q : QuadraticInput F J,
      (∀ (v : Place L) (a : (integers v)ˣ), Q.upstairs (single v a) = 1) ∧
      ∀ v : Place L, (Q.upstairs (slot v (panel v).uniformizer)).val = (Primes.norm v : ℚ)⁻¹

theorem RealModuli.complete (I : RealModuli.{u}) (G : GlobalReciprocity W) :
    CMModulus.{u} := by
  intro F L _ _ _ _ _ J h
  obtain ⟨Q,hu,hf⟩ := I J h
  let B := (G.symbol L h.imaginary).toGlobalSymbol
  exact ⟨Q.data h.conjugate B,Q.integral h.conjugate B,Q.local_action h.conjugate B,hu,hf⟩

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ArtinIncludingRealPlaces
section



/-! # Global reciprocity on finite ideles with the signs at infinity -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

def narrow (L : Type u) [Field L] [NumberField L] : Set (Ideles L) :=
  diagonal L '' {x | ∀ τ : L →+* ℝ, 0 < τ x.val}

/-- The finite idele Artin map of an arbitrary number field. Its kernel
is the closure of the image of the totally positive elements. -/
structure Symbol (W : LocalWeil.Reciprocity R) (L : Type u) [Field L] [NumberField L] where
  ρ : Ideles L →* TopologicalAbelianization (GK L)
  continuous : Continuous ρ
  surj : Function.Surjective ρ
  kernel : ∀ x, ρ x = 1 ↔ x ∈ closure (narrow L)
  local_map : ∀ (z : Frobenius L) (x : LocalWeil.group z),
    ρ (slot z.v ((W.atFrob z).toUnits x)) = NormSymbol.projection _ x.val

theorem signs (h : Nonreal L) : narrow L = Set.range (diagonal L) := by
  ext t
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨x,fun τ ↦ ?_,rfl⟩
    obtain ⟨y,hy⟩ := h (Complex.ofRealHom.comp τ)
    exact (hy (Complex.conj_ofReal (τ y))).elim

namespace Symbol
variable (A : Symbol W L)

def imaginary (h : Nonreal L) : ArtinCompatibility W L where
  ρ := A.ρ
  continuous := A.continuous
  surj := A.surj
  kernel x := by rw [A.kernel,signs h]
  local_map := A.local_map

theorem opened : IsOpenMap A.ρ := by
  haveI := ConjugateArtin.separated L
  haveI := compact_target L
  haveI := sigma_compact L
  haveI := top_ideles L
  exact open_image A.ρ A.continuous A.surj

theorem inertia_eq {l : RootIdeal L} (h : Above l v) (x : inertia l) :
    A.ρ (single v (onUnits v ((R.units L v l h).δ x))) = NormSymbol.projection _ x.val := by
  obtain ⟨φ,hφ⟩ := IntegralLevels.frobenius v l h
  let z : Frobenius L := ⟨v,l,φ,hφ⟩
  have e := A.local_map z (LocalWeil.incl z x)
  rw [(W.atFrob z).restriction,slot_unit] at e
  exact e

theorem unit_eq {l : RootIdeal L} (h : Above l v) (a : (integers v)ˣ) :
    ∃ x : inertia l, A.ρ (single v a) = NormSymbol.projection _ x.val := by
  obtain ⟨x,rfl⟩ := ((onUnits v).surjective.comp (R.units L v l h).quotient.surjective) a
  exact ⟨x,A.inertia_eq h x⟩

end Symbol

structure System (W : LocalWeil.Reciprocity R) where
  symbol : ∀ (L : Type u) [Field L] [NumberField L], Symbol W L

def System.global (G : System W) : GlobalReciprocity W :=
  ⟨fun L _ _ h ↦ (G.symbol L).imaginary h⟩

end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ArtinOpenQuotient
section


/-! # The finite quotient obtained from an open subgroup of finite ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Symbol
variable (A : Symbol W L) (U : Subgroup (Ideles L)) (o : IsOpen (U : Set (Ideles L)))

def enlarged := U ⊔ (diagonal L).range

abbrev Target := Ideles L ⧸ enlarged U

abbrev cls : Ideles L →* Target U := QuotientGroup.mk' _

theorem kernel_cls (x : Ideles L) : cls U x = 1 ↔ ∃ u ∈ U, ∃ a : Lˣ, u * diagonal L a = x := by
  change (x : Ideles L ⧸ enlarged U) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff,enlarged,Subgroup.mem_sup]
  exact ⟨fun ⟨u,h,y,⟨z,e⟩,hy⟩ ↦ ⟨u,h,z,by rwa [e]⟩,fun ⟨u,h,a,e⟩ ↦ ⟨u,h,_,⟨a,rfl⟩,e⟩⟩

theorem class_kill {x : Ideles L} (h : x ∈ U) : cls U x = 1 :=
  (kernel_cls U x).mpr ⟨x,h,1,by rw [map_one,mul_one]⟩

include o in
theorem open_enlarged : IsOpen (enlarged U : Set (Ideles L)) := by
  haveI := top_ideles L
  exact Subgroup.isOpen_mono le_sup_left o

include o in
theorem kernel_le : A.ρ.ker ≤ (cls U).ker := by
  haveI := top_ideles L
  intro x hx
  have sub : narrow L ⊆ (enlarged U : Set (Ideles L)) := by
    rintro _ ⟨a,_,rfl⟩
    exact (le_sup_right : (diagonal L).range ≤ enlarged U) ⟨a,rfl⟩
  apply (QuotientGroup.eq_one_iff _).mpr
  exact closure_minimal sub ((enlarged U).isClosed_of_isOpen (open_enlarged U o)) ((A.kernel x).mp hx)

def descend (o : IsOpen (U : Set (Ideles L))) : TopologicalAbelianization (GK L) →* Target U :=
  MonoidHom.liftOfSurjective _ A.surj ⟨cls U,A.kernel_le U o⟩

theorem descend_apply (x : Ideles L) : A.descend U o (A.ρ x) = cls U x := by
  let f := MonoidHom.liftOfSurjective (G₃:=Target U) A.ρ A.surj
  exact DFunLike.congr_fun (congrArg Subtype.val
    (f.symm_apply_apply ⟨cls U,A.kernel_le U o⟩)) x

def quotient (o : IsOpen (U : Set (Ideles L))) : GK L →* Target U :=
  (A.descend U o).comp (NormSymbol.projection (GK L))

theorem at_idele {x : Ideles L} {g : GK L} (h : A.ρ x = NormSymbol.projection _ g) :
    A.quotient U o g = cls U x := by
  rw [quotient,MonoidHom.comp_apply,← h,A.descend_apply]

theorem onto : Function.Surjective (A.quotient U o) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ y
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (commutator (GK L)).topologicalClosure (A.ρ x)
  exact ⟨g,A.at_idele U o hg.symm⟩

end Symbol
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.FiniteArtinQuotients
section


/-! # Finiteness and local constancy of the open Artin quotients -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Symbol
variable (A : Symbol W L) (U : Subgroup (Ideles L)) (o : IsOpen (U : Set (Ideles L)))

theorem locally : IsLocallyConstant (A.quotient U o) := by
  haveI := top_ideles L
  have h : IsLocallyConstant (A.descend U o) := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro y
    obtain ⟨x,rfl⟩ := A.surj y
    apply (A.opened.isQuotientMap A.continuous A.surj).isOpen_preimage.mp
    have eq : A.ρ ⁻¹' (A.descend U o ⁻¹' {A.descend U o (A.ρ x)}) =
        (fun z ↦ x⁻¹*z) ⁻¹' (enlarged U : Set (Ideles L)) := by
      ext z
      change A.descend U o (A.ρ z) = A.descend U o (A.ρ x) ↔ _
      rw [A.descend_apply,A.descend_apply,eq_comm]
      exact QuotientGroup.eq
    rw [eq]
    exact (open_enlarged U o).preimage (continuous_const.mul continuous_id)
  exact h.comp_continuous (show Continuous (NormSymbol.projection (GK L)) from
    QuotientGroup.continuous_mk)

include A o in
theorem finite : Finite (Target U) := by
  haveI := compact_galois (K:=L)
  have h := (A.locally U o).range_finite
  rwa [(A.onto U o).range_eq,Set.finite_univ_iff] at h

theorem inertial {l : RootIdeal L} (h : Above l v) (g : inertia l) :
    A.quotient U o g.val = cls U (single v (onUnits v ((R.units L v l h).δ g))) :=
  A.at_idele U o (A.inertia_eq h g)

theorem unramified (h : ∀ a, single v a ∈ U) : Primes.Unramified (A.quotient U o) v := by
  intro l hl g hg
  exact (A.inertial U o hl ⟨g,hg⟩).trans (class_kill U (h _))

end Symbol
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SinglePrimeReduction
section







/-! # Reduction of an integral idele modulo a single prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

open Symbol
namespace PrimeModulus
variable (v : Place L)

def residueIso : ResidueField (integers v) ≃+* residueAt v :=
  (RingEquiv.ofBijective _ (FiniteUnits.bijective_residue v)).symm

def red : (integers v)ˣ →* (residueAt v)ˣ :=
  (Units.mapEquiv (residueIso v).toMulEquiv).toMonoidHom.comp
    (Units.map (residue (integers v)).toMonoidHom)

theorem red_onto : Function.Surjective (red v) := by
  apply (Units.mapEquiv (residueIso v).toMulEquiv).surjective.comp
  intro x
  obtain ⟨y,hy⟩ := residue_surjective (R:=integers v) x.val
  have hu := (residue_ne_zero_iff_isUnit y).mp (hy ▸ x.ne_zero)
  exact ⟨hu.unit,Units.ext hy⟩

theorem integer_topology : IsTopologicalRing (integers v) where
  continuous_add := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_neg := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.neg

theorem red_lc : IsLocallyConstant (red v) := by
  haveI := compact_ring v
  haveI := integer_topology v
  have h : IsLocallyConstant (fun x : (integers v)ˣ ↦ residueIso v (residue _ x.val)) :=
    (Hermitian.reduction_lc.comp_continuous Units.continuous_val).comp (residueIso v)
  rw [IsLocallyConstant.iff_isOpen_fiber_apply] at h ⊢
  intro x
  convert h x using 1
  ext y
  exact ⟨fun f ↦ congrArg Units.val f,fun f ↦ Units.ext f⟩

def residues : (∀ w : Place L, (integers w)ˣ) →* (residueAt v)ˣ :=
  (red v).comp (Pi.evalMonoidHom _ v)

theorem principal (a : ∀ w : Place L, (integers w)ˣ) (x : (𝓞 L)ˣ)
    (h : integralUnits L a = diagonal L (Dwork.Hecke.asUnit L x)) :
    residues v a = reduceUnits v x := by
  have he : (a v).val = intoRing v x.val := by
    exact Subtype.ext (congrArg (fun y : Ideles L ↦ y.val (spectrum v)) h)
  apply Units.ext
  change residueIso v (residue _ (a v).val) = Ideal.Quotient.mk v.val x.val
  rw [he]
  apply (residueIso v).symm.injective
  rw [RingEquiv.symm_apply_apply]
  rfl

end PrimeModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.PrimeModulusUnits
section


/-! # The open unit subgroup of modulus one prime and its local symbol -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

open Symbol
namespace PrimeModulus
variable (v : Place L)

/-- Integral ideles reducing to one at the prescribed prime. -/
def level := (residues v).ker.map (integralUnits L)

theorem opened : IsOpen (level v : Set (Ideles L)) := by
  have h : IsOpen ((residues v).ker : Set (∀ w : Place L, (integers w)ˣ)) :=
    ((red_lc v).comp_continuous
      (show Continuous (fun x : (∀ w : Place L, (integers w)ˣ) ↦ x v) from
        continuous_apply v)).isOpen_fiber 1
  exact (integralUnits_open L).isOpenMap _ h

theorem included : level v ≤ (integralUnits L).range := by
  rintro _ ⟨a,_,rfl⟩
  exact ⟨a,rfl⟩

theorem elsewhere (h : w ≠ v) (a : (integers w)ˣ) : single w a ∈ level v := by
  refine ⟨Pi.mulSingle (f:=fun i : Place L ↦ (integers i)ˣ) w a,?_,rfl⟩
  change red v (Pi.mulSingle (f:=fun i : Place L ↦ (integers i)ˣ) w a v) = 1
  rw [Pi.mulSingle_eq_of_ne (Ne.symm h),map_one]

theorem local_kernel : (red v).ker ≤ ((cls (level v)).comp (single v)).ker := by
  intro a ha
  refine class_kill _ (x:=single v a) ⟨Pi.mulSingle (f:=fun i : Place L ↦ (integers i)ˣ) v a,?_,rfl⟩
  change red v (Pi.mulSingle (f:=fun i : Place L ↦ (integers i)ˣ) v a v) = 1
  rw [Pi.mulSingle_eq_same]
  exact ha

def localMap : (residueAt v)ˣ →* Target (level v) :=
  MonoidHom.liftOfSurjective (red v) (red_onto v) ⟨(cls (level v)).comp (single v),local_kernel v⟩

theorem on_units (x : (integers v)ˣ) :
    localMap v (red v x) = cls (level v) (single v x) := by
  let f := MonoidHom.liftOfSurjective (G₃:=Target (level v)) (red v) (red_onto v)
  exact DFunLike.congr_fun (congrArg Subtype.val
    (f.symm_apply_apply ⟨(cls (level v)).comp (single v),local_kernel v⟩)) x

theorem product (a : ∀ w : Place L, (integers w)ˣ) :
    localMap v (residues v a) = cls (level v) (integralUnits L a) := by
  rw [show residues v a = red v (a v) from rfl,on_units]
  let y : ∀ w : Place L, (integers w)ˣ := Pi.mulSingle v (a v)
  have e : integralUnits L y / integralUnits L a ∈ level v := by
    rw [← map_div]
    refine ⟨y / a,?_,rfl⟩
    change residues v (y / a) = 1
    rw [map_div,div_eq_one]
    change red v (y v) = red v (a v)
    rw [show y v = a v from Pi.mulSingle_eq_same (f:=fun i : Place L ↦ (integers i)ˣ) v _]
  exact div_eq_one.mp (show cls (level v) (integralUnits L y) /
    cls (level v) (integralUnits L a) = 1 by rw [← map_div];exact class_kill _ e)

end PrimeModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.InertiaGeneratesUnitImage
section



/-! # Finite support approximation on all local unit groups -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

theorem supported_product {ι : Type u} [DecidableEq ι] {M : ι → Type u} [∀ i, CommGroup (M i)]
    [∀ i, TopologicalSpace (M i)] (x : ∀ i, M i) :
    Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, Pi.mulSingle (f:=M) i (x i)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
  have hi : i ∈ s := hs (Finset.mem_singleton_self i)
  rw [Finset.prod_apply,Finset.prod_eq_single_of_mem i hi,Pi.mulSingle_eq_same]
  exact fun j _ hj ↦ Pi.mulSingle_eq_of_ne (Ne.symm hj) _

namespace Symbol
variable (A : Symbol W L) (D : Subgroup (GK L))

theorem unit_image
    (hc : IsClosed (D : Set (GK L)))
    (hi : ∀ w : Place L, ∀ l, Above l w → ∀ g, InertiaAt l g → g ∈ D) :
    (integralUnits L).range.map A.ρ ≤ D.map (NormSymbol.projection _) := by
  haveI := ConjugateArtin.separated L
  haveI := compact_galois (K:=L)
  have closed : IsClosed (D.map (NormSymbol.projection _) :
      Set (TopologicalAbelianization (GK L))) :=
    (hc.isCompact.image (show Continuous (NormSymbol.projection (GK L)) from
      QuotientGroup.continuous_mk)).isClosed
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  have cont := (A.continuous.comp (integralUnits_open L).continuous).tendsto x
  apply closed.mem_of_tendsto (cont.comp (supported_product x))
  apply Eventually.of_forall
  intro s
  simp only [Function.comp_apply,map_prod]
  apply Subgroup.prod_mem
  intro i _
  obtain ⟨l,h⟩ := prime_above i
  obtain ⟨g,hg⟩ := A.unit_eq h (x i)
  exact ⟨g.val,hi i l h g.val g.property,hg.symm⟩

end Symbol
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.PrimeModulusKernel
section


/-! # The kernel of the one-prime local symbol and the image of inertia -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

open Symbol
namespace PrimeModulus
variable (v : Place L)

theorem kernel : (localMap v).ker ≤ (reduceUnits v).range := by
  intro z hz
  obtain ⟨a,rfl⟩ := red_onto v z
  rw [MonoidHom.mem_ker,on_units,kernel_cls] at hz
  obtain ⟨_,⟨u,hu,rfl⟩,x,hx⟩ := hz
  let f : ∀ w : Place L, (integers w)ˣ := u⁻¹ * Pi.mulSingle (f:=fun i : Place L ↦ (integers i)ˣ) v a
  have he : integralUnits L f = diagonal L x := by
    unfold f
    rw [map_mul,map_inv]
    change (integralUnits L u)⁻¹ * single v a = _
    rw [← hx,inv_mul_cancel_left]
  obtain ⟨b,rfl⟩ := integral_unit (x:=x) ⟨f,he⟩
  refine ⟨b,(principal v f b he).symm.trans ?_⟩
  have h : residues v u = 1 := hu
  unfold f
  rw [map_mul,map_inv,h,inv_one,one_mul]
  change red v (Pi.mulSingle (f:=fun i : Place L ↦ (integers i)ˣ) v a v) = _
  rw [Pi.mulSingle_eq_same]

variable (A : Symbol W L)

theorem into_inertia (l : RootIdeal L) (h : Above l v) :
    (localMap v).range ≤ (inertia l).map (A.quotient (level v) (opened v)) := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨a,rfl⟩ := red_onto v z
  obtain ⟨g,hg⟩ := A.unit_eq h a
  exact ⟨g.val,g.property,(A.at_idele _ _ hg).trans (on_units v a).symm⟩

end PrimeModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end
