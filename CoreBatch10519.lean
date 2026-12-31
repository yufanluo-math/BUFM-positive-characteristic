import CoreBatch10507
import CoreBatch10498
import CoreBatch00497
import CoreBatch10394
import CoreBatch10048
import CoreBatch00757
import CoreBatch10387
import CoreBatch10247
import CoreBatch10373
import CoreBatch10366
import CoreBatch00283
import CoreBatch00751
import CoreBatch00287
import CoreBatch00269
import BUFM.JacobianPoints
import BUFM.RelativeAnnihilator
import BUFM.Subbase
import BUFM.SpanningOpen
import BUFM.NullityGrowth
import BUFM.TowerRegular
import BUFM.OneCocycles
import BUFM.ConeMap
import BUFM.RealCharacter
import BUFM.CocycleLoss


-- AnyWeightRoots
section



/-! # An ordinary unit character kills all roots of unity -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
namespace UnitScalars.DeepAxes
variable (D₁ : ∀ k, UnitScalars S₀ θ k) (r : LocalUnits X)
    {a b : ℕ} {c t : X.t → ℕ}


variable {D₁ r} {v : X.t}

omit [NumberField K] in
theorem kill_all_roots (D₀ : UnitScalars S₀ θ v)
    (s : Artin (L.primes v).val (L.w v)) (a : ℕ) (j : Fin (Fintype.card ι))
    (ζ : (localRing X v)ˣ) (hζ : IsOfFinOrder ζ) : D₀.unitCharacter s a j ζ = 1 := by
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  have ht : (D₀.unitCharacter s a j ζ)^m = 1 := by
    rw [← map_pow]
    exact D₀.unit_torsion s a j e (by rw [← pow_mul,mul_comm,h])
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes ((Fact.out : p.Prime).coprime_pow_of_not_dvd hm)
    (orderOf_dvd_of_pow_eq_one ht)
    (orderOf_dvd_of_pow_eq_one (BUFM.Patch.Coefficients.pow_group _))

theorem kill_close (h : DeepAxes D₁ a r t) (j : Fin (Fintype.card ι))
    (x : inertia (L.w v))
    (hx : UnitLevel.project (localRing X v) (t v) ((r v).δ x) = 1) :
    (D₁ v).localDiamond a j x = 1 := by
  obtain ⟨ζ,hζ,he⟩ := (project_one_iff (t v) _).mp hx
  have hy := h v j _ _ he
  rw [padded_unit,padded_unit,unit_value,kill_all_roots _ _ _ _ ζ hζ] at hy
  exact hy

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.kill_close


end


-- FieldStatements
section



/-! # The finite-image statements for the Galois group of the maximal field
The coefficient rings, support and topology are unchanged. Each assertion
is equivalent to the version on the canonical profinite quotient. -/

noncomputable section
namespace BUFM.Primes.GaloisModel
open Module NumberField IntermediateField BUFM.Reduction
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 340000

open PositiveBG IsLocalRing
open scoped PositiveBG.Boston

/-- Boston's unramified statement with the finite and coefficient
places defined on the base field. There is no hypothesis on the
reduction, and the characteristic of the ring is allowed to be composite. -/
def FiniteImage : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (S : Set (Place K)), S.Finite →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)],
    ringChar A ≠ 0 →
    (∀ v ∈ S, (ringChar (ResidueField A) : OK K) ∉ v.val) →
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ) (r : Gal S →* GLn n A), Continuous r → (Set.range r).Finite

/-- Every element of every inertia image at the coefficient prime is
torsion. Neither finiteness of inertia nor a common exponent is assumed. -/
def Inertial : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (S : Set (Place K)), S.Finite →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)],
    ringChar A ≠ 0 →
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ) (r : Gal S →* GLn n A), Continuous r →
      (∀ v : Place K, (ringChar (ResidueField A) : OK K) ∈ v.val →
        ∀ w, Above w v → ∀ g, InertiaAt w g → IsOfFinOrder (r (restriction S g))) →
      (Set.range r).Finite

/-- Finite image for separated local rings, with no finiteness hypothesis on the residue field. -/
def SeparatedFiniteImage : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (S : Set (Place K)), S.Finite →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsHausdorff (maximalIdeal A) A],
    ringChar A ≠ 0 →
    (∀ v ∈ S, (ringChar (ResidueField A) : OK K) ∉ v.val) →
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ) (r : Gal S →* GLn n A), Continuous r → (Set.range r).Finite

/-- Every element of every inertia image at the coefficient prime is
torsion. Neither finiteness of inertia nor a common exponent is assumed. -/
def SeparatedInertial : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (S : Set (Place K)), S.Finite →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsHausdorff (maximalIdeal A) A],
    ringChar A ≠ 0 →
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ) (r : Gal S →* GLn n A), Continuous r →
      (∀ v : Place K, (ringChar (ResidueField A) : OK K) ∈ v.val →
        ∀ w, Above w v → ∀ g, InertiaAt w g → IsOfFinOrder (r (restriction S g))) →
      (Set.range r).Finite

theorem inertial_iff : Boston.Inertial.{u,v} ↔ Inertial.{u,v} := by
  constructor
  · intro H K _ _ S hS A _ _ _ _ _ hA n r hr ht
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).continuous
    rw [← (identify S).surjective.range_comp r]
    refine H K S hS A hA n f hf ?_
    intro v hv w hw g hg
    change IsOfFinOrder (r ((identify S) (Boston.projection S g)))
    rw [identify_projection]
    exact ht v hv w hw g hg
  · intro H K _ _ S hS A _ _ _ _ _ hA n r hr ht
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).symm.toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).symm.continuous
    rw [← (identify S).symm.surjective.range_comp r]
    refine H K S hS A hA n f hf ?_
    intro v hv w hw g hg
    change IsOfFinOrder (r ((identify S).symm (restriction S g)))
    rw [identify_restriction]
    exact ht v hv w hw g hg

theorem away_iff : Boston.FiniteImage.{u,v} ↔ FiniteImage.{u,v} := by
  constructor
  · intro H K _ _ S hS A _ _ _ _ _ hA hu n r hr
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).continuous
    rw [← (identify S).surjective.range_comp r]
    exact H K S hS A hA hu n f hf
  · intro H K _ _ S hS A _ _ _ _ _ hA hu n r hr
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).symm.toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).symm.continuous
    rw [← (identify S).symm.surjective.range_comp r]
    exact H K S hS A hA hu n f hf

theorem separated_inertial_iff : Boston.SeparatedInertial.{u,v} ↔ SeparatedInertial.{u,v} := by
  constructor
  · intro H K _ _ S hS A _ _ _ hA n r hr ht
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).continuous
    rw [← (identify S).surjective.range_comp r]
    refine H K S hS A hA n f hf ?_
    intro v hv w hw g hg
    change IsOfFinOrder (r ((identify S) (Boston.projection S g)))
    rw [identify_projection]
    exact ht v hv w hw g hg
  · intro H K _ _ S hS A _ _ _ hA n r hr ht
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).symm.toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).symm.continuous
    rw [← (identify S).symm.surjective.range_comp r]
    refine H K S hS A hA n f hf ?_
    intro v hv w hw g hg
    change IsOfFinOrder (r ((identify S).symm (restriction S g)))
    rw [identify_restriction]
    exact ht v hv w hw g hg

theorem separated_away_iff : Boston.SeparatedFiniteImage.{u,v} ↔ SeparatedFiniteImage.{u,v} := by
  constructor
  · intro H K _ _ S hS A _ _ _ hA hu n r hr
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).continuous
    rw [← (identify S).surjective.range_comp r]
    exact H K S hS A hA hu n f hf
  · intro H K _ _ S hS A _ _ _ hA hu n r hr
    letI := (maximalIdeal A).adicTopology
    let f := r.comp (identify S).symm.toMulEquiv.toMonoidHom
    have hf : Continuous f := hr.comp (identify S).symm.continuous
    rw [← (identify S).symm.surjective.range_comp r]
    exact H K S hS A hA hu n f hf


end BUFM.Primes.GaloisModel
end

end


-- FieldOnePlace
section



/-! # One inertia group per supported place on the maximal field -/
noncomputable section
namespace BUFM.Primes.GaloisModel
open Matrix Module IsLocalRing BUFM.Reduction
open PositiveBG PositiveBG.Boston
open scoped Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {n p : ℕ}

variable {A : Type v} [CommRing A]

def AtOne (p : ℕ) (r : Gal S →* GLn n A) : Prop :=
  ∀ v ∈ S, (p : OK K) ∈ v.val →
  ∃ w, Above w v ∧ ∀ g, InertiaAt w g → IsOfFinOrder (r (restriction S g))

theorem atOne_iff (r : Gal S →* GLn n A) :
    AtOne p r ↔ ∀ v : Place K, (p : OK K) ∈ v.val →
      ∀ w, Above w v → ∀ g, InertiaAt w g → IsOfFinOrder (r (restriction S g)) := by
  constructor
  · intro h v hv w hw g hg
    have H : torsionAtOne p (r.comp (identify S).toMulEquiv.toMonoidHom) := by
      intro x hx hp
      obtain ⟨y,hy,t⟩ := h x hx hp
      refine ⟨y,hy,fun σ hσ ↦ ?_⟩
      change IsOfFinOrder (r ((identify S) (projection S σ)))
      rw [identify_projection]
      exact t σ hσ
    have a : IsOfFinOrder (r ((identify S) (projection S g))) := H.all v hv w hw g hg
    rwa [identify_projection] at a
  · intro h v _ hv
    obtain ⟨w,hw⟩ := prime_above v
    exact ⟨w,hw,h v hv w hw⟩

def Selected : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (S : Set (Place K)), S.Finite →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)],
    ringChar A ≠ 0 →
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ) (r : Gal S →* GLn n A), Continuous r →
      AtOne (ringChar (ResidueField A)) r → (Set.range r).Finite

def SeparatedSelected : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (S : Set (Place K)), S.Finite →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsHausdorff (maximalIdeal A) A],
    ringChar A ≠ 0 →
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ) (r : Gal S →* GLn n A), Continuous r →
      AtOne (ringChar (ResidueField A)) r → (Set.range r).Finite

theorem selected_iff : Selected.{u,v} ↔ Inertial.{u,v} := by
  constructor
  · intro h K _ _ S hS A _ _ _ _ _ ha n r hc ht
    exact h K S hS A ha n r hc ((atOne_iff r).mpr ht)
  · intro h K _ _ S hS A _ _ _ _ _ ha n r hc ht
    exact h K S hS A ha n r hc ((atOne_iff r).mp ht)

theorem separated_selected_iff : SeparatedSelected.{u,v} ↔ SeparatedInertial.{u,v} := by
  constructor
  · intro h K _ _ S hS A _ _ _ ha n r hc ht
    exact h K S hS A ha n r hc ((atOne_iff r).mpr ht)
  · intro h K _ _ S hS A _ _ _ ha n r hc ht
    exact h K S hS A ha n r hc ((atOne_iff r).mp ht)

end BUFM.Primes.GaloisModel
end

end


-- GaloisCompletions
section





/-! # Prescribing one finite completion at each base prime

For a finite Galois extension, recover the identifications of all upper fields
from one of them. Keep track of the global embedding and of the lower field
separately. In particular, this works also for nontrivial local extensions.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
namespace BUFM.PositiveBG.Completions
open Module NumberField Reduction Primes Induction PadicInt
open PlaceRing SinglePlace.Induction FiniteUnits Avoidance
open ConjugateArtin
open scoped NumberField Classical
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {w w' : Place L}

theorem compare_places [IsGalois K L] (e : Reduction.below K w = v)
    (e' : Reduction.below K w' = v) :
    ∃ (σ : L ≃ₐ[K] L) (d : fieldAt w ≃+* fieldAt w'),
      (∀ a : L, d (intoField w a) = intoField w' (σ a)) ∧
      (∀ y : fieldAt v, d (IdeleBase.fields e y) = IdeleBase.fields e' y) := by
  obtain ⟨σ,hσ⟩ := PlaceRing.relate (e.trans e'.symm)
  let j : L ≃ₐ[ℚ] L := σ.restrictScalars ℚ
  have hh : Over j w w' := by
    intro x
    have t := hσ x 1
    rw [pow_one,pow_one] at t
    exact t
  refine ⟨σ,hh.field,hh.field_global,?_⟩
  have he : hh.field ∘ IdeleBase.fields e = IdeleBase.fields e' := by
    apply (SplitPlace.dense v).equalizer
      (hh.field_continuous.comp (IdeleBase.fields_cts e)) (IdeleBase.fields_cts e')
    funext a
    change hh.field (IdeleBase.fields e (intoField v a)) = IdeleBase.fields e' (intoField v a)
    rw [IdeleBase.global,IdeleBase.global,Over.field_global]
    exact congrArg (intoField w') (σ.commutes a)
  exact congrFun he

theorem disjoint_of_intersection {L B : AlgebraicField K} [NumberField L]
    [FiniteDimensional K B] [IsGalois K B] (hd : L ⊓ B = ⊥) : L.LinearDisjoint B := by
  have h := Avoidance.field_disjoint (FieldView.fromSubfield L) (B:=B)
  rw [FieldView.natural_range] at h
  exact h hd

end BUFM.PositiveBG.Completions

#print axioms BUFM.PositiveBG.Completions.compare_places
#print axioms BUFM.PositiveBG.Completions.disjoint_of_intersection


end
end


-- AnyGlobalModels
section






/-! # Local spherical models on the actual definite space with arbitrary auxiliary cuts -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open CompactPoints UnitScalars UnitScalars.DeepAxes Jacquet Isobaric Isobaric.Chamber
open BUFM.Control.FixedDepth.AnyAux
universe u
namespace LocalIndices.Roster
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K]
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p b₀ : ℕ} [Fact p.Prime] [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
    (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {G : Type u} [Group G] [MulAction G D.A]
attribute [local instance] act actOld
open scoped Classical

/-- Away from the three factors, the original spherical site is unchanged. -/
theorem site_after_arbitrary_cut (q : D.model.Part G) (z : FixedPlace N)
    (hu : Bundle.avoids q z.z.v)
    (H : Subgroup (primary X).GroupAt) (Y : Subgroup (Panel.ProductGroup (oldFamily X) ι))
    (W : Subgroup G) :
    (D.site X sp z).standard
      (q.refineAt ((D.o X).refineAt ((D.c X).refineAt D.B.base H) Y) W) := by
  have hf : (D.o X).Apart (D.site X sp z).factor :=
    (D.spherical sp z).off (D.old_away X z.hv)
  have he : q.Apart (D.site X sp z).factor := (D.spherical sp z).off hu
  obtain ⟨ht,hc,_⟩ := D.standard X sp z
  exact ((((box_of_isolates (e:=(D.site X sp z).factor) ht).refineAway hc H).refineAway hf Y
    ).refineAway he W).isolates

/-- An arbitrary family of good labels, possibly repeated, need only avoid
the auxiliary factor at those places where the operators are requested. -/
theorem local_models_at
    (hA : D.AutomorphicDecomposition A' M) (hC : A'.Classification M j)
    (hN : D'.Normalized) {I : Type u} (r : I → FixedPlace N)
    (q : D.model.Part G) (hu : ∀ i, Bundle.avoids q (r i).z.v)
    (H : Subgroup (primary X).GroupAt) (Y : Subgroup (Panel.ProductGroup (oldFamily X) ι))
    (W : Subgroup G) :
    LocalModels F D.model
      (q.refineAt ((D.o X).refineAt ((D.c X).refineAt D.B.base H) Y) W)
      ((D.reps X sp).reindex r) := by
  let V := (Set.range fun i ↦ (r i).z.v)ᶜ
  have ho (v) (hv : v ∉ V) : v ∈ Set.range fun i ↦ (r i).z.v :=
    not_not.mp hv
  have ht (v) (hv : v ∉ V) : v ∉ S := by
    obtain ⟨i,rfl⟩ := ho v hv
    exact (r i).hv
  have h₀ := (D.D.base_away V).refine (D.c X) H (fun v hv ↦ D.primary_away X (ht v hv))
  have h₁ := h₀.refine (D.o X) Y (fun v hv ↦ D.old_away X (ht v hv))
  have h₂ := h₁.refine q W (by
    intro v hv
    obtain ⟨i,rfl⟩ := ho v hv
    exact hu i)
  intro Y₀ a ha i
  obtain ⟨σ,_,hσ⟩ := hA.functions a
  let z := r i
  have hz : z.z.v ∉ V := fun hz ↦ hz ⟨i,rfl⟩
  have hs := (hσ.fixed z.z.v z.hv).mpr (h₂.spherical ha _ hz)
  have he := hN.spherical σ _ hs
  refine ⟨ι,inferInstance,Primes.norm z.z.v,ComplexRoots.root j.toRingHom z.z.v,
    M.parameters j z.z (D'.localChange σ z.z.v),D.site X sp z,
    ComplexRoots.square j.toRingHom z.z.v,D.site_after_arbitrary_cut X sp q z (hu i) H Y W,?_⟩
  exact hσ.spherical X sp hC z he ⟨Equiv.refl ι,rfl⟩

theorem local_models
    (hA : D.AutomorphicDecomposition A' M) (hC : A'.Classification M j)
    (hN : D'.Normalized) {V₀ : Set (Place K)} (h : S ⊆ V₀)
    (q : D.model.Part G) (hu : ∀ i : GoodIndex ρ V₀, Bundle.avoids q i.z.v)
    (H : Subgroup (primary X).GroupAt) (Y : Subgroup (Panel.ProductGroup (oldFamily X) ι))
    (W : Subgroup G) :
    LocalModels F D.model
      (q.refineAt ((D.o X).refineAt ((D.c X).refineAt D.B.base H) Y) W)
      ((D.reps X sp).reindex (toFixed N h)) :=
  D.local_models_at X sp hA hC hN (toFixed N h) q hu H Y W

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.local_models

end


-- AnyGlobalFamily
section



/-! # The three actual local factors on an arbitrary disjoint finite family -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open CompactPoints UnitScalars UnitScalars.DeepAxes Jacquet Isobaric Isobaric.Chamber
open BUFM.Control.FixedDepth.AnyAux
universe u
namespace LocalIndices.Roster
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K]
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p b₀ : ℕ} [Fact p.Prime] [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
    (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {G : Type u} [Group G] [MulAction G D.A]
attribute [local instance] act actOld
open scoped Classical

variable {V₀ : Set (Place K)} {Q : Type u} [Finite Q] {v : Q ↪ Place K}
    {W₁ : Q → Panel.Place.{u}}

/-- The data at an auxiliary family. Both sets of labels and the operators
are those of the chosen definite roster. Only the three level subgroups vary. -/
structure FamilyInputs (h : S ⊆ V₀) (F : Type u) [Field F]
    [MulAction (Panel.ProductGroup W₁ ι) D.A]
    (q : D.model.Part (Panel.ProductGroup W₁ ι)) : Prop where
  parts : ThreeParts q (D.c X) (D.o X) (initial X)
    (Panel.hyperspecial W₁ ι) (Panel.iw (oldFamily X) ι) D.B.base
    ((D.reps X sp).reindex (toFixed N h)) D.D.primaryLevel
  positive : Lists (allFactors (primary X).N) (primary X).s
    ((D.reps X sp).reindex (toFixed N h)).positive
  near : OrdinaryGroup.EntryTopology q
  faithful : Nonempty Q → ∀ g ∈ D.model.Γ, q.proj g = 1 → g = 1
  pieces : ∃ W : D.model.SmoothPieces F, ∀ i, D.model.AutomorphicPart (W.space i)
  models : ∀ (H : Subgroup (primary X).GroupAt) (Y : Subgroup (Panel.ProductGroup (oldFamily X) ι))
      (W : Subgroup (Panel.ProductGroup W₁ ι)),
    LocalModels F D.model
      (q.refineAt ((D.o X).refineAt ((D.c X).refineAt D.B.base H) Y) W)
      ((D.reps X sp).reindex (toFixed N h))

/-- The family may have any finite cardinality, including zero. Every
operator indexed outside V₀ is supported away from the new factors. -/
theorem family_inputs [CharZero F]
    (hA : D.AutomorphicDecomposition A' M) (hC : A'.Classification M j)
    (hN : D'.Normalized) (h : S ⊆ V₀) (f : D.B.Family ι v W₁)
    (he : ∀ k, v k ∉ S) (hv : Set.range v ⊆ V₀)
    (hm : ∀ k, (f.unit k).Preserves ((W₁ k).hyp ι)) :
    letI := f.action D.D
    D.FamilyInputs X sp h F (f.part D.D) := by
  letI := f.action D.D
  letI : NonarchimedeanGroup D.model.H := D.B.nonarchH
  have hu (i : GoodIndex ρ V₀) : Bundle.avoids (f.part D.D) i.z.v :=
    f.avoid D.D fun hi ↦ i.outside (hv hi)
  have ht (i : X.t) (k : Q) : above X i ≠ v k :=
    fun e ↦ he k (e ▸ (L.primes i).property)
  have ho (i : X.s) (k : Q) : old X i ≠ v k :=
    fun e ↦ he k (e ▸ (L.primes i).property)
  refine ⟨?_,D.step X sp,f.near D.D,f.faithful_all D.D,D.D.at_base.decomposition j,
    D.local_models X sp hA hC hN h (f.part D.D) hu⟩
  refine ⟨D.D.at_base,D.origin X,D.original_old X,f.maximal hm,
    f.apart D.D (D.source X) (fun k i ↦ (ht i k).symm),
    f.apart D.D (D.previous X) (fun k i ↦ (ho i k).symm),
    (D.source X).apart D.D f ht,(D.previous X).apart D.D f ho,
    D.reverse X,D.separate X,?_⟩
  intro i b
  let z := toFixed N h i
  exact (D.spherical sp z).outside (hu i)
    (D.primary_away X z.hv) (D.old_away X z.hv) b

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.family_inputs

end


-- AnyGlobalSplit
section



/-! # Arbitrary finite sets of split auxiliary primes on the same definite roster -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open CompactPoints UnitScalars UnitScalars.DeepAxes Jacquet Isobaric Isobaric.Chamber
open BUFM.Control.FixedDepth.AnyAux
universe u
namespace LocalIndices.Roster
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K]
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p b₀ : ℕ} [Fact p.Prime] [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
    (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {G : Type u} [Group G] [MulAction G D.A]
attribute [local instance] act actOld
open scoped Classical

variable {V₀ : Set (Place K)} {Q : Type u} [Finite Q]

/-- Choosing lifts of Frobenius only produces coordinates. The support
and every residue field appearing in the conclusion are fixed in advance. -/
theorem at_split_primes [CharZero F]
    (hA : D.AutomorphicDecomposition A' M) (hC : A'.Classification M j)
    (hN : D'.Normalized) (h : S ⊆ V₀) (v : Q ↪ Place K)
    (he : ∀ k, v k ∉ S) (hv : Set.range v ⊆ V₀)
    (hs : ∀ k, Completions.SplitAt J (v k)) :
    ∃ (_ : MulAction (Panel.ProductGroup (fun k ↦ panel (v k)) ι) D.A)
      (q : D.model.Part (Panel.ProductGroup (fun k ↦ panel (v k)) ι)),
        D.FamilyInputs X sp h F q := by
  have hex (k : Q) : ∃ b : D.B.Chart ι (v k) (panel (v k)),
      b.Preserves ((panel (v k)).hyp ι) := by
    obtain ⟨w,hw⟩ := prime_above (v k)
    obtain ⟨g,hg⟩ := IntegralLevels.frobenius (v k) w hw
    let z : Frobenius K := ⟨_,_,g,hg⟩
    exact ⟨D.away z (he k) (hs k),D.largest z (he k) (hs k)⟩
  choose b hb using hex
  let f : D.B.Family ι v (fun k ↦ panel (v k)) := ⟨b⟩
  exact ⟨f.action D.D,f.part D.D,D.family_inputs X sp hA hC hN h f he hv hb⟩

omit [Fact p.Prime] [Finite Q] in
/-- The two exponents are the prescribed diagonal order and the bound on
stabilizers. No comparison between the orders at distinct primes is used. -/
theorem residue_depth (v : Q ↪ Place K) (a : Q → ℕ) (b : ℕ)
    (h : ∀ k, p^(a k+b) ∣ Primes.norm (v k) - 1) :
    ∀ k, p^(a k+b) ∣ Nat.card (panel (v k)).K - 1 := by
  intro k
  rw [Nat.card_eq_fintype_card,PlaceRing.size]
  exact h k

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.at_split_primes

end


-- AnyGlobalCartan
section



/-! # Transfers for two away characters on a common Cartan level -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open IsLocalRing Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Λ Y Z : Type u} [CommGroup Ω] [CommGroup Λ] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    [MulAction (GroupOf X.WeightIndex (p^a) × Λ) Z]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {Sz : Site R O (GroupOf X.WeightIndex (p^a) × Λ) Z}

    {χ : V →* Λ}
    {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v} {J : Ray D c Sy} {E : Ray D c Sz}
    {Ξ Ψ : Type u} [CommGroup Ξ] [CommGroup Ψ] [Finite Ξ] [Finite Ψ]
    {σ : GroupOf X.WeightIndex (p^a) × Ω →* Ξ}
    {τ : GroupOf X.WeightIndex (p^a) × Λ →* Ψ}
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]

theorem CartanAt.transfer (d : CartanAt ψ h ht J) (f : CartanAt χ h ht E)
    (U : Cut Sy σ) (W : Cut Sz τ) (q : Ψ →* Ξ)
    (hτ : Function.Surjective τ)
    (hη : ∀ x (y : V), σ (x,ψ y) = q (τ (x,χ y))) :
    U.site.IntegralTransfer W.site q := by
  apply Cut.across_rays J E U W q hτ (d.base.trans f.base.symm)
  intro u v huv
  have hm : u.val ∈ c.refineAt V (allFactors (lower X ht).K) := d.base ▸ u.prop
  let x : allFactors (lower X ht).K := ⟨c.proj u.val,hm.2⟩
  let y : V := ⟨u.val,hm.1⟩
  rw [d.read u x y rfl rfl,f.read v x y (congrArg c.proj huv.symm) huv.symm]
  exact hη _ _

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.transfer

end


-- LocalScopeLift
section



/-! # The lifting criterion and the tangent space in a second presentation

Substitutions between ambient rings only need to be inverse modulo the
equations. In particular the number of coordinates is allowed to change.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Conormal
open Jet
universe u
variable {Λ R S B : Type u} [CommRing Λ] [CommRing R] [CommRing S] [CommRing B]
    {I : Ideal R} {J : Ideal S} {l : Λ →+* R} {k : Λ →+* S}

structure RePresent (l : Λ →+* R) (I : Ideal R) (k : Λ →+* S) (J : Ideal S) where
  up : R →+* S
  down : S →+* R
  up_base : ∀ a, up (l a) = k a
  down_base : ∀ a, down (k a) = l a
  up_mem : ∀ x ∈ I, up x ∈ J
  down_mem : ∀ y ∈ J, down y ∈ I
  left : ∀ x, down (up x) - x ∈ I
  right : ∀ y, up (down y) - y ∈ J

namespace RePresent
variable (h : RePresent l I k J) {t : S →+* B} {z : B}

theorem up_ker (ht : J ≤ RingHom.ker t) : I ≤ RingHom.ker (t.comp h.up) :=
  fun x hx ↦ ht (h.up_mem x hx)

theorem right_apply (ht : J ≤ RingHom.ker t) (y : S) : t (h.up (h.down y)) = t y := by
  have e := RingHom.mem_ker.mp (ht (h.right y))
  rwa [map_sub, sub_eq_zero] at e

theorem left_apply {a : R →+* B} (ha : I ≤ RingHom.ker a) (x : R) :
    a (h.down (h.up x)) = a x := by
  have e := RingHom.mem_ker.mp (ha (h.left x))
  rwa [map_sub, sub_eq_zero] at e

theorem annihilates (ha : Annihilates l I (t.comp h.up) z) :
    Annihilates k J t z := by
  intro A E F _ _ _ _ _ _ _ _ _ e e' j f hw hj hz hi ht hs
  have hq : J ≤ RingHom.ker (e.pr.comp f) := fun y hy ↦ hi ⟨y,hy⟩
  have hs' : Function.Surjective (e.pr.comp (f.comp h.up)) := by
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨h.down y,h.right_apply hq y⟩
  obtain ⟨u,hu,hb,hk⟩ := ha e e' j (f.comp h.up) hw hj hz
    (fun x ↦ hi ⟨_,h.up_mem _ x.property⟩) (fun x ↦ ht _) hs'
  refine ⟨u.comp h.down,?_,?_,fun y ↦ hk ⟨_,h.down_mem _ y.property⟩⟩
  · intro y
    exact (hu _).trans ((hj _).trans ((h.right_apply hq y).trans (hj _).symm))
  intro a
  rw [RingHom.comp_apply,h.down_base,hb,RingHom.comp_apply,RingHom.comp_apply,
    h.up_base,RingHom.comp_apply]

def points (ht : J ≤ RingHom.ker t) :
    Points l (t.comp h.up) I ≃ Points k t J where
  toFun x := ⟨x.val.comp h.down, fun y ↦
    (x.property.1 _).trans (h.right_apply ht y), fun a ↦ by
      rw [RingHom.comp_apply,h.down_base,x.property.2.1,RingHom.comp_apply,h.up_base],
    fun y hy ↦ x.property.2.2 (h.down_mem y hy)⟩
  invFun y := ⟨y.val.comp h.up, fun x ↦ y.property.1 _, fun a ↦ by
      rw [RingHom.comp_apply,h.up_base,y.property.2.1,RingHom.comp_apply,h.up_base],
    fun x hx ↦ y.property.2.2 (h.up_mem x hx)⟩
  left_inv x := Subtype.ext (RingHom.ext (h.left_apply x.property.2.2))
  right_inv y := Subtype.ext (RingHom.ext (h.right_apply y.property.2.2))

end RePresent
end BUFM.Conormal
end

#print axioms BUFM.Conormal.RePresent.annihilates
#print axioms BUFM.Conormal.RePresent.points


end


-- LocalScopeVariables
section




/-! # Changing sets of variables in a power series presentation

Lift the coordinates of either presentation into the other power series
ring. The finite tangent counts agree at every level.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Conormal.RePresent
open MvPowerSeries Jet Series IsLocalRing KernelSize
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 165000
variable {Λ σ τ B A : Type u} [CommRing Λ] [Fintype σ] [Fintype τ] [CommRing B] [CommRing A]
    {I : Ideal (MvPowerSeries σ Λ)} {J : Ideal (MvPowerSeries τ Λ)}
    {f : MvPowerSeries σ Λ →+* A} {g : MvPowerSeries τ Λ →+* A}

section Substitution
variable [IsLocalRing Λ] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]

omit [Fintype τ] in
theorem lift_coordinates [IsAdicComplete (maximalIdeal (MvPowerSeries τ Λ)) (MvPowerSeries τ Λ)]
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : f.comp (C σ Λ) = g.comp (C τ Λ)) :
    ∃ v : MvPowerSeries σ Λ →+* MvPowerSeries τ Λ,
      (∀ a, v (C σ Λ a) = C τ Λ a) ∧ ∀ x, g (v x) = f x := by
  haveI := IsLocalHom.of_surjective f hf
  have hx (i : σ) : f (X i) ∈ maximalIdeal A :=
    fun hu ↦ variable_mem i (isUnit_of_map_unit f _ hu)
  choose z hz using (fun i : σ ↦ hg (f (X i)))
  have hZ (i : σ) : z i ∈ maximalIdeal (MvPowerSeries τ Λ) := by
    intro hu
    exact hx i ((hz i) ▸ (hu.map g))
  obtain ⟨v,hv,hw⟩ := at_complete (maximalIdeal _) (C τ Λ) z hZ
  refine ⟨v,hv,fun x ↦ ?_⟩
  have hc (a) : (g.comp v) (C σ Λ a) = f (C σ Λ a) :=
    (congrArg g (hv a)).trans (DFunLike.congr_fun he.symm a)
  have he' (i : σ) : (g.comp v) (X i) = f (X i) :=
    (congrArg g (hw i)).trans (hz i)
  exact Patch.eq_of_precisions (maximalIdeal A) fun n ↦ Ideal.Quotient.eq.mpr
    (compare_hom _ _ hc he' hx n x)

theorem common_quotient [IsAdicComplete (maximalIdeal (MvPowerSeries τ Λ)) (MvPowerSeries τ Λ)]
    [IsAdicComplete (maximalIdeal (MvPowerSeries σ Λ)) (MvPowerSeries σ Λ)]
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : f.comp (C σ Λ) = g.comp (C τ Λ))
    (hi : RingHom.ker f = I) (hj : RingHom.ker g = J) :
    ∃ h : RePresent (C σ Λ) I (C τ Λ) J, ∀ x, g (h.up x) = f x := by
  subst I J
  obtain ⟨u,hu,h₁⟩ := lift_coordinates hf hg he
  obtain ⟨w,hw,h₂⟩ := lift_coordinates hg hf he.symm
  exact ⟨⟨u,w,hu,hw,fun x hx ↦ (h₁ x).trans hx,fun y hy ↦ (h₂ y).trans hy,
    fun x ↦ by rw [RingHom.mem_ker,map_sub,h₂,h₁,sub_self],
    fun y ↦ by rw [RingHom.mem_ker,map_sub,h₁,h₂,sub_self]⟩,h₁⟩

end Substitution

variable (h : RePresent (C σ Λ) I (C τ Λ) J) {s : Finset I} {t : Finset J}

theorem kernel_order [IsLocalRing Λ] [IsLocalRing B] [Finite B]
    (z : MvPowerSeries τ Λ →+* B) (hz : J ≤ RingHom.ker z)
    (hs : Full s) (ht : Full t) :
    Nat.card (LinearMap.ker (jacobian (z.comp h.up) s).mulVecLin) =
    Nat.card (LinearMap.ker (jacobian z t).mulVecLin) :=
  Nat.card_congr (((jacobianPoints (h.up_ker hz) hs).trans (h.points hz)).trans
    (jacobianPoints hz ht).symm)

variable {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Finite (ResidueField D)]

theorem cut_order [IsLocalRing Λ] (z : MvPowerSeries τ Λ →+* D)
    (hz : J ≤ RingHom.ker z) (hs : Full s) (ht : Full t) (n : ℕ) :
    KernelSize.order (jacobian (z.comp h.up) s) n = KernelSize.order (jacobian z t) n := by
  letI := Polar.Presentation.local_cut D n
  letI := Polar.Presentation.finite_cut_ring D n
  apply h.kernel_order ((KernelSize.cut D n).comp z) _ hs ht
  intro x hx
  rw [RingHom.mem_ker,RingHom.comp_apply, RingHom.mem_ker.mp (hz hx),map_zero]

end BUFM.Conormal.RePresent
end

#print axioms BUFM.Conormal.RePresent.common_quotient
#print axioms BUFM.Conormal.RePresent.cut_order


end


-- LocalScopeNullity
section


/-! # Equality of finite kernel orders determines the generic nullity

The two matrices need not have the same size. A single sufficiently
deep truncation bounds the fixed elementary-divisor factors.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.KernelSize
open IsLocalRing Characters
universe u
variable {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Finite (ResidueField D)] {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (F : Type*) [Field F] [Algebra D F] [IsFractionRing D F]
    {A : Matrix I J D} {B : Matrix K L D}

theorem nullity_le_of_orders (h : ∀ n, order A n ≤ order B n) :
    nullity (A.map (algebraMap D F)) ≤ nullity (B.map (algebraMap D F)) := by
  classical
  obtain ⟨s,hs,⟨U⟩⟩ := integral_split F A
  obtain ⟨t,ht,⟨V⟩⟩ := integral_split F B
  let a := nullity (A.map (algebraMap D F))
  let b := nullity (B.map (algebraMap D F))
  let n := index t ^ Nat.card L * index s ^ a
  haveI : Finite (Trunc D n) := finite_pow D _
  have h₁ : Nat.card (times (Trunc D n) (cut D n s)).ker ≤ index s :=
    ann_le _ Ideal.Quotient.mk_surjective hs
  have h₂ : Nat.card (times (Trunc D n) (cut D n t)).ker ≤ index t :=
    ann_le _ Ideal.Quotient.mk_surjective ht
  apply power_compare (exceeds D n)
  calc
    _ ≤ order A n * index s ^ a :=
      (U.map (cut D n)).lower.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ a))
    _ ≤ order B n * index s ^ a := Nat.mul_le_mul_right _ (h n)
    _ ≤ (Nat.card (Trunc D n) ^ b * index t ^ Nat.card L) * index s ^ a :=
      Nat.mul_le_mul_right _ ((V.map (cut D n)).upper.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)))
    _ = _ := mul_assoc _ _ _

theorem nullity_of_orders (h : ∀ n, order A n = order B n) :
    nullity (A.map (algebraMap D F)) = nullity (B.map (algebraMap D F)) :=
  le_antisymm (nullity_le_of_orders F (fun n ↦ (h n).le))
    (nullity_le_of_orders F (fun n ↦ (h n).symm.le))

end BUFM.KernelSize
end

#print axioms BUFM.KernelSize.nullity_of_orders


end


-- LocalScopeRank
section



/-! # Independent equations at a valuation in any compatible coordinates

The finite tangent estimates are used on the original arithmetic tower.
The second presentation has the same finite kernels. Its equations are
tested by the transported lifting criterion before taking the generic rank.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Finite (ResidueField D)]
    {p : ℕ} [Fact p.Prime] {α : D} {s : MvPowerSeries (Position ξ ι T J) Λ →+* D}
    {loss : ℕ} {sharp : Bool} {b : Finset A.ideal}


set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
variable {τ : Type u} [Fintype τ] {I : Ideal (MvPowerSeries τ Λ)}
    (D₁ : RePresent (MvPowerSeries.C (Position ξ ι T J) Λ) A.ideal (MvPowerSeries.C τ Λ) I)
    {z : MvPowerSeries τ Λ →+* D} [CharP (ResidueField D) p]
    [IsNoetherianRing (MvPowerSeries τ Λ)]

omit [IsNoetherianRing (MvPowerSeries τ Λ)] in
theorem nullity_after_change (H : A.Comparisons σ p (z.comp D₁.up) α loss true)
    (F : Type*) [Field F] [Algebra D F] [IsFractionRing D F]
    (hσ : Diagonal K σ) (ht : I ≤ RingHom.ker z) (ha : α ≠ 0) {c : Finset I} (hc : Full c) :
    Fintype.card ι * Fintype.card J =
      nullity (Series.jacobian ((algebraMap D F).comp z) c) + loss := by
  obtain ⟨a₀, h₀⟩ := exists_full A.ideal
  have h₁ : A.ideal ≤ RingHom.ker (z.comp D₁.up) := D₁.up_ker ht
  have hh := H.dimension F hσ h₁ ha h₀
  rw [AtPoint.excess,if_pos rfl,add_zero] at hh
  have he : nullity (Series.jacobian ((algebraMap D F).comp (z.comp D₁.up)) a₀) =
      nullity (Series.jacobian ((algebraMap D F).comp z) c) :=
    KernelSize.nullity_of_orders F (A := Series.jacobian (z.comp D₁.up) a₀)
      (B := Series.jacobian z c) (D₁.cut_order z ht h₀ hc)
  exact (le_antisymm hh.1 hh.2).trans (congrArg (· + loss) he)

variable [IsAdicComplete (maximalIdeal D) D] [Finite (ResidueField Λ)]

theorem local_equations_after_change (H : A.Comparisons σ p (z.comp D₁.up) α loss true)
    (W : A.Arithmetic σ p (z.comp D₁.up) α)
    (F : Type*) [Field F] [Algebra D F] [IsFractionRing D F] [DecidableEq (↥I)]
    (hσ : Diagonal K σ) (hs : Ideal.map z (maximalIdeal _) ≤ maximalIdeal D)
    (ht : I ≤ RingHom.ker z) (ha : α ≠ 0) :
    ∃ c : Finset I, Conormal.Generates ((algebraMap D F).comp z) c ∧
      c.card + Fintype.card ι * Fintype.card J = Fintype.card τ + loss ∧
      ∃ M : Matrix τ (↥c) F, Series.jacobian ((algebraMap D F).comp z) c * M = 1 := by
  haveI := residue_series (τ := τ) (Λ := Λ)
  have lift (n : ℕ) :
      Conormal.Annihilates (MvPowerSeries.C τ Λ) I ((modAt (maximalIdeal D) n).comp z)
        (modAt (maximalIdeal D) n (α^4)) := by
    apply Conormal.RePresent.annihilates D₁
    exact W.controls hσ n
  obtain ⟨c,hc,M,hM⟩ := Series.independent_generators F hs (fun x : I ↦ ht x.property)
    (pow_ne_zero 4 ha) lift
  obtain ⟨b,hb⟩ := exists_full I
  have h₁ : I ≤ RingHom.ker ((algebraMap D F).comp z) := by
    intro x hx
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp (ht hx),map_zero]
  have h₂ : Conormal.Generates ((algebraMap D F).comp z) b := by
    refine ⟨1,by simp,fun i ↦ ?_⟩
    rw [one_smul]
    exact hb i
  have h := nullity_after_change D₁ H F hσ ht ha hb
  unfold nullity at h
  rw [Series.same_kernel h₁ h₂ hc] at h
  refine ⟨c,hc,?_,M,hM⟩
  rw [h,← add_assoc]
  exact congrArg (· + loss) (Series.independent_count hM)

end Presentation
end BUFM.Polar
end

#print axioms BUFM.Polar.Presentation.local_equations_after_change


end


-- LocalScopeOpen
section


/-! # Jacobian minors on the spanning open in an arbitrary presentation

At a chosen prime in the second presentation, the lifted spanning
determinant is the one obtained by substitution from the marked model.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    {τ : Type u} [Fintype τ] {I P₁ : Ideal (MvPowerSeries τ Λ)}
    [IsNoetherianRing (MvPowerSeries τ Λ)]
    [IsAdicComplete (maximalIdeal (MvPowerSeries τ Λ)) (MvPowerSeries τ Λ)]

theorem OnPoints.independent_after_change
    (H : A.OnPoints σ p x loss true) (hσ : Diagonal K σ)
    (pit : PIT (MvPowerSeries τ Λ)) (norm : Normalize.{u} p)
    (D₁ : RePresent baseMap A.ideal (MvPowerSeries.C τ Λ) I)
    (hp : P₁.IsPrime) (hP : I ≤ P₁) (hx : D₁.up x ∉ P₁) :
    ∃ n, IndependentAt I P₁ n true ∧
      n + Fintype.card ι * Fintype.card J = Fintype.card τ + loss := by
  classical
  haveI : Finite (ResidueField (MvPowerSeries τ Λ)) := residue_series
  haveI : IsLocalHom (MvPowerSeries.constantCoeff τ Λ) :=
    ⟨fun _ h ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  let f := ResidueField.map (MvPowerSeries.constantCoeff τ Λ)
  haveI : CharP (ResidueField (MvPowerSeries τ Λ)) p := f.charP f.injective p
  obtain ⟨V,z,hz,hx',hl⟩ := through_prime pit norm hp hx
  let t := (algebraMap V.D (FractionRing V.D)).comp z
  have ht : P₁ ≤ RingHom.ker t := by
    intro y hy
    rw [RingHom.mem_ker,show t y = _ from RingHom.comp_apply _ _ y,
      show z y = 0 from hz hy,map_zero]
  have hi := hP.trans hz
  haveI := toward_finite D₁.up
  have hs : Ideal.map (z.comp D₁.up) (maximalIdeal _) ≤ maximalIdeal V.D := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono (map_local D₁.up)).trans hl
  obtain ⟨α,ha,H',W⟩ := H V (z.comp D₁.up) hs (D₁.up_ker hi) hx'
  obtain ⟨b,hb,he,M,hM⟩ := local_equations_after_change D₁ H' (W rfl) (FractionRing V.D)
    hσ hl hi ha
  exact ⟨b.card,at_full ht hb hM,he⟩

variable [IsAdicComplete (maximalIdeal (MvPowerSeries (Position ξ ι T J) Λ))
    (MvPowerSeries (Position ξ ι T J) Λ)]

theorem OnPoints.any_presentation (H : A.OnPoints σ p x loss true) (hσ : Diagonal K σ)
    (pit : PIT (MvPowerSeries τ Λ)) (norm : Normalize.{u} p)
    (g : MvPowerSeries τ Λ →+* SeriesRing ⧸ A.ideal)
    (hg : Function.Surjective g) (hb : g.comp (MvPowerSeries.C τ Λ) =
      (Ideal.Quotient.mk A.ideal).comp baseMap)
    (hp : P₁.IsPrime) (hP : RingHom.ker g ≤ P₁)
    (hx : ∃ y, g y = Ideal.Quotient.mk A.ideal x ∧ y ∉ P₁) :
    ∃ n, IndependentAt (RingHom.ker g) P₁ n true ∧
      n + Fintype.card ι * Fintype.card J = Fintype.card τ + loss := by
  haveI : Finite (ResidueField SeriesRing) := residue_series
  haveI := Ideal.Quotient.nontrivial A.proper_ideal
  let f := Ideal.Quotient.mk A.ideal
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' f hf
  haveI := quot_complete f hf
  obtain ⟨h,he⟩ := RePresent.common_quotient hf hg hb.symm Ideal.mk_ker rfl
  apply H.independent_after_change hσ pit norm h hp hP
  obtain ⟨y,hy,hny⟩ := hx
  have hd : y - h.up x ∈ RingHom.ker g := by
    rw [RingHom.mem_ker,map_sub,he,hy]
    exact sub_self _
  intro hpx
  exact hny (by simpa only [sub_add_cancel] using P₁.add_mem (hP hd) hpx)

end Presentation
end BUFM.Polar
end

#print axioms BUFM.Polar.Presentation.OnPoints.independent_after_change

#print axioms BUFM.Polar.Presentation.OnPoints.any_presentation


end


-- LocalScopeRegular
section



/-! # Regularity in the coordinates of the smaller presentation

The algebra map and surjectivity here are precisely the data of the
presentation theorem. A prime is tested on any preimage of the original
spanning minor. The equation count uses the new number of variables.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open Characters CompactSupport
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {k : ℕ}
    {F : FixedBase d p} {H₀ : Subgroup F.Γ} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {e : U} {root : ∀ i, ℕ → L i}
    (D₀ : Tower F K m A.old e H₀ v u root C loss) (Y : Origin A.raw F v H₀)
    (hd : Diagonal K σ)
    (hs : sharp = true → Nonempty (Configuration F A.raw A.old root e))
    {E : Type u} [Field E]
    [Finite (ResidueField Λ)]
open Geometry
variable {r b : ℕ} [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [CharP (ResidueField Λ) p]


set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
variable {τ : Type u} [Fintype τ] {Q₁ : Ideal (MvPowerSeries τ Λ)}

include D₀ Y hd in
theorem regular_in_any_presentation [Q₁.IsPrime]
    (H : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (hr : ringKrullDim Λ = r) (cfg : Configuration F A.raw A.old root e)
    (g : MvPowerSeries τ Λ →+* SeriesRing ⧸ A.ideal)
    (hg : Function.Surjective g)
    (hb : g.comp (MvPowerSeries.C τ Λ) = (Ideal.Quotient.mk A.ideal).comp baseMap)
    (hQ : RingHom.ker g ≤ Q₁)
    (hU : ∃ ys : Cells P → U, (∀ z, F.q (v (ys z)) = 1) ∧
      ∃ y, g y = Ideal.Quotient.mk A.ideal (A.raw.basisElement ys) ∧ y ∉ Q₁) :
    ∃ n b : ℕ,
      IndependentAt (RingHom.ker g) Q₁ n true ∧
      n + Fintype.card ι * Fintype.card J = Fintype.card τ + loss ∧
      RegularAt (MvPowerSeries.C τ Λ) (RingHom.ker g) Q₁ ∧
      (NormalLocal Λ → NormalLocal (layer (RingHom.ker g) Q₁)) ∧
      ringKrullDim (MvPowerSeries τ Λ ⧸ Q₁) = b ∧
      b + loss ≤ r + Fintype.card ι * Fintype.card J ∧
      (IsDomain Λ → Q₁ ∈ (RingHom.ker g).minimalPrimes →
        Ideal.comap (MvPowerSeries.C τ Λ) Q₁ = ⊥ ∧ b + loss = r + Fintype.card ι * Fintype.card J) := by
  haveI := (H.complete Λ Vars).2
  haveI := residue_series (τ := Vars) (Λ := Λ)
  haveI := (H.complete Λ τ).1
  haveI := (H.complete Λ τ).2
  obtain ⟨ys,hy,hx⟩ := hU
  have co := D₀.cofinal Y A.dense hd (ys := ys) (sharp := true) hy (fun _ ↦ ⟨cfg⟩)
  obtain ⟨n,h,hn⟩ := (on_points co hd).any_presentation hd (H.pit _) norm g hg hb
    ‹Q₁.IsPrime› hQ hx
  obtain ⟨b,hdim,hle,hg'⟩ := h.geometry H hQ hr
  obtain ⟨hreg,hnorm,hmin⟩ := hg' rfl
  refine ⟨n,b,h,hn,hreg,hnorm,hdim,by omega,fun hd₁ hm ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := hmin hd₁ hm
  exact ⟨h₁,by omega⟩

end Presentation
end BUFM.Polar
end

#print axioms BUFM.Polar.Presentation.regular_in_any_presentation


end


-- LocalScopeAction
section



/-! Descent of invariant coefficient subgroups with the quotient topology. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.CompactSupport.CentralInflation
open Topology
universe u
variable {G Δ X Y : Type u} [Group G] [Group Δ]
    [TopologicalSpace G] [TopologicalSpace Δ]
    [AddCommGroup X] [AddCommGroup Y]
    {A : Action G X} {B : Action Δ Y}
    {q : G →* Δ} {C : AddSubgroup X}

theorem constant_below (hq : IsQuotientMap q) {T : Type u} {b : Δ → T}
    (hc : IsLocallyConstant (b ∘ q)) : IsLocallyConstant b := by
  rw [IsLocallyConstant.iff_isOpen_fiber] at *
  exact fun t ↦ hq.isOpen_preimage.mp (hc t)

theorem descent (hq : IsQuotientMap q) (hA : IsLocallyConstant A)
    (stable : ∀ g (x : C), A g x.val ∈ C)
    (fixed : ∀ g : q.ker, ∀ x : C, A g.val x.val = x.val) :
    ∃ B : Action Δ C, IsLocallyConstant B ∧ Equivariant (B.comp q) A C.subtype := by
  choose u hu using hq.surjective
  let b (d : Δ) := ((A (u d)).restrict C).codRestrict C (stable (u d))
  have hb (g : G) (x : C) : (b (q g) x).val = A g x.val := by
    let k : q.ker := ⟨g⁻¹ * u (q g),MonoidHom.mem_ker.mpr (by
      rw [map_mul,map_inv,hu,inv_mul_cancel])⟩
    have he : u (q g) = g * k.val := (mul_inv_cancel_left _ _).symm
    change A (u (q g)) x.val = _
    rw [he,act_mul,fixed]
  let B : Action Δ C := {
    toFun := b
    map_one' := by
      apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      rw [← map_one q,hb,map_one]
      rfl
    map_mul' := by
      intro i j
      obtain ⟨g,rfl⟩ := hq.surjective i
      obtain ⟨k,rfl⟩ := hq.surjective j
      apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      change (b (q g * q k) x).val = (b (q g) (b (q k) x)).val
      rw [← map_mul,hb,hb,hb,act_mul] }
  refine ⟨B,constant_below hq ?_,hb⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [hA.eventually_eq g] with k hk
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (b (q k) x).val = (b (q g) x).val
  rw [hb,hb,hk]

end BUFM.CompactSupport.CentralInflation
#print axioms BUFM.CompactSupport.CentralInflation.descent


end
end


-- LocalScopeCentral
section



/-! Central matrix functionals as a subgroup of the actual Tate dual. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.Characters
open CompactSupport Matrix Pattern Dual
universe u
variable {ι G Δ R M W : Type u} [Fintype ι] [DecidableEq ι] [Group G] [Group Δ]
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup W]
    {P : ι → ι → Prop} {χ : R →+ W} {n : ℕ} [NeZero n] [Module (ZMod n) W]
    {A : Action G M} {D : G →* Module.End R (Mat ι R)} {ε : G →* ZMod n}
    {q : G →* Δ} {r : q.ker →* Mat ι R}
    (t : Coordinates P A D ε)

def centralValues (χ : R →+ W) : AddSubgroup (M →+ W) where
  carrier := {m | ∃ v : Form ι R, Central P v ∧ m = asChar t χ v}
  zero_mem' := by
    refine ⟨0,fun _ _ _ _ ↦ rfl, AddMonoidHom.ext fun x ↦ ?_⟩
    rw [asChar_eval,LinearMap.zero_apply,map_zero]
    rfl
  add_mem' := by
    rintro x y ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨v+w,?_,AddMonoidHom.ext fun x ↦ ?_⟩
    · intro X Y hX hY
      rw [LinearMap.add_apply,LinearMap.add_apply,hv _ _ hX hY,hw _ _ hX hY]
    · rw [AddMonoidHom.add_apply,asChar_eval,asChar_eval,asChar_eval,LinearMap.add_apply,map_add]
  neg_mem' := by
    rintro x ⟨v,hv,rfl⟩
    refine ⟨-v,?_,AddMonoidHom.ext fun x ↦ ?_⟩
    · intro X Y hX hY
      rw [LinearMap.neg_apply,LinearMap.neg_apply,hv _ _ hX hY]
    · rw [AddMonoidHom.neg_apply,asChar_eval,asChar_eval,LinearMap.neg_apply,map_neg]

omit [DecidableEq ι] [NeZero n] [Module (ZMod n) W] in
theorem central_scale (a : R) (m : centralValues t χ) :
    onCoeff W (times M a) m.val ∈ centralValues t χ := by
  obtain ⟨m,v,hv,rfl⟩ := m
  refine ⟨a • v,?_,AddMonoidHom.ext fun x ↦ ?_⟩
  · intro X Y hX hY
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hv _ _ hX hY]
  · change χ (v (t.read (a • x))) = χ ((a • v) (t.read x))
    rw [map_smul,map_smul,LinearMap.smul_apply]

theorem central_fixed_at (k : KernelAction P q r D) (g : q.ker) (m : centralValues t χ) :
    dual A (scale W ε) g.val m.val = m.val := by
  obtain ⟨m,v,hv,rfl⟩ := m
  exact sub_eq_zero.mp (central_fixed t k hv g)

theorem scale_into_center (h : PerfectCharacter χ) (k : KernelAction P q r D)
    {a : R} (hd : Denominator P r a) (m : M →+ W)
    (hm : ∀ g : q.ker, dual A (scale W ε) g.val m = m) :
    onCoeff W (times M a) m ∈ centralValues t χ := by
  have hn (g : q.ker) (X) (hx : On P X) : form t h m (D g.val⁻¹ X) = form t h m X := by
    apply linear_ext h.generate
    intro c
    have hc : On P (c • X) := fun i j hij ↦ by simp [hx i j hij]
    have he := dual_eval t h m hc g.val
    rw [hm,← form_eval t h m] at he
    simpa only [map_smul,smul_eq_mul] using he.symm
  refine ⟨a • form t h m,invariant_annihilator k hd hn,AddMonoidHom.ext fun x ↦ ?_⟩
  change m (a • x) = χ ((a • form t h m) (t.read x))
  rw [← read_eval t h m,map_smul,map_smul,LinearMap.smul_apply]

end BUFM.Characters
#print axioms BUFM.Characters.scale_into_center


end
end
