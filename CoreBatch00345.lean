import CoreBatch00341
import BUFM.JordanChange
import Mathlib.LinearAlgebra.Basis.VectorSpace
import BUFM.BoundedQuotients
import CoreBatch00295
import CoreBatch00339
import CoreBatch00335
import CoreBatch00282
import CoreBatch00288
import CoreBatch00258
import CoreBatch00301


-- Positive.QuasiFiniteResidues
section


/-! # The residue field criterion at a finite geometric fibre -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FiniteFibre
open Geometry
open scoped nonZeroDivisors
variable {L : Type u} [Field L] [Algebra L E] {e : R →+* E}
    {j : R →+* A} {f : A →+* E}

theorem on_field (h : Ratios f) (hj : j.FiniteType)
    (hh : ∀ {D : Type u} [Field D] [IsAlgClosed D] (g : R →+* D),
      RingHom.ker g = RingHom.ker (f.comp j) → Finite (Extends j g)) :
    FiniteResidue (f.comp j) := by
  let e := f.comp j
  let T := e.range
  let L := FractionRing T
  let d : L →+* E := IsFractionRing.lift (g := T.subtype) Subtype.val_injective
  letI := d.toAlgebra
  let k := (algebraMap T L).comp e.rangeRestrict
  have hk : (algebraMap L E).comp k = f.comp j := by
    exact RingHom.ext fun x ↦ IsFractionRing.lift_algebraMap (g := T.subtype)
      Subtype.val_injective (e.rangeRestrict x)
  have he : (algebraMap L (AlgebraicClosure E)).comp k =
      (algebraMap E (AlgebraicClosure E)).comp (f.comp j) := by
    rw [IsScalarTower.algebraMap_eq L E (AlgebraicClosure E),RingHom.comp_assoc,hk]
  haveI := finite_dimensional L h k hk hj
    (hh _ (by rw [he];exact RingHom.ker_comp_of_injective _ (algebraMap E (AlgebraicClosure E)).injective))
  refine denominators T L ?_
  rintro ⟨x,y,hxy⟩
  exact ⟨y,hxy.trans (IsFractionRing.lift_algebraMap (K := L) (g := T.subtype)
    Subtype.val_injective ⟨x,y,hxy⟩).symm⟩

theorem quasi : QuasiFinite.{u} := by
  intro R A _ _ j hj x ht
  let B := A ⧸ x.asIdeal
  let q := Ideal.Quotient.mk x.asIdeal
  let d := algebraMap B (FractionRing B)
  have hf : Ratios (d.comp q) := by
    intro y
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := B) y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a,b,rfl⟩
  apply on_field hf hj
  intro D _ _ g hg
  apply ht
  rw [hg,← RingHom.comap_ker,RingHom.ker_comp_of_injective q (IsFractionRing.injective _ _)]
  exact congrArg (Ideal.comap j) Ideal.mk_ker

end FiniteFibre

end BUFM.Incidence

end
end


-- Positive.AdaptedLinearSets
section



/-! # Extending a basis of the image by preimages and kernel vectors -/
noncomputable section
namespace BUFM.TameGeometry.Arc
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nilpotent
open Submodule
variable {k V ι : Type u} [Field k] [AddCommGroup V] [Module k V] {f : Module.End k V}
    {s t : Set V} {U : Submodule k V}

def Adapted (f : Module.End k V) (U : Submodule k V) (s : Set V) : Prop :=
  LinearIndepOn k id s ∧ span k s = U ∧ ∀ x ∈ s, f x = 0 ∨ f x ∈ s

def lifts (f : Module.End k V) (U : Submodule k V) (s : Set V) : Set V :=
  {x | x ∈ U ∧ (f x = 0 ∨ f x ∈ s)}

theorem span_lifts (h : span k s = U.map f) : span k (lifts f U s) = U := by
  have hs : s ⊆ f '' (lifts f U s) := by
    intro x hx
    have he : x ∈ U.map f := h ▸ (subset_span hx : x ∈ span k s)
    obtain ⟨y,hy,rfl⟩ := he
    exact ⟨y,⟨hy,Or.inr hx⟩,rfl⟩
  have hle : span k (lifts f U s) ≤ U := span_le.mpr fun _ hx ↦ hx.1
  apply le_antisymm hle
  have hr : U.map f ≤ (span k (lifts f U s)).map f := by
    rw [← h,Submodule.map_span]
    exact span_mono hs
  intro x hx
  obtain ⟨y,hy,he⟩ := hr (mem_map_of_mem hx)
  have hd : x-y ∈ lifts f U s := ⟨U.sub_mem hx (hle hy),Or.inl (by rw [map_sub,he,sub_self])⟩
  exact (sub_add_cancel x y) ▸ (span k (lifts f U s)).add_mem (subset_span hd) hy

theorem Adapted.extend (hs : Adapted f (U.map f) s) (hu : U.map f ≤ U) :
    ∃ t, Adapted f U t := by
  have hs' : s ⊆ lifts f U s := by
    intro x hx
    exact ⟨hu (hs.2.1 ▸ (subset_span hx : x ∈ span k s)),hs.2.2 x hx⟩
  obtain ⟨t,ht,hst,hts,hi⟩ := exists_linearIndepOn_id_extension hs.1 hs'
  refine ⟨t,hi,?_,fun x hx ↦ (ht hx).2.imp_right (@hst _)⟩
  exact (le_antisymm (span_mono ht) (span_le.mpr hts)).trans (span_lifts hs.2.1)

end Nilpotent
end BUFM.TameGeometry.Arc

end
end


-- Positive.NilpotentAdaptedBasis
section


/-! # A basis carried to basis elements or zero by a nilpotent endomorphism -/
noncomputable section
namespace BUFM.TameGeometry.Arc
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nilpotent
open Submodule
variable {k V ι : Type u} [Field k] [AddCommGroup V] [Module k V] {f : Module.End k V}
    {s t : Set V} {U : Submodule k V}

theorem exists_adapted (n : ℕ) (h : U.map f ≤ U)
    (hn : ∀ x ∈ U, (f ^ n) x = 0) : ∃ s, Adapted f U s := by
  induction n generalizing U with
  | zero =>
    refine ⟨∅,linearIndepOn_empty _ _,?_,by simp⟩
    rw [span_empty]
    exact le_antisymm bot_le fun x hx ↦ by simpa using hn x hx
  | succ n ih =>
    have hu : ∀ y ∈ U.map f, (f ^ n) y = 0 := by
      rintro y ⟨x,hx,rfl⟩
      simpa only [pow_succ,Module.End.mul_apply] using hn x hx
    obtain ⟨s,hs⟩ := ih (Submodule.map_mono h) hu
    exact hs.extend h

theorem exists_basis (e : Basis ι k V) (hf : IsNilpotent f) :
    ∃ b : Basis ι k V, ∀ j, f (b j) = 0 ∨ ∃ i, f (b j) = b i := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨s,hs,he,ht⟩ := exists_adapted (f := f) (U := ⊤) n le_top (by simp [hn])
  have hi : LinearIndependent k ((↑) : s → V) := hs
  have hsp : ⊤ ≤ span k (Set.range ((↑) : s → V)) := by rw [Subtype.range_coe,he]
  let b := Basis.mk hi hsp
  let j := b.indexEquiv e
  have hb (i : ι) : b.reindex j i = (j.symm i : V) := by simp [b]
  refine ⟨b.reindex j,fun i ↦ ?_⟩
  rw [hb]
  refine (ht _ (j.symm i).property).imp_right fun hx ↦ ?_
  exact ⟨j ⟨_,hx⟩,by rw [hb,j.symm_apply_apply]⟩

end Nilpotent
end BUFM.TameGeometry.Arc

end
end


-- Positive.NilpotentZeroOne
section


/-! # A zero-one form for nilpotent matrices in all characteristics -/
noncomputable section
namespace BUFM.TameGeometry.Arc
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nilpotent
open Submodule
variable {k V ι : Type u} [Field k] [AddCommGroup V] [Module k V] {f : Module.End k V}
    {s t : Set V} {U : Submodule k V}

variable [Fintype ι] [DecidableEq ι]

open LinearMap in
theorem form : NilpotentForm.{u} := by
  intro k ι _ _ _ N hN
  let f : Module.End k (ι → k) := Matrix.toLin' N
  let e := Pi.basisFun k ι
  have hf : IsNilpotent f := hN.map Matrix.toLinAlgEquiv'
  obtain ⟨b,hb⟩ := exists_basis e hf
  let B := LinearMap.toMatrix b e LinearMap.id
  let C := LinearMap.toMatrix e b LinearMap.id
  have h₁ : B * C = 1 := by
    rw [show B * C = _ from (LinearMap.toMatrix_comp e b e LinearMap.id LinearMap.id).symm]
    exact LinearMap.toMatrix_id e
  have h₂ : C * B = 1 := by
    rw [show C * B = _ from (LinearMap.toMatrix_comp b e b LinearMap.id LinearMap.id).symm]
    exact LinearMap.toMatrix_id b
  refine ⟨⟨B,C,h₁,h₂⟩,LinearMap.toMatrix b b f,fun i j ↦ ?_,?_⟩
  · rw [LinearMap.toMatrix_apply]
    rcases hb j with he | ⟨l,he⟩
    · exact Or.inl (by simp [he])
    rw [he,Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  change N = B * LinearMap.toMatrix b b f * C
  dsimp only [B,C]
  rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  change N = LinearMap.toMatrix (Pi.basisFun k ι) (Pi.basisFun k ι) (Matrix.toLin' N)
  rw [LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin']

end Nilpotent
end BUFM.TameGeometry.Arc

end
end


-- Positive.PowerSubgroupTheorem
section


/-! # The profinite consequence of Nikolov and Segal, Corollary 2 -/
noncomputable section
namespace BUFM.Patch
universe u v w
set_option maxHeartbeats 1200000

open Marked

/-- Nikolov and Segal, Powers in finite groups, Groups Geom. Dyn. 5 (2011),
501–507, Corollary 2. This is algebraic subgroup generation. -/
def OpenPowers.{a} : Prop :=
  ∀ {H I : Type a} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [T2Space H]
    [Finite I] {s : I → H}, Generates s → ∀ q : ℕ, 0 < q →
      IsOpen (Subgroup.closure (Set.range fun x : H ↦ x^q) : Set H)

theorem OpenPowers.bounded (P : OpenPowers.{u}) : RestrictedBurnside.{u} := by
  intro H I _ _ _ _ _ _ _ s hs q hq h
  have he : Subgroup.closure (Set.range fun x : H ↦ x^q) = ⊥ := by
    apply eq_bot_iff.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact h x
  have ho := P hs q hq
  rw [he] at ho
  haveI : DiscreteTopology H := discreteTopology_iff_isOpen_singleton_one.mpr ho
  exact Set.finite_univ_iff.mp (isCompact_univ.finite_of_discrete)

end BUFM.Patch

end
end


-- Positive.RootOrientationValue
section


/-! # The chosen identification sends the source generator to the designated root -/
noncomputable section
namespace BUFM.Dwork.Fermat.Orientation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {F E : Type u} [Field F] [Field E] {m : ℕ} [NeZero m]
    {ζ : F} {ξ : E} (h : IsPrimitiveRoot ζ m) (g : IsPrimitiveRoot ξ m)

theorem on_generator : mapRoot h g h.toRootsOfUnity = ξ := by
  change ξ ^ index h h.toRootsOfUnity = ξ
  have he : ζ ^ index h h.toRootsOfUnity = ζ ^ 1 := by
    rw [eval,pow_one]
    rfl
  exact ((match_pow h g).mp he).trans (pow_one ξ)

theorem generator_inv : mapRoot h g.inv h.toRootsOfUnity = ξ⁻¹ :=
  on_generator h g.inv

end BUFM.Dwork.Fermat.Orientation

end
end


-- Positive.QuotientPrimeEquivalence
section



/-! # The local ring of a quotient as a quotient of the local ring -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

open IsLocalization
variable {Q U V : Ideal A}


open Fibres

theorem layer_equiv (I : Ideal A) (Q : Ideal (A ⧸ I)) [Q.IsPrime] :
    ∃ (P : Ideal A) (_ : P.IsPrime), I ≤ P ∧
      Nonempty (layer I P ≃+* Localization.AtPrime Q) := by
  let q := Ideal.Quotient.mk I
  let P := Q.comap q
  haveI : P.IsPrime := Ideal.comap_isPrime q _
  have hP : I ≤ P := by
    intro a ha
    rw [show P = Q.comap q from rfl,Ideal.mem_comap,show q a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _
  haveI := nonzero hP
  haveI : IsLocalRing (layer I P) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hu (y : P.primeCompl) : IsUnit (((localMap Q).comp q) y) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ Q (q y)).mpr y.property
  obtain ⟨f,hf⟩ := on_local_quotients ((localMap Q).comp q) (I:=I)
    (fun x hx ↦ by rw [RingHom.comp_apply,show q x=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]) hu
  let v := Ideal.Quotient.lift I (project I P)
    (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  have hq : (maximalIdeal _).comap v = Q := by
    apply Ideal.comap_injective_of_surjective q (show Function.Surjective q from Ideal.Quotient.mk_surjective)
    rw [Ideal.comap_comap,show v.comp q = project I P from RingHom.ext (fun _ ↦ rfl),project_comap]
  have hv (y : Q.primeCompl) : IsUnit (v y) := by
    by_contra hn
    apply y.property
    exact (show Ideal.comap v (maximalIdeal _) ≤ Q from hq.le) hn
  let g : Localization.AtPrime Q →+* layer I P := IsLocalization.lift hv
  have hg (x : A) : g (localMap Q (q x)) = project I P x := IsLocalization.lift_eq hv _
  refine ⟨P,inferInstance,hP,⟨RingEquiv.ofRingHom f g ?_ ?_⟩⟩
  · apply IsLocalization.ringHom_ext Q.primeCompl
    apply Ideal.Quotient.ringHom_ext
    ext x
    change f (g (localMap Q (q x))) = localMap Q (q x)
    rw [hg,hf]; rfl
  apply local_ext
  intro x
  change g (f (project I P x)) = project I P x
  rw [hf]
  exact hg x

end BUFM.Geometry.FlatCut

end
end


-- Positive.SerreCriterionProved
section


/-! # Serre's normality criterion in the local form needed by the incidence argument -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

open IsLocalization
variable {Q U V : Ideal A}


theorem deep_transfer (e : A ≃+* B) (h : Deep A n) : Deep B n := by
  have hk : RingHom.ker e.toRingHom ≤ ⊥ := by
    intro a ha
    exact Ideal.mem_bot.mpr (e.injective (by rw [map_zero];exact ha))
  have ht := (length_iff_depth.mpr h).map e.surjective hk
  rwa [Ideal.map_bot,length_iff_depth] at ht

theorem serre [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A)
    (hne : J ≠ ⊤) (h : ∀ Q : Ideal A, ∀ [Q.IsPrime], J ≤ Q →
      NormalLocal (layer J Q) ∨ Deep (layer J Q) 2) : NormalLocal (A ⧸ J) := by
  haveI := Ideal.Quotient.nontrivial hne
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  apply NormalOrTwo.normal
  intro P hp
  obtain ⟨Q,hq,hJ,⟨e⟩⟩ := layer_equiv J P
  haveI := hq
  exact (h Q hJ).imp (fun hl ↦ hl.transfer e) (deep_transfer e)

end BUFM.Geometry.FlatCut

end
end


-- Positive.TheLocalRingOfTheQuotientAtTheSpecifiedInverseImage
section


/-! # A localization of the quotient at the specified prime -/

noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

open IsLocalization
variable {Q U V : Ideal A}


open Fibres

/-- The prime in this identification is the inverse image of the
specified prime of the quotient. -/
theorem at_inverse_image (I : Ideal A) (Q : Ideal (A ⧸ I)) [Q.IsPrime] :
    Nonempty (layer I (Q.comap (Ideal.Quotient.mk I)) ≃+* Localization.AtPrime Q) := by
  let q := Ideal.Quotient.mk I
  let P := Q.comap q
  haveI : P.IsPrime := Ideal.comap_isPrime q _
  have hP : I ≤ P := by
    intro a ha
    rw [show P = Q.comap q from rfl,Ideal.mem_comap,show q a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _
  haveI := nonzero hP
  haveI : IsLocalRing (layer I P) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hu (y : P.primeCompl) : IsUnit (((localMap Q).comp q) y) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ Q (q y)).mpr y.property
  obtain ⟨f,hf⟩ := on_local_quotients ((localMap Q).comp q) (I:=I)
    (fun x hx ↦ by rw [RingHom.comp_apply,show q x=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]) hu
  let v := Ideal.Quotient.lift I (project I P)
    (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  have hq : (maximalIdeal _).comap v = Q := by
    apply Ideal.comap_injective_of_surjective q (show Function.Surjective q from Ideal.Quotient.mk_surjective)
    rw [Ideal.comap_comap,show v.comp q = project I P from RingHom.ext (fun _ ↦ rfl),project_comap]
  have hv (y : Q.primeCompl) : IsUnit (v y) := by
    by_contra hn
    apply y.property
    exact (show Ideal.comap v (maximalIdeal _) ≤ Q from hq.le) hn
  let g : Localization.AtPrime Q →+* layer I P := IsLocalization.lift hv
  have hg (x : A) : g (localMap Q (q x)) = project I P x := IsLocalization.lift_eq hv _
  refine ⟨RingEquiv.ofRingHom f g ?_ ?_⟩
  · apply IsLocalization.ringHom_ext Q.primeCompl
    apply Ideal.Quotient.ringHom_ext
    ext x
    change f (g (localMap Q (q x))) = localMap Q (q x)
    rw [hg,hf]; rfl
  apply local_ext
  intro x
  change g (f (project I P x)) = project I P x
  rw [hf]
  exact hg x


end BUFM.Geometry.FlatCut

end
end


-- Positive.CompareProjectorFrames
section


/-! # Change of basis on the image of the same idempotent -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Frame
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {W ι Δ O E : Type u} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    [Group Δ] [CommRing O] [CommRing E]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 260000

variable {P Q : Matrix W W E} (F : Frame P ι) (H : Frame Q ι) (e : P = Q)

def changeOfBasis (e : P = Q) : GL ι E where
  val := H.L * F.U
  inv := F.L * H.U
  val_inv := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc H.L,F.ul.trans (e.trans H.ul.symm),
      ← Matrix.mul_assoc,H.lu,Matrix.one_mul,H.lu]
  inv_val := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc F.L,H.ul.trans (e.symm.trans F.ul.symm),
      ← Matrix.mul_assoc,F.lu,Matrix.one_mul,F.lu]

omit [DecidableEq W] in
include e in
theorem change_action (a : Matrix W W E) :
    H.L * a * H.U =
      (F.changeOfBasis H e).val * (F.L * a * F.U) * ((F.changeOfBasis H e)⁻¹).val := by
  change _ = H.L * F.U * (F.L * a * F.U) * (F.L * H.U)
  have hl : H.L * F.U * F.L = H.L := by
    rw [Matrix.mul_assoc,F.ul.trans (e.trans H.ul.symm),← Matrix.mul_assoc,H.lu,Matrix.one_mul]
  have hr : F.U * (F.L * H.U) = H.U := by
    rw [← Matrix.mul_assoc,F.ul.trans (e.trans H.ul.symm),Matrix.mul_assoc,H.lu,Matrix.mul_one]
  rw [← Matrix.mul_assoc _ (F.L * a),← Matrix.mul_assoc _ F.L a,hl,Matrix.mul_assoc _ F.U,hr]

end BUFM.Dwork.DualPair.Integral.Frame

end
end


-- Positive.CompareRestrictedActions
section


/-! # Scalar extension and conjugacy on a common direct summand -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Frame
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {W ι Δ O E : Type u} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    [Group Δ] [CommRing O] [CommRing E]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 260000

variable {P : Matrix W W O} (F : Frame P ι)

def scalar (f : O →+* E) : Frame (f.mapMatrix P) ι where
  U := F.U.map f
  L := F.L.map f
  ul := by rw [← Matrix.map_mul,F.ul,RingHom.mapMatrix_apply]
  lu := by rw [← Matrix.map_mul,F.lu,Matrix.map_one _ (map_zero f) (map_one f)]

variable {R : Type u} [CommRing R] {Q : Matrix W W R} (H : Frame Q ι)

theorem conjugacy (j : O →+* E) (f : R →+* E) (hp : j.mapMatrix P = f.mapMatrix Q)
    (r : Δ →* Matrix W W O) (s : Δ →* Matrix W W R)
    (hr : ∀ g, r g * P = P * r g) (hs : ∀ g, s g * Q = Q * s g)
    (h : ∀ g, f.mapMatrix (s g) = j.mapMatrix (r g)) :
    ∃ C : GL ι E, ∀ g,
      GeneralLinearGroup.map f (H.cut s hs g) =
        C * GeneralLinearGroup.map j (F.cut r hr g) * C⁻¹ := by
  let C := (F.scalar j).changeOfBasis (H.scalar f) hp
  refine ⟨C,fun g => Units.ext ?_⟩
  change (H.L * s g * H.U).map f = C.val * (F.L * r g * F.U).map j * (C⁻¹).val
  have he : (s g).map f = (r g).map j := h g
  simp only [Matrix.map_mul,he]
  exact (F.scalar j).change_action (H.scalar f) hp ((r g).map j)


end BUFM.Dwork.DualPair.Integral.Frame

end
end


-- Positive.SplitFilteredPart
section


/-! # Intersecting a diagonal summand with the filtration in split coordinates -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Graded
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {E I J : Type u} [Field E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {p : I → Prop} [DecidablePred p] (w : I → ℤ)
set_option maxHeartbeats 2500000

def mask (E : Type u) [Field E] (p : I → Prop) [DecidablePred p] : Matrix I I E :=
  diagonal fun i ↦ if p i then 1 else 0

variable (F : Frame (mask E p) J) (k : ℤ)

theorem mask_apply (x : I → E) (i : I) :
    (mask E p *ᵥ x) i = if p i then x i else 0 := by
  change ∑ j, (mask E p) i j * x j = _
  rw [Finset.sum_eq_single i]
  · simp only [mask,diagonal_apply_eq]
    split <;> simp
  · intro j _ h
    rw [mask,diagonal_apply_ne _ h.symm,zero_mul]
  · exact fun h ↦ (h (mem_univ i)).elim

def slice (U : Matrix I J E) (w : I → ℤ) (k : ℤ) : Submodule E (J → E) where
  carrier := {v | ∀ i, w i < k → (U *ᵥ v) i = 0}
  zero_mem' _ _ := by rw [mulVec_zero];rfl
  add_mem' {v x} h g i hi := by rw [mulVec_add,Pi.add_apply,h i hi,g i hi,zero_add]
  smul_mem' c v h i hi := by rw [mulVec_smul,Pi.smul_apply,h i hi,smul_zero]

def rows (p : I → Prop) [DecidablePred p] (w : I → ℤ) (k : ℤ) :=
  univ.filter fun i ↦ p i ∧ k ≤ w i

def read : slice F.U w k →ₗ[E] (↥(rows p w k) → E) where
  toFun v i := (F.U *ᵥ v.val) i.val
  map_add' v x := by ext i; simp only [Submodule.coe_add,mulVec_add,Pi.add_apply]
  map_smul' c v := by ext i; simp only [Submodule.coe_smul,mulVec_smul,Pi.smul_apply,RingHom.id_apply]

end BUFM.Dwork.DualPair.Integral.Graded

end
end


-- Positive.FilteredPartDimension
section


/-! # Dimension of the filtered summand in arbitrary coordinates -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Graded
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {E I J : Type u} [Field E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {p : I → Prop} [DecidablePred p] (w : I → ℤ)
set_option maxHeartbeats 2500000
variable (F : Frame (mask E p) J) (k : ℤ)

theorem vanishes (v : slice F.U w k) (i : I) (hi : i ∉ rows p w k) :
    (F.U *ᵥ v.val) i = 0 := by
  by_cases h : p i
  · exact v.property i (lt_of_not_ge (fun he ↦ hi (mem_filter.mpr ⟨mem_univ _,h,he⟩)))
  have he : mask E p *ᵥ (F.U *ᵥ v.val) = F.U *ᵥ v.val := by
    rw [mulVec_mulVec,Parts.fix_left]
  exact (congrFun he i).symm.trans ((mask_apply _ _).trans (if_neg h))

theorem injective : Function.Injective (read w F k) := by
  intro x y h
  have he : F.U *ᵥ x.val = F.U *ᵥ y.val := by
    ext i
    by_cases hi : i ∈ rows p w k
    · exact congrFun h ⟨i,hi⟩
    rw [vanishes w F k x i hi,vanishes w F k y i hi]
  apply Subtype.ext
  have he' := congrArg (fun z ↦ F.L *ᵥ z) he
  simpa only [mulVec_mulVec,F.lu,one_mulVec] using he'

theorem surjective : Function.Surjective (read w F k) := by
  intro y
  let x : I → E := fun i ↦ if h : i ∈ rows p w k then y ⟨i,h⟩ else 0
  have he : F.U *ᵥ (F.L *ᵥ x) = x := by
    rw [mulVec_mulVec,F.ul]
    ext i
    rw [mask_apply]
    split
    · rfl
    next h =>
      have hn : i ∉ rows p w k := fun hi ↦ h (mem_filter.mp hi).2.1
      simp only [x,dif_neg hn]
  have hv : F.L *ᵥ x ∈ slice F.U w k := by
    intro i hi
    rw [he]
    exact dif_neg (show i ∉ rows p w k from fun u ↦ not_le_of_gt hi (mem_filter.mp u).2.2)
  refine ⟨⟨_,hv⟩,?_⟩
  ext i
  change (F.U *ᵥ (F.L *ᵥ x)) i.val = _
  rw [he]
  exact dif_pos i.property

theorem dimension : finrank E (slice F.U w k) = (rows p w k).card := by
  let u := LinearEquiv.ofBijective (read w F k) ⟨injective w F k,surjective w F k⟩
  rw [u.finrank_eq,finrank_pi,Fintype.card_coe]

end BUFM.Dwork.DualPair.Integral.Graded

end
end


-- Positive.CoordinateSubmodulesBeforeCoefficientExtension
section



/-! # Coordinate submodules over a coefficient algebra before scalar extension -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {K R V F I : Type u} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V] [CommRing R] [Algebra K R]
    {n q k : ℕ} {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F}
    {t : V →ₗ[K] V} {Y : Splits ν I t Φ k}
namespace RationalFrame
variable (b : V ≃ₗ[K] Fin n → R)

def part (A : Finset (Fin n)) : Submodule K V where
  carrier := {v | ∀ j ∉ A, b v j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j hj
    rw [map_add,Pi.add_apply,hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro c x hx j hj
    rw [map_smul,Pi.smul_apply,hx j hj,smul_zero]

theorem complementary (A : Finset (Fin n)) : part b A ⊔ part b Aᶜ = ⊤ := by
  apply top_unique
  intro z _
  let u : Fin n → R := fun j ↦ if j ∈ A then b z j else 0
  let x := b.symm u
  have hx : b x = u := b.apply_symm_apply _
  refine Submodule.mem_sup.mpr ⟨x,?_,z-x,?_,add_sub_cancel _ _⟩
  · intro j hj
    rw [hx,show u j = 0 from if_neg hj]
  intro j hj
  rw [map_sub,Pi.sub_apply,hx,show u j = b z j from if_pos (by simpa using hj),sub_self]

end RationalFrame
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DescentOfCoordinateSubmodules
section


/-! # Descent of all coordinate parts from the rational basis -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {K R V F I : Type u} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V] [CommRing R] [Algebra K R]
    {n q k : ℕ} {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F}
    {t : V →ₗ[K] V} {Y : Splits ν I t Φ k}
namespace RationalFrame
variable (b : V ≃ₗ[K] Fin n → R)

variable (h : ∀ x i j, b x j = 0 → Y.c (1 ⊗ₜ[K] x) i j = 0)
include h

theorem supported (A : Finset (Fin n)) :
    ((part b A).baseChange F).map Y.c.toLinearMap ≤ transported Y.τ (fun _ ↦ coordinate F A) := by
  rw [Submodule.map_le_iff_le_comap,Submodule.baseChange,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  exact (Spectral.transported_support _ _ _).mpr fun i j hj ↦ h x i j (hx j hj)

theorem corresponds (A : Finset (Fin n)) :
    Y.corresponds (part b A) (coordinate F A) := by
  refine le_antisymm (supported b h A) ?_
  have ht : ((part b A).baseChange F).map Y.c.toLinearMap ⊔
      ((part b Aᶜ).baseChange F).map Y.c.toLinearMap = ⊤ := by
    rw [← Submodule.map_sup,← scalar_join,complementary,Submodule.baseChange_top,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr Y.c.surjective
  intro z hz
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp (ht.ge (Submodule.mem_top (x := z)))
  have hz' := (Spectral.transported_support _ _ _).mp hz
  have hx' := (Spectral.transported_support _ _ _).mp (supported b h A hx)
  have hy' := (Spectral.transported_support _ _ _).mp (supported b h Aᶜ hy)
  have hy0 : y = 0 := by
    ext i j
    by_cases hj : j ∈ A
    · exact hy' i j (by simp [hj])
    specialize hz' i j hj
    rw [← hxy,Pi.add_apply,Pi.add_apply,hx' i j hj,zero_add] at hz'
    exact hz'
  rw [hy0,add_zero] at hxy
  rwa [← hxy]

end RationalFrame
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.FermatBasisFromLefschetz
section


/-! # Projection of the full Lefschetz comparison in the Fermat basis -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

variable [DecidableEq ι] {a : (Slots s → rootsOfUnity m O) →* Matrix V V O}
   {c : O} 
   (F : Frame (part (a.comp (symmetry s O).subtype) (select s O) c) ι)


variable {B : Type u} [Field B] {ζ : B} (hz : IsPrimitiveRoot ζ m)
    (hx : IsPrimitiveRoot ξ m) {Ω : Type u} [Field Ω] (j : E →+* Ω)
    (hf : Function.Injective f)

/-- The Lefschetz trace formula on the complete middle cohomology. -/
def fixed_point (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (j : E →+* Ω) (f : O →+* E)
    (a : (Slots s → rootsOfUnity m O) →* Matrix V V O)
    (Φ : Matrix V V O) (q : ℕ) : Prop :=
  ∀ z : Slots s → rootsOfUnity m B, (Nat.card (FixedLine q z) : Ω) =
    ∑ i ∈ Finset.range (m-1), (q:Ω)^i -
      (diagonalAt hz hx j f a z * (j.comp f).mapMatrix Φ).trace

def basis (C : Decomposition s (j.comp f) a) (Φ : Matrix V V O)
    (T : Matrix ι ι O) (he : Φ * F.U = F.U * T)
    (hc : ∀ z, a z * Φ = Φ * a z)
    {q : ℕ} (h : fixed_point hz hx j f a Φ q) :
    FermatBasis s q (scalar hz hx j hf) ((j.comp f).mapMatrix T) where
  V := V
  Φ := (j.comp f).mapMatrix Φ
  σ := diagonalAt hz hx j f a
  A := C.U
  B := C.L
  left := C.lu
  right := C.ul
  eigenspaces := lifted_eigen hz hx j hf C
  commutes z := by rw [diagonalAt,← map_mul,hc, map_mul]
  inclusion := F.U.map (j.comp f)
  faithful := faithful F (j.comp f)
  equivariant := by
    change Φ.map (j.comp f) * F.U.map (j.comp f) = F.U.map (j.comp f) * T.map (j.comp f)
    rw [← Matrix.map_mul,he,Matrix.map_mul]
  summand := lifted_summand F hz hx j hf
  lefschetz := h

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end
