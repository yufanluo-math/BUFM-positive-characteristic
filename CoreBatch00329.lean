import CoreBatch00316
import BUFM.DepthCriteria
import BUFM.FlagFamily
import BUFM.RationalFlag
import BUFM.CompareOldFields
import BUFM.SchemePoints


-- Positive.CompletedCellAtPoint
section


/-! # The completed incidence ring is a coefficient ring at every closed point -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

theorem Covered.covers (h : X.Covered) (x : X.locus F) :
    ∃ H : Trivialization X, ∃ z, H.includeClosed F z = x := by
  obtain ⟨H,q,hq⟩ := h x.val
  refine ⟨H,?_⟩
  change x ∈ Set.range (H.includeClosed F)
  rw [H.range_closed]
  exact ⟨q,hq⟩

theorem Covered.maximal [IsLocalRing R] (h : X.Covered)
    {x : X.locus F} (hx : IsClosed {x}) :
    (h.projection F).atPoint x = maximalIdeal R := by
  have hm := (h.projection F).closed {x} hx
  rw [Set.image_singleton,PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hm
  exact IsLocalRing.eq_maximalIdeal hm

namespace Trivialization
variable (H : Trivialization X)

theorem base_point (h : X.Covered) (F : FlagFamily R o)
    (z : PrimeSpectrum (H.C.algebra F)) :
    (h.projection F).atPoint (H.includeClosed F z) =
      Ideal.comap (H.C.base F) z.asIdeal :=
  (H.over (PrimeSpectrum.comap (H.C.quotient F) z)).trans
    (Ideal.comap_comap H.C.j (H.C.quotient F))

theorem max_of_closed (z : PrimeSpectrum (H.C.algebra F))
    (hz : IsClosed {H.includeClosed F z}) : z.asIdeal.IsMaximal := by
  rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  have h := H.open_embedding F
  have he : H.includeClosed F ⁻¹' {H.includeClosed F z} = {z} := by
    ext a
    exact h.injective.eq_iff
  rw [← he]
  exact hz.preimage h.continuous

theorem exists_completion [IsLocalRing R] [Fact p.Prime] (h : X.Covered)
    (ht : Completion.AtMaximal.{u}) (hR : Coefficient p R)
    (z : PrimeSpectrum (H.C.algebra F)) (hz : IsClosed {H.includeClosed F z}) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T) (c : H.C.algebra F →+* T),
      Coefficient p T ∧ SameJets c z.asIdeal (maximalIdeal T) := by
  obtain ⟨T,_,_,c,hn,hc,hj⟩ := ht _ _ (H.max_of_closed z hz)
  have ho := h.maximal hz
  rw [H.base_point h] at ho
  exact ⟨T,_,_,c,Completion.coefficient hj ho (H.C.finiteType F) hR hn hc,hj⟩

end Trivialization

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.LocalFlagFromEquations
section



/-! # The pointed open and the completed flag at its center -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Trivialization
variable {H : Trivialization X} {z : PrimeSpectrum (H.C.algebra F)} [IsLocalRing T]
    {c : H.C.algebra F →+* T} {U : Frames J ι T}

def closedPoint (T : Type u) [CommRing T] [IsLocalRing T] : PrimeSpectrum T :=
  ⟨maximalIdeal T,inferInstance⟩

theorem comap_closed (hc : SameJets c z.asIdeal (maximalIdeal T)) :
    PrimeSpectrum.comap c (closedPoint T) = z := PrimeSpectrum.ext hc.center

def neighborhood (h : X.Covered) (hT : Coefficient p T)
    (hc : SameJets c z.asIdeal (maximalIdeal T)) :
    PointedOpen (h.projection F) (H.includeClosed F z) T where
  S := H.C.algebra F
  j := H.C.base F
  ft := H.C.finiteType F
  incl := H.includeClosed F
  emb := H.open_embedding F
  over := H.base_point h F
  origin := closedPoint T
  c := c
  completes := by
    haveI := hT.complete
    rw [comap_closed hc]
    exact hc.equiv
  center := congrArg (H.includeClosed F) (comap_closed hc)

def localFlag (h : X.Covered) (hT : Coefficient p T)
    (hc : SameJets c z.asIdeal (maximalIdeal T))
    (hw : transition o (change c (H.C.frame F)) U) :
    LocalFlag p F l s (h.projection F) (H.includeClosed F z) where
  T := T
  V := neighborhood h hT hc
  v := c.comp (H.C.aux F)
  U := U
  formal := H.C.formal hc hT hw
  points := H.C.points

end Trivialization
end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.LocalFlagTracking
section


/-! # Tracking field points through the local completion and its affine open -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

def incidentPoint (X : FlagSpace o l s) {u : R →+* E} {a : S →+* E} {U : Frames J ι E}
    (h : F.Lies l s u a U) : X.locus F := ⟨X.point h.framed,X.point_mem (d:=h.framed) h⟩

def Follows (h : X.Covered) {x : X.locus F}
    (D : LocalFlag p F l s (h.projection F) x) : Prop :=
  ∀ {E : Type u} [Field E] (f : D.T →+* E),
    D.V.incl (PrimeSpectrum.comap D.V.c (kernelPoint f)) =
      X.incidentPoint (D.formal.lies.map f)

theorem Covered.localFlag [IsLocalRing R] [Fact p.Prime] (h : X.Covered)
    (ht : Completion.AtMaximal.{u}) (hR : Coefficient p R) (x : X.locus F) (hx : IsClosed {x}) :
    Nonempty (LocalFlag p F l s (h.projection F) x) := by
  obtain ⟨H,z,rfl⟩ := h.covers x
  obtain ⟨T,_,_,c,hT,hc⟩ := H.exists_completion h ht hR z hx
  exact ⟨Trivialization.localFlag h hT hc (transition.refl _ _)⟩

namespace Trivialization
variable {H : Trivialization X} {z : PrimeSpectrum (H.C.algebra F)} [IsLocalRing T]
    {c : H.C.algebra F →+* T} {U : Frames J ι T}

theorem follows (h : X.Covered) (hT : Coefficient p T)
    (hc : SameJets c z.asIdeal (maximalIdeal T))
    (hw : transition o (change c (H.C.frame F)) U) :
    Follows h (localFlag h hT hc hw) := by
  intro E _ f
  apply Subtype.ext
  change H.incl (PrimeSpectrum.comap (H.C.quotient F) (PrimeSpectrum.comap c (kernelPoint f))) =
    X.point _
  rw [← kernelPoint_comp,← kernelPoint_comp,H.atField]
  exact X.basis _ _ rfl rfl (hw.map f)

end Trivialization

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.RationalIncidencePoint
section


/-! # Points with surjective coefficient map are closed -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

variable {u : R →+* E} {a : S →+* E} {V : Frames J ι E}

theorem Trivialization.incident_chart (H : Trivialization X)
    (h : F.Lies l s u a V) (z : PrimeSpectrum (H.C.algebra F))
    (he : X.incidentPoint h = H.includeClosed F z) :
    ∃ f : H.C.algebra F →+* E, kernelPoint f = z ∧ f.comp (H.C.base F) = u ∧
      f.comp (H.C.aux F) = a ∧ transition o (change f (H.C.frame F)) V := by
  obtain ⟨b,hb,hj,ha,ht⟩ := H.chart h.framed (PrimeSpectrum.comap (H.C.quotient F) z)
    (congrArg Subtype.val he)
  obtain ⟨f,hf⟩ := H.C.corresponding h b hj ha ht
  subst b
  refine ⟨f,?_,hj,ha,ht⟩
  apply (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (H.C.quotient F)
    Ideal.Quotient.mk_surjective).injective
  rw [← kernelPoint_comp]
  exact hb

theorem Covered.rational_closed (H : X.Covered) (h : F.Lies l s u a V)
    (hu : Function.Surjective u) : IsClosed {X.incidentPoint h} := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨D,z,rfl⟩ := H.covers y
  have hs := specializes_iff_mem_closure.mpr hy
  have ho := D.open_embedding F
  obtain ⟨w,hw⟩ := specializes_iff_forall_open.mp hs _ ho.isOpen_range (Set.mem_range_self _)
  obtain ⟨f,rfl,hf,_,_⟩ := D.incident_chart h w hw.symm
  have hf' : Function.Surjective f := Function.Surjective.of_comp
    (show Function.Surjective (f ∘ (D.C.base F)) by
      change Function.Surjective (f.comp (D.C.base F))
      rwa [hf])
  have hc := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (kernelPoint f)).mpr
    (RingHom.ker_isMaximal_of_surjective f hf')
  rw [← hw,ho.isInducing.specializes_iff] at hs
  have hzw : z = kernelPoint f := specializes_iff_forall_closed.mp hs _ hc rfl
  rw [hzw,hw]
  exact Set.mem_singleton _

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.RegularTheory
section


/-! # Regular local rings and depth without assumptions on power series -/
noncomputable section
namespace BUFM.Geometry
open Conormal IsLocalRing
universe u
set_option maxHeartbeats 1200000

structure RegularTheory.{v} : Prop where
  /-- Localization of a regular local ring. -/
  reg : ∀ {A : Type v} [CommRing A], RegularLocal A →
    ∀ (Q : Ideal A) [Q.IsPrime], RegularLocal (Localization.AtPrime Q)
  /-- Cohen--Macaulay criterion for a regular sequence (Matsumura,
  Commutative Ring Theory, Cambridge, Chapters 6 and 7)
  in the height formulation, only for regular local rings. -/
  cut : ∀ {A : Type v} [CommRing A] {b : ℕ} (y : Fin b → A),
    RegularLocal A → equations y ≠ ⊤ →
    (∀ Q : Ideal A, ∀ [Q.IsPrime], equations y ≤ Q →
      (b : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q)) → Sequence y
  /-- Localization of a regular sequence at a prime containing it. -/
  localize : ∀ {A : Type v} [CommRing A] [IsNoetherianRing A] {b : ℕ}
    (y : Fin b → A), Sequence y → ∀ (Q : Ideal A) [Q.IsPrime],
      equations y ≤ Q → Sequence (localMap Q ∘ y)
  /-- Each nonzerodivisor drops depth by one (Matsumura, Chapter 6). -/
  depth : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {b c : ℕ} (y : Fin b → A), Sequence y → Deep A (b+c) → Deep (A ⧸ equations y) c
  /-- Each nonzerodivisor drops dimension by one. -/
  dimension : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {b : ℕ} (y : Fin b → A), Sequence y → ∃ d : ℕ, ringKrullDim (A ⧸ equations y) = d ∧
      ringKrullDim A = ↑(d+b)
  /-- Serre's criterion (Matsumura, Chapter 6) in the equivalent local form.
  At each prime of the quotient, either the local ring is normal or
  it has depth at least two. -/
  serre : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A),
    J ≠ ⊤ → (∀ Q : Ideal A, ∀ [Q.IsPrime], J ≤ Q →
      NormalLocal (layer J Q) ∨ Deep (layer J Q) 2) → NormalLocal (A ⧸ J)

end BUFM.Geometry

end
end


-- Positive.SequenceAtPrime
section


/-! # Localization of a regular sequence by clearing each preceding ideal -/
noncomputable section
namespace BUFM.Geometry.Canonical
open IsLocalRing
universe u
variable {R : Type u} [CommRing R] {n : ℕ} {x : Fin n → R}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


open IsLocalization

theorem local_sequence (hx : Sequence x) (Q : Ideal R) [Q.IsPrime] (hp : equations x ≤ Q) :
    Sequence (localMap Q ∘ x) := by
  let S := Localization.AtPrime Q
  constructor
  · rw [equations,Set.range_comp,← Ideal.map_span]
    apply (map_algebraMap_ne_top_iff_disjoint Q.primeCompl S (equations x)).mpr
    exact Set.disjoint_left.mpr (fun _ ht h ↦ ht (hp h))
  · intro j t
    rw [Set.image_comp,← Ideal.map_span,Function.comp_apply]
    obtain ⟨a,b,rfl⟩ := mk'_surjective Q.primeCompl t
    rw [show localMap Q (x j) = mk' S (x j) (1:Q.primeCompl) from (mk'_one _ _).symm,
      ← mk'_mul, mk'_mem_map_algebraMap_iff,mk'_mem_map_algebraMap_iff]
    rintro ⟨d,hd,h⟩
    exact ⟨d,hd,hx.2 j (d*a) (by rwa [mul_assoc])⟩

end BUFM.Geometry.Canonical

end
end


-- Positive.RegularLocalResults
section


/-! # The local-ring inputs after localization of sequences -/
noncomputable section
namespace BUFM.Geometry
open Conormal IsLocalRing
universe u
set_option maxHeartbeats 1200000

structure RegularResults.{v} : Prop where
  /-- Localization of a regular local ring. -/
  reg : ∀ {A : Type v} [CommRing A], RegularLocal A →
    ∀ (Q : Ideal A) [Q.IsPrime], RegularLocal (Localization.AtPrime Q)
  /-- Cohen--Macaulay criterion for a regular sequence (Matsumura,
  Commutative Ring Theory, Cambridge, Chapters 6 and 7)
  in the height formulation, only for regular local rings. -/
  cut : ∀ {A : Type v} [CommRing A] {b : ℕ} (y : Fin b → A),
    RegularLocal A → equations y ≠ ⊤ →
    (∀ Q : Ideal A, ∀ [Q.IsPrime], equations y ≤ Q →
      (b : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q)) → Sequence y
  /-- Each nonzerodivisor drops depth by one (Matsumura, Chapter 6). -/
  depth : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {b c : ℕ} (y : Fin b → A), Sequence y → Deep A (b+c) → Deep (A ⧸ equations y) c
  /-- Each nonzerodivisor drops dimension by one. -/
  dimension : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {b : ℕ} (y : Fin b → A), Sequence y → ∃ d : ℕ, ringKrullDim (A ⧸ equations y) = d ∧
      ringKrullDim A = ↑(d+b)
  /-- Serre's criterion (Matsumura, Chapter 6) in the equivalent local form.
  At each prime of the quotient, either the local ring is normal or
  it has depth at least two. -/
  serre : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A),
    J ≠ ⊤ → (∀ Q : Ideal A, ∀ [Q.IsPrime], J ≤ Q →
      NormalLocal (layer J Q) ∨ Deep (layer J Q) 2) → NormalLocal (A ⧸ J)

theorem RegularResults.theory (h : RegularResults.{u}) : RegularTheory.{u} :=
  ⟨h.reg,h.cut,fun _ hy Q _ hQ ↦ Canonical.local_sequence hy Q hQ,h.depth,h.dimension,h.serre⟩

end BUFM.Geometry

end
end


-- Positive.RationalFlagBasis
section


/-! # Choosing a lift of a prescribed basis of the residual flag -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

variable [IsLocalRing T]

theorem lift_pattern {P : ι → ι → Prop} (M : GL ι (ResidueField T)) (h : On P M.val) :
    ∃ W : GL ι T, GeneralLinearGroup.map (residue T) W = M ∧ On P W.val := by
  classical
  choose g hg using (residue_surjective (R:=T))
  let f := fun a : ResidueField T ↦ if a = 0 then (0:T) else g a
  have hf (a : ResidueField T) : residue T (f a) = a := by
    by_cases ha : a = 0
    · simp [f,ha]
    simp [f,ha,hg]
  let X := M.val.map f
  have he : (residue T).mapMatrix X = M.val := Matrix.ext fun _ _ ↦ hf _
  have hi : IsUnit X := by
    rw [Matrix.isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,
      RingHom.map_det,he]
    exact ((Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit).ne_zero
  refine ⟨hi.unit,Units.ext ?_,?_⟩
  · change (residue T).mapMatrix hi.unit.val = M.val
    rw [hi.unit_spec,he]
  intro i k hik
  rw [hi.unit_spec]
  simp [X,f,h i k hik]

theorem lift_transition (U : Frames J ι T) (V : Frames J ι (ResidueField T))
    (h : transition o (change (residue T) U) V) :
    ∃ W : Frames J ι T, transition o U W ∧ change (residue T) W = V := by
  choose L hl hn using fun j ↦ lift_pattern (P:=upper (rankOf (o j)))
    ((change (residue T) U j)⁻¹ * V j) (h j)
  refine ⟨fun j ↦ U j * L j,?_,?_⟩
  · intro j
    rw [Units.val_mul,← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul]
    exact hn j
  funext j
  rw [change,map_mul,hl]
  exact mul_inv_cancel_left _ _

end FlagFamily
end BUFM.Incidence

end
end


-- Positive.LiftTheSpecifiedBasis
section



/-! # Prescribing the exact basis at a rational closed point -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Trivialization
variable {H : Trivialization X} {z : PrimeSpectrum (H.C.algebra F)} [IsLocalRing T]
    {c : H.C.algebra F →+* T}

theorem identify_residue (h : SameJets c z.asIdeal (maximalIdeal T))
    {f : H.C.algebra F →+* E} (he : kernelPoint f = z) (hf : Function.Surjective f) :
    ∃ r : E →+* ResidueField T, r.comp f = (residue T).comp c ∧ Function.Surjective r := by
  subst z
  have hk : RingHom.ker f ≤ RingHom.ker ((residue T).comp c) := (Completion.kernel h).symm.le
  let r := f.liftOfSurjective hf ⟨(residue T).comp c,hk⟩
  have hr : r.comp f = (residue T).comp c :=
    RingHom.ext fun x ↦ RingHom.liftOfRightInverse_comp_apply f (Function.surjInv hf)
      (Function.surjInv_eq hf) ⟨(residue T).comp c,hk⟩ x
  refine ⟨r,hr,fun y ↦ ?_⟩
  obtain ⟨x,hx⟩ := Completion.residue_onto h y
  exact ⟨f x,(DFunLike.congr_fun hr x).trans hx⟩

theorem fixed_basis {u : R →+* E} {a : S →+* E} (B : Frames J ι S)
    (h : F.Lies l s u a (change a B)) (he : X.incidentPoint h = H.includeClosed F z)
    (hc : SameJets c z.asIdeal (maximalIdeal T)) (ha : Function.Surjective a) :
    Function.Surjective ((residue T).comp (c.comp (H.C.aux F))) ∧
    ∃ U : Frames J ι T, transition o (change c (H.C.frame F)) U ∧
      change (residue T) U = change ((residue T).comp (c.comp (H.C.aux F))) B := by
  obtain ⟨f,hf,_,hb,ht⟩ := H.incident_chart h z he
  subst a
  obtain ⟨r,hr,hs⟩ := identify_residue hc hf (Function.Surjective.of_comp ha)
  let b := (residue T).comp (c.comp (H.C.aux F))
  have heq : b = r.comp (f.comp (H.C.aux F)) := by
    rw [← RingHom.comp_assoc,hr]
    rfl
  have hi : Function.Surjective b := heq.symm ▸ hs.comp ha
  refine ⟨hi,lift_transition _ _ ?_⟩
  change transition o (change ((residue T).comp c) (H.C.frame F)) (change b B)
  rw [← hr,heq]
  exact ht.map r

end Trivialization

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.TrackingRationalFlags
section



/-! # The rational point, its specified closed basis and its field-valued specializations -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

theorem Covered.tracked [IsLocalRing R] [Fact p.Prime] (h : X.Covered)
    (ht : Completion.AtMaximal.{u}) (hR : Coefficient p R)
    {u : R →+* E} {a : S →+* E} (B : Frames J ι S)
    (hr : F.Lies l s u a (change a B)) (hu : Function.Surjective u) (ha : Function.Surjective a) :
    ∃ D : LocalFlag p F l s (h.projection F) (X.incidentPoint hr), D.Rational B ∧ Follows h D := by
  obtain ⟨H,z,hz⟩ := h.covers (X.incidentPoint hr)
  rw [← hz]
  have hc := h.rational_closed hr hu
  rw [← hz] at hc
  obtain ⟨T,_,_,c,hT,hc⟩ := H.exists_completion h ht hR z hc
  obtain ⟨hs,U,hw,he⟩ := Trivialization.fixed_basis B hr hz.symm hc ha
  exact ⟨Trivialization.localFlag h hT hc hw,⟨hs,he.symm⟩,Trivialization.follows h hT hc hw⟩

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.TwoFlagsOverOnePrime
section



/-! # Common geometric representatives of two flags over the same prime -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

theorem represented (x : X.locus F) :
    ∃ (E : Type u) (_ : Field E) (u : R →+* E) (a : S →+* E) (U : Frames J ι E)
      (h : F.Lies l s u a U), X.incidentPoint h = x := by
  obtain ⟨E,_,d,hd,he⟩ := x.property
  exact ⟨E,_,d.u,d.a,d.U,hd,Subtype.ext he⟩

theorem extend_point (X : FlagSpace o l s) {u : R →+* E} {a : S →+* E}
    {U : Frames J ι E} {E' : Type u} [Field E']
    (h : F.Lies l s u a U) (f : E →+* E') :
    X.incidentPoint (h.map f) = X.incidentPoint h :=
  Subtype.ext (X.extend h.framed f)

theorem change_base (X : FlagSpace o l s) {u : R →+* E} {a : S →+* E}
    {U : Frames J ι E} {E' : Type u} [Field E'] (h : F.Lies l s u a U)
    (f : E →+* E') {v : R →+* E'} (hv : f.comp u = v) :
    ∃ h' : F.Lies l s v (f.comp a) (change f U), X.incidentPoint h' = X.incidentPoint h := by
  subst v
  exact ⟨_,X.extend_point h f⟩

theorem Covered.fibre_pair (H : X.Covered) (x y : X.locus F)
    (he : (H.projection F).atPoint x = (H.projection F).atPoint y) :
    ∃ (E : Type u) (_ : Field E) (_ : IsAlgClosed E) (u : R →+* E) (a b : S →+* E)
      (U V : Frames J ι E) (h : F.Lies l s u a U) (g : F.Lies l s u b V),
        X.incidentPoint h = x ∧ X.incidentPoint g = y := by
  obtain ⟨E,_,u,a,U,hx,rfl⟩ := represented x
  obtain ⟨E',_,v,b,V,hy,rfl⟩ := represented y
  obtain ⟨D,_,_,i,j,hij⟩ := common_closed u v
    ((X.over hx.framed).symm.trans (he.trans (X.over hy.framed)))
  obtain ⟨h',p⟩ := X.change_base hx i hij
  exact ⟨D,inferInstance,inferInstance,_,_,_,_,_,h',hy.map j,p,X.extend_point hy j⟩

theorem Covered.lift (H : X.Covered) (u : R →+* E) (x : X.locus F)
    (he : (H.projection F).atPoint x = RingHom.ker u) :
    ∃ (E' : Type u) (_ : Field E') (f : E →+* E') (a : S →+* E') (U : Frames J ι E')
      (h : F.Lies l s (f.comp u) a U), X.incidentPoint h = x := by
  obtain ⟨E',_,v,b,V,hv,rfl⟩ := represented x
  obtain ⟨D,_,_,i,j,hij⟩ := common_closed v u ((X.over hv.framed).symm.trans he)
  obtain ⟨h',p⟩ := X.change_base hv i hij
  exact ⟨D,_,j,_,_,h',p⟩

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.IncidenceFromFlags
section



/-! # Functorial displays on closed incidence schemes -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

variable [IsLocalRing R] [Fact p.Prime]
namespace Covered

def display (H : X.Covered) (ht : Completion.AtMaximal.{u}) (hR : Coefficient p R)
    (F : FlagFamily R o) : Display p F l s where
  Y := X.locus F
  sober := (H.closed F).isClosedEmbedding_subtypeVal.quasiSober
  P := H.projection F
  atField := fun h ↦ X.incidentPoint h
  over := fun h ↦ X.over h.framed
  basis := fun h g e ↦ Subtype.ext (X.basis h.framed g.framed rfl rfl e)
  pair := H.fibre_pair
  closed := H.localFlag ht hR
  rational := by
    intro E _ _ u a B h hu ha
    obtain ⟨D,hD,_⟩ := H.tracked ht hR B h hu ha
    exact ⟨H.rational_closed h hu,D,hD⟩

theorem functorial (H : X.Covered) (ht : Completion.AtMaximal.{u}) (hR : Coefficient p R)
    (F : FlagFamily R o) : (H.display ht hR F).Functorial := by
  refine ⟨fun h f ↦ X.extend_point h f,?_,H.lift,?_⟩
  · intro A E E' _ _ _ _ u a U h f g hf
    exact IsEmbedding.subtypeVal.isInducing.specializes_iff.mp (X.specialize h.framed f g hf)
  · intro E _ _ u a B h hu ha
    exact H.tracked ht hR B h hu ha

end Covered

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.IncidenceChangeOfBase
section


/-! # Restriction of finite maps to the incidence subspaces -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

variable {s' : K →+* A} {v : S →+* A} {Z : FlagSpace o l s'}

def shrink (he : v.comp s = s') (d : Framed J ι l s' E) : Framed J ι l s E :=
  ⟨d.u,d.a.comp v,by rw [RingHom.comp_assoc,he,d.comp],d.U⟩

structure BaseChange (X : FlagSpace o l s) (Z : FlagSpace o l s') (v : S →+* A) where
  triangle : v.comp s = s'
  map : Z.Y → X.Y
  continuous : Continuous map
  onField : ∀ {E : Type u} [Field E] (d : Framed J ι l s' E), map (Z.point d) = X.point (shrink triangle d)
  closed : v.Finite → IsClosedMap map

namespace BaseChange
variable (b : BaseChange X Z v)

theorem into {z : Z.Y} (hz : z ∈ Z.locus F) : b.map z ∈ X.locus F := by
  obtain ⟨E,_,d,h,rfl⟩ := hz
  rw [b.onField]
  exact X.point_mem (d := shrink b.triangle d) (Lies.restrict h b.triangle)

def restrict (F : FlagFamily R o) (x : Z.locus F) : X.locus F := ⟨b.map x.val,b.into x.property⟩

theorem at_flag {u : R →+* E} {a : A →+* E} {U : Frames J ι E}
    (h : F.Lies l s' u a U) :
    b.restrict F (Z.incidentPoint h) = X.incidentPoint (h.restrict b.triangle) :=
  Subtype.ext (b.onField h.framed)

theorem over (x : Z.locus F) :
    X.P.atPoint (b.restrict F x).val = Z.P.atPoint x.val := by
  obtain ⟨E,_,u,a,U,h,rfl⟩ := represented x
  rw [b.at_flag]
  exact (X.over _).trans (Z.over h.framed).symm

theorem isContinuous (F : FlagFamily R o) : Continuous (b.restrict F) :=
  (b.continuous.comp continuous_subtype_val).subtype_mk _

theorem isClosedMap (hZ : Z.Covered) (F : FlagFamily R o) (hv : v.Finite) :
    IsClosedMap (b.restrict F) := by
  intro t ht
  have hc := ((b.closed hv).comp (hZ.closed F).isClosedEmbedding_subtypeVal.isClosedMap) t ht
  have he : b.restrict F '' t = Subtype.val ⁻¹' ((b.map ∘ Subtype.val) '' t) := by
    ext x
    exact ⟨fun ⟨y,hy,he⟩ ↦ ⟨y,hy,congrArg Subtype.val he⟩,
      fun ⟨y,hy,he⟩ ↦ ⟨y,hy,Subtype.ext he⟩⟩
  rw [he]
  exact hc.preimage continuous_subtype_val

end BaseChange

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.OntoFlagLocus
section


/-! # Lifting flag points by lying over and field amalgamation -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

variable {s' : K →+* A} {v : S →+* A} {Z : FlagSpace o l s'}

namespace BaseChange
variable (b : BaseChange X Z v)

theorem extend_field (a : S →+* E) (hv : v.Finite) (hi : Function.Injective v) :
    ∃ (D : Type u) (_ : Field D) (i : E →+* D) (g : A →+* D), g.comp v = i.comp a := by
  letI := v.toAlgebra
  letI : Algebra.IsIntegral S A := ⟨hv.to_isIntegral⟩
  letI := RingHom.ker_isPrime a
  obtain ⟨q,_,hq,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker a) (⊥ : Ideal A)
    ((Ideal.comap_bot_of_injective v hi).le.trans bot_le)
  obtain ⟨D,_,g,hg⟩ := generic_point (⟨q,hq⟩ : PrimeSpectrum A)
  have hg' : RingHom.ker g = q := congrArg PrimeSpectrum.asIdeal hg
  obtain ⟨L,_,_,i,j,he⟩ := common_closed (g.comp v) a
    (by rw [← RingHom.comap_ker,hg']; exact hc)
  exact ⟨L,_,j,i.comp g,he⟩

theorem onto (F : FlagFamily R o) (hv : v.Finite) (hi : Function.Injective v) :
    Function.Surjective (b.restrict F) := by
  intro x
  obtain ⟨E,_,u,a,U,h,rfl⟩ := represented x
  obtain ⟨D,_,i,g,hg⟩ := extend_field a hv hi
  have hm := h.map i
  have hc : g.comp s' = (i.comp u).comp l := by
    rw [← b.triangle,← RingHom.comp_assoc,hg,hm.comp]
  have hz : F.Lies l s' (i.comp u) g (change i U) := ⟨hm.ideal,hc,hm.preserve,?_⟩
  · refine ⟨Z.incidentPoint hz,?_⟩
    rw [b.at_flag,← X.extend_point h i]
    exact Subtype.ext (X.basis _ _ rfl hg (transition.refl _ _))
  · exact hm.graded

end BaseChange

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.AlignFlagFrames
section


/-! # Two lifts over one flag with identical frames after scalar extension -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

variable {s' : K →+* A} {v : S →+* A} {Z : FlagSpace o l s'}

namespace BaseChange
variable (b : BaseChange X Z v)

theorem common_frame {u : R →+* E} {a : A →+* E} {V : Frames J ι E}
    (Z : FlagSpace o l s') (h : F.Lies l s' u a V)
    {j : R →+* B} {U : Frames J ι B} {f : B →+* E} (hu : f.comp j = u)
    (ht : transition o (change f U) V) {D : Type u} [Field D]
    (i : E →+* D) {r : B →+* D} (hr : i.comp f = r) :
    ∃ h' : F.Lies l s' (r.comp j) (i.comp a) (change r U),
      Z.incidentPoint h' = Z.incidentPoint h := by
  subst u r
  refine ⟨(h.map i).adapt (ht.map i).symm,?_⟩
  rw [← Z.extend_point h i]
  exact Subtype.ext (Z.basis _ _ rfl rfl (ht.map i))

theorem pair (H : X.Covered) (x y : Z.locus F) (he : b.restrict F x = b.restrict F y) :
    ∃ (E : Type u) (_ : Field E) (u : R →+* E) (a c : A →+* E) (U : Frames J ι E)
      (h : F.Lies l s' u a U) (g : F.Lies l s' u c U),
        a.comp v = c.comp v ∧ Z.incidentPoint h = x ∧ Z.incidentPoint g = y := by
  obtain ⟨E,_,u,a,U,h,rfl⟩ := represented x
  obtain ⟨E',_,u',c,V,k,rfl⟩ := represented y
  rw [b.at_flag,b.at_flag] at he
  obtain ⟨C,z,hz⟩ := H.covers (X.incidentPoint (k.restrict b.triangle))
  obtain ⟨f,hf,fu,fa,ft⟩ := C.incident_chart (h.restrict b.triangle) z (he.trans hz.symm)
  obtain ⟨g,hg,gu,gc,gt⟩ := C.incident_chart (k.restrict b.triangle) z hz.symm
  obtain ⟨D,_,_,i,j,hij⟩ := common_closed f g (congrArg PrimeSpectrum.asIdeal (hf.trans hg.symm))
  obtain ⟨h',hx⟩ := common_frame Z h fu ft i hij
  obtain ⟨k',hy⟩ := common_frame Z k gu gt j rfl
  refine ⟨D,_,_,_,_,_,h',k',?_,hx,hy⟩
  rw [RingHom.comp_assoc,RingHom.comp_assoc,← fa,← gc,← RingHom.comp_assoc,hij]
  rfl

end BaseChange

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.ProjectiveIncidenceSystem
section


/-! # Incidence systems from products of full flag varieties -/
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

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

variable {s' : K →+* A} {v : S →+* A} {Z : FlagSpace o l s'}

namespace BaseChange
variable (b : BaseChange X Z v)

def arrow [IsLocalRing R] [Fact p.Prime] (H : X.Covered) (G : Z.Covered)
    (ht : Completion.AtMaximal.{u}) (hR : Coefficient p R) (F : FlagFamily R o) :
    Arrow (H.display ht hR F) (G.display ht hR F) v where
  triangle := b.triangle
  map := b.restrict F
  continuous := b.isContinuous F
  over := b.over
  onField := b.at_flag
  closed := b.isClosedMap G F
  onto := b.onto F
  pair := b.pair H

end BaseChange

/-- Products of ordinary full flag varieties after finite base extension.
Neither the equations defining a closed subscheme nor completions at its
points are part of this input. -/
structure Family (o : J → Index ι) (l : K →+* R) where
  space : ∀ {S : Type u} [CommRing S] (s : K →+* S), s.Finite → FlagSpace o l s
  cover : ∀ {S : Type u} [CommRing S] (s : K →+* S) (hs : s.Finite), (space s hs).Covered
  change : ∀ {S A : Type u} [CommRing S] [CommRing A] {s : K →+* S} {s' : K →+* A}
    (hs : s.Finite) (ha : s'.Finite) (v : S →+* A),
    v.comp s = s' → BaseChange (space s hs) (space s' ha) v

def Family.system [IsLocalRing R] [Fact p.Prime] (H : Family o l) (ht : Completion.AtMaximal.{u})
    (hR : Coefficient p R) (F : FlagFamily R o) : System p F l where
  space s hs := (H.cover s hs).display ht hR F
  arrow hs ha v he := (H.change hs ha v he).arrow (H.cover _ hs) (H.cover _ ha) ht hR F

def FullFlags : Prop :=
  ∀ {K R ι J : Type w} [CommRing K] [CommRing R] [IsNoetherianRing R] [IsNoetherianRing K]
    [Fintype ι] [DecidableEq ι] [Finite J] (o : J → Index ι) (l : K →+* R), Nonempty (Family o l)

theorem incidence (H : FullFlags.{u}) (ht : Completion.AtMaximal.{u}) : ProjectiveFlags.{u} := by
  intro K R ι J _ _ _ _ _ _ _ o p _ hR F l
  letI := hR.noetherian
  obtain ⟨D⟩ := H o l
  exact ⟨D.system ht hR F,fun s hs ↦ (D.cover s hs).functorial ht hR F⟩

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end
