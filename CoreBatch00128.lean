import BUFM.FiniteDvrPoint
import BUFM.FiniteNormalization
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import CoreBatch00117
import BUFM.SinglePower
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import BUFM.AmpleResidual
import BUFM.QuadraticSign
import Positive.GenericDual
import BUFM.OddMultiplier
import BUFM.SingleDual
import CoreBatch00104


-- Positive.FiniteDVRLocal
section




/-! # Finite local extensions of a discrete valuation ring and their residue fields -/
noncomputable section
namespace BUFM.Reduction.FiniteDVR
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry Curves
variable {R S L : Type u} [CommRing R] [CommRing S] [Field L]
    {p : ℕ} {f : R →+* S}

variable [IsLocalRing R] [IsLocalRing S]

theorem is_local (hf : f.IsIntegral) : IsLocalHom f := by
  have he := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal'
    f hf (maximalIdeal S))
  constructor
  intro x hx
  by_contra hn
  have hm : x ∈ maximalIdeal R := hn
  rw [← he] at hm
  exact hm hx

theorem finite_residue [Finite (ResidueField R)] (hf : f.Finite) :
    Finite (ResidueField S) := by
  haveI := is_local hf.to_isIntegral
  have h : (ResidueField.map f).Finite := RingHom.Finite.of_comp_finite
    (f := residue R) (by
      rw [ResidueField.map_comp_residue]
      exact (RingHom.Finite.of_surjective _ residue_surjective).comp hf)
  letI := (ResidueField.map f).toAlgebra
  haveI : Module.Finite (ResidueField R) (ResidueField S) := h
  exact Module.finite_of_finite (ResidueField R)

theorem not_field (hi : Function.Injective f) (hf : f.IsIntegral) (h : maximalIdeal R ≠ ⊥) :
    maximalIdeal S ≠ ⊥ := by
  haveI := is_local hf
  obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt (show (⊥ : Ideal R) < maximalIdeal R from bot_lt_iff_ne_bot.mpr h)
  intro hS
  have he : f x ∈ maximalIdeal S := fun hu ↦ (show ¬ IsUnit x from hx) (IsLocalHom.map_nonunit (f := f) x hu)
  rw [hS,Ideal.mem_bot] at he
  exact hx' (Ideal.mem_bot.mpr (hi (he.trans (map_zero f).symm)))

theorem discrete [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    (hd : AtMostOne (⊥ : Ideal R)) (hn : maximalIdeal R ≠ ⊥) :
    IsDiscreteValuationRing R := by
  have he := IsDiscreteValuationRing.TFAE R (isField_iff_maximalIdeal_eq.not.mpr hn)
  apply (he.out 0 3).mpr
  refine ⟨inferInstance,maximalIdeal R,⟨hn,inferInstance⟩,fun q hq ↦ ?_⟩
  exact le_antisymm (le_maximalIdeal hq.2.ne_top) (hd q hq.2 (bot_lt_iff_ne_bot.mpr hq.1))

end BUFM.Reduction.FiniteDVR

end
end


-- Positive.FiniteAlgebraFibre
section



/-! # Maximal ideals over the closed point of a local ring -/
noncomputable section
namespace BUFM.Patch.CompleteAlgebra
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable [IsLocalRing R] {f : R →+* S}

theorem artinian (hf : f.Finite) : IsArtinianRing (S ⧸ Ideal.map f (maximalIdeal R)) := by
  let I := Ideal.map f (maximalIdeal R)
  let q : ResidueField R →+* S ⧸ I := Ideal.quotientMap I f Ideal.le_comap_map
  have hq : q.Finite := by
    apply RingHom.Finite.of_comp_finite (f:=residue R)
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hf
  letI := q.toAlgebra
  haveI : Module.Finite (ResidueField R) (S ⧸ I) := hq
  exact IsArtinianRing.of_finite (ResidueField R) (S ⧸ I)

theorem proper [Nontrivial S] (hf : f.IsIntegral) :
    Ideal.map f (maximalIdeal R) ≠ ⊤ := by
  obtain ⟨Q,hQ⟩ := Ideal.exists_maximal S
  have he := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f hf Q)
  exact ne_top_of_le_ne_top hQ.ne_top (Ideal.map_le_iff_le_comap.mpr he.ge)

theorem closed_prime [IsLocalRing S] (hf : f.IsIntegral) :
    maximalIdeal S ≤ (Ideal.map f (maximalIdeal R)).radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro Q ⟨h,hQ⟩
  have hq := Ideal.map_le_iff_le_comap.mp h
  have he := (maximalIdeal.isMaximal R).eq_of_le (inferInstance : (Ideal.comap f Q).IsPrime).ne_top hq
  have hm : (Ideal.comap f Q).IsMaximal := he ▸ maximalIdeal.isMaximal R
  exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f hf Q hm)).ge

end BUFM.Patch.CompleteAlgebra

end
end


-- Positive.NormalCurveDimension
section


/-! # One-dimensional normalizations of complete local domains -/
noncomputable section
namespace BUFM.Reduction.FiniteDVR
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry Curves
variable {R S L : Type u} [CommRing R] [CommRing S] [Field L]
    {p : ℕ} {f : R →+* S}

variable [IsDomain S] [IsLocalRing R] [IsLocalRing S]

theorem one_above (hf : f.IsIntegral) (hd : AtMostOne (⊥ : Ideal R)) :
    AtMostOne (⊥ : Ideal S) := by
  intro q hq h₀
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral R S := ⟨hf⟩
  have hn : Ideal.comap f q ≠ ⊥ := fun h ↦ h₀.ne' (Ideal.eq_bot_of_comap_eq_bot
    (R := R) (S := S) h)
  have hp := hq.comap f
  have he := le_antisymm (le_maximalIdeal hp.ne_top) (hd _ hp (bot_lt_iff_ne_bot.mpr hn))
  have hm : (Ideal.comap f q).IsMaximal := he.symm ▸ maximalIdeal.isMaximal R
  exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f hf q hm)).symm.le

omit [IsDomain S] [IsLocalRing S] in
theorem normalized [IsDomain R] [IsNoetherianRing R] [CharP (ResidueField R) p]
    (N : FiniteNormalization R) (hd : AtMostOne (⊥ : Ideal R))
    (hn : maximalIdeal R ≠ ⊥) :
    ∃ (V : Curves.Valuation.{u} p) (s : R →+* V.D), Function.Injective s ∧
        Ideal.map s (maximalIdeal R) ≤ maximalIdeal V.D := by
  haveI := is_local N.finite.to_isIntegral
  haveI := discrete (one_above N.finite.to_isIntegral hd)
    (not_field N.birational.inj N.finite.to_isIntegral hn)
  haveI : CharP (ResidueField N.A) p :=
    charP_of_injective_ringHom (ResidueField.map N.v).injective p
  exact ⟨{ D := N.A },N.v,N.birational.inj,Curves.map_local _⟩

end BUFM.Reduction.FiniteDVR

end
end


-- BUFM.SteinbergExponential
section

set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {f : Module.End k V}
set_option maxHeartbeats 600000

theorem Long.tangent (h : Long f) {a : k} (ha : a ≠ 0)
    {P : Module.End k V} (hp : Commute P f) : Long (a • f + P * f^2) := by
  let x := algebraMap k (Module.End k V) a
  have hx : IsUnit x := IsUnit.map _ (isUnit_iff_ne_zero.mpr ha)
  have hn : IsNilpotent (P * f) := hp.isNilpotent_mul_right ⟨_,h.zero⟩
  have hu : IsUnit (x + P*f) :=
    hn.isUnit_add_left_of_commute hx (Algebra.commutes a _).symm
  have hc : Commute (x + P*f) f :=
    Commute.add_left (Algebra.commutes a f) (hp.mul_left (Commute.refl _))
  have he : (x + P*f)*f = a • f + P*f^2 := by
    rw [add_mul,Algebra.smul_def,pow_two,mul_assoc]
  rw [← he]
  constructor
  · rw [hc.mul_pow,h.zero,mul_zero]
  intro i hi h₀
  rw [hc.mul_pow] at h₀
  exact h.lower i hi ((hu.pow i).mul_left_cancel (h₀.trans (mul_zero _).symm))

theorem Long.polynomial (h : Long f) {a : k} (ha : a ≠ 0)
    (m : ℕ) (b : ℕ → k) :
    Long (a • f + ∑ i ∈ Finset.range m, b i • f^(i+2)) := by
  let P := ∑ i ∈ Finset.range m, b i • f^i
  have he : P * f^2 = ∑ i ∈ Finset.range m, b i • f^(i+2) := by
    unfold P
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc,pow_add]
  rw [← he]
  apply h.tangent ha
  unfold P
  apply Commute.sum_left
  intro i _
  show b i • f^i * f = f * (b i • f^i)
  rw [smul_mul_assoc,mul_smul_comm,← pow_succ,← pow_succ']

end BUFM.SingleBlock

end
end


-- Positive.ConverseExponential
section


/-! # Detecting a principal nilpotent from a single inertia element -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {A B : Module.End k V} {q i : ℕ}

theorem Long.of_polynomial (hz : A ^ finrank k V = 0) (a : k)
    (m : ℕ) (b : ℕ → k)
    (h : Long (a • A + ∑ i ∈ Finset.range m, b i • A^(i+2))) : Long A := by
  let P := ∑ i ∈ Finset.range m, b i • A^(i+1)
  have hc : Commute P A := by
    apply Commute.sum_left
    intro i _
    show b i • A^(i+1) * A = A * (b i • A^(i+1))
    rw [smul_mul_assoc,mul_smul_comm,← pow_succ,← pow_succ']
  have hp : P * A = ∑ i ∈ Finset.range m, b i • A^(i+2) := by
    unfold P
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc,← pow_succ]
  rw [← hp,Algebra.smul_def,← add_mul] at h
  refine ⟨hz,?_⟩
  intro d hd he
  apply h.lower d hd
  rw [(Commute.add_left (Algebra.commutes a A) hc).mul_pow,he,mul_zero]

end BUFM.SingleBlock

end
end


-- Positive.TraceProjection
section



/-! # Characteristic zero idempotents and nondegeneracy of the trace -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Module
theorem zero_projection [CharZero F] (e : Matrix ι ι F)
    (he : e*e = e) (ht : e.trace = 0) : e = 0 := by
  let f := toLin' e
  have hp : LinearMap.IsProj (LinearMap.range f) f := by
    refine ⟨fun _ ↦ LinearMap.mem_range_self f _,?_⟩
    rintro _ ⟨x,rfl⟩
    change ((toLin' e).comp (toLin' e)) x = toLin' e x
    rw [← toLin'_mul,he]
  have hr := hp.trace
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F ι)] at hr
  have h : (finrank F (LinearMap.range f) : F) = 0 := by
    rw [← hr]
    change Matrix.trace (LinearMap.toMatrix' (toLin' e)) = 0
    simpa using ht
  have hz := Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp h)
  apply toLin'.injective
  rw [map_zero]
  exact LinearMap.range_eq_bot.mp hz

end BUFM.Isobaric

end
end


-- Positive.ColumnStability
section


/-! # Stable complements and the matrix representation -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

def CompletelyReducible (r : G →* Matrix ι ι F) :=
  ∀ U : Submodule F (ι → F), (∀ g x, x ∈ U → r g *ᵥ x ∈ U) →
    ∃ V : Submodule F (ι → F), IsCompl U V ∧ ∀ g x, x ∈ V → r g *ᵥ x ∈ V

def Invariant (r : G →* Matrix ι ι F) (A : Submodule F (Matrix ι ι F)) :=
  ∀ g x, x ∈ A → r g * x ∈ A

theorem Invariant.sup (ha : Invariant r A) (hb : Invariant r B) :
    Invariant r (A ⊔ B) := by
  intro g x hx
  obtain ⟨a,h,b,k,rfl⟩ := mem_sup.mp hx
  rw [Matrix.mul_add]
  exact mem_sup.mpr ⟨_,ha g a h,_,hb g b k,rfl⟩

def columnAt (F : Type v) [Field F] (i : ι) : (ι → F) →ₗ[F] Matrix ι ι F where
  toFun y := Matrix.of (fun j k ↦ if i = k then y j else 0)
  map_add' x y := by ext j k; simp; split <;> simp
  map_smul' c x := by ext j k; simp

theorem columns (M : Matrix ι ι F) : ∑ i, columnAt F i (M.col i) = M := by
  ext j k
  simp [Matrix.sum_apply,columnAt,Matrix.col]

theorem column_mul (M : Matrix ι ι F) (i : ι) (x : ι → F) :
    M * columnAt F i x = columnAt F i (M *ᵥ x) := by
  ext j k
  by_cases h : i = k
  · simp [Matrix.mul_apply,columnAt,h,Matrix.mulVec,dotProduct]
  · simp [Matrix.mul_apply,columnAt,h]

end BUFM.Isobaric

end
end


-- Positive.ColumnComplement
section


/-! # Extending a complement one column at a time -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

theorem CompletelyReducible.extend (h : CompletelyReducible r)
    (ha : Invariant r A) (hb : Invariant r B) (hd : Disjoint A B) (i : ι) :
    ∃ C, Invariant r C ∧ Disjoint A C ∧ B ≤ C ∧ ∀ x, columnAt F i x ∈ A ⊔ C := by
  let U := (A ⊔ B).comap (columnAt F i)
  have hu : ∀ g x, x ∈ U → r g *ᵥ x ∈ U := by
    intro g x hx
    change columnAt F i (r g *ᵥ x) ∈ A ⊔ B
    rw [← column_mul]
    exact ha.sup hb _ _ hx
  obtain ⟨V,hc,hv⟩ := h _ hu
  let W := V.map (columnAt F i)
  have hw : Invariant r W := by
    intro g x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨_,hv g y hy,(column_mul _ i y).symm⟩
  refine ⟨B ⊔ W,hb.sup hw,?_,le_sup_left,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨b,hb',c,hw',rfl⟩ := mem_sup.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw'
    have hu' : y ∈ U := mem_sup.mpr ⟨_,hx,-b,B.neg_mem hb',by abel⟩
    have hy' := Submodule.disjoint_def.mp hc.disjoint y hu' hy
    rw [hy',map_zero,add_zero] at hx ⊢
    exact Submodule.disjoint_def.mp hd _ hx hb'
  intro x
  have hx : x ∈ U ⊔ V := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_sup.mp hx
  rw [map_add,← sup_assoc]
  exact mem_sup.mpr ⟨_,ha',_,mem_map.mpr ⟨_,hb',rfl⟩,rfl⟩

theorem CompletelyReducible.columns (h : CompletelyReducible r)
    (ha : Invariant r A) (t : Finset ι) :
    ∃ B, Invariant r B ∧ Disjoint A B ∧ ∀ i ∈ t, ∀ x, columnAt F i x ∈ A ⊔ B := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⊥,by intro g x hx; rw [show x = 0 from hx,Matrix.mul_zero]; exact zero_mem _,
      disjoint_bot_right,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨B,hb,hd,ht⟩ := ih
    obtain ⟨C,hc,hD,hle,hi⟩ := h.extend ha hb hd i
    refine ⟨C,hc,hD,?_⟩
    intro j hj x
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi x
    · exact (show A ⊔ B ≤ A ⊔ C from sup_le_sup_left hle A) (ht j hj x)

end BUFM.Isobaric

end
end


-- Positive.StableQuotient
section


/-! # Stable complements for sums of equivariant images -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : G →* Matrix κ κ F} {U V : Submodule F (ι → F)}

def StableSpace (r : G →* Matrix ι ι F) (U : Submodule F (ι → F)) :=
  ∀ g x, x ∈ U → r g *ᵥ x ∈ U

theorem StableSpace.sup (ha : StableSpace r U) (hb : StableSpace r V) :
    StableSpace r (U ⊔ V) := by
  intro g x hx
  obtain ⟨a,h,b,k,rfl⟩ := mem_sup.mp hx
  rw [mulVec_add]
  exact mem_sup.mpr ⟨_,ha g a h,_,hb g b k,rfl⟩

theorem CompletelyReducible.add_image (h : CompletelyReducible s)
    (ha : StableSpace r U) (hb : StableSpace r V) (hd : Disjoint U V)
    (f : (κ → F) →ₗ[F] (ι → F)) (hf : ∀ g x, r g *ᵥ f x = f (s g *ᵥ x)) :
    ∃ W, StableSpace r W ∧ Disjoint U W ∧ V ≤ W ∧ ∀ x, f x ∈ U ⊔ W := by
  let A := (U ⊔ V).comap f
  have hu : ∀ g x, x ∈ A → s g *ᵥ x ∈ A := by
    intro g x hx
    change f (s g *ᵥ x) ∈ U ⊔ V
    rw [← hf]
    exact ha.sup hb _ _ hx
  obtain ⟨B,hc,hv⟩ := h _ hu
  have hw : StableSpace r (B.map f) := by
    intro g x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨_,hv g y hy,(hf _ y).symm⟩
  refine ⟨V ⊔ B.map f,hb.sup hw,?_,le_sup_left,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨b,hb',c,hw',rfl⟩ := mem_sup.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw'
    have hu' : y ∈ A := mem_sup.mpr ⟨_,hx,-b,V.neg_mem hb',by abel⟩
    have hy' := Submodule.disjoint_def.mp hc.disjoint y hu' hy
    rw [hy',map_zero,add_zero] at hx ⊢
    exact Submodule.disjoint_def.mp hd _ hx hb'
  intro x
  have hx : x ∈ A ⊔ B := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_sup.mp hx
  rw [map_add,← sup_assoc]
  exact mem_sup.mpr ⟨_,ha',_,mem_map.mpr ⟨_,hb',rfl⟩,rfl⟩

end BUFM.Isobaric

end
end


-- Positive.EquivariantProjector
section


/-! # Equivariant projection onto a stable matrix space -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

theorem CompletelyReducible.complement (h : CompletelyReducible r)
    (ha : Invariant r A) : ∃ B, Invariant r B ∧ IsCompl A B := by
  obtain ⟨B,hb,hd,hu⟩ := h.columns ha Finset.univ
  refine ⟨B,hb,hd,?_⟩
  apply codisjoint_iff.mpr
  apply eq_top_iff.mpr
  intro M _
  rw [← Isobaric.columns M]
  exact sum_mem fun i _ ↦ hu _ (Finset.mem_univ i) _

theorem CompletelyReducible.project (h : CompletelyReducible r) (ha : Invariant r A) :
    ∃ P : Module.End F (Matrix ι ι F), LinearMap.IsProj A P ∧
      ∀ g x, P (r g * x) = r g * P x := by
  obtain ⟨B,hb,hc⟩ := h.complement ha
  let P := A.subtype.comp (A.linearProjOfIsCompl B hc)
  have pl : ∀ x ∈ A, P x = x := fun x hx ↦ congrArg Subtype.val
    (linearProjOfIsCompl_apply_left hc ⟨x,hx⟩)
  have pr : ∀ x ∈ B, P x = 0 := fun x hx ↦ congrArg Subtype.val
    (linearProjOfIsCompl_apply_right hc ⟨x,hx⟩)
  refine ⟨P,⟨fun x ↦ (A.linearProjOfIsCompl B hc x).property,pl⟩,?_⟩
  intro g x
  have hx : x ∈ A ⊔ B := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a,h₁,b,h₂,rfl⟩ := mem_sup.mp hx
  rw [Matrix.mul_add,map_add,map_add,pl _ h₁,pr _ h₂,pl _ (ha g a h₁),pr _ (hb g b h₂),
    add_zero,add_zero]

end BUFM.Isobaric

end
end


-- Positive.TraceDetectsKernel
section


/-! # Transfer of the kernel by traces without choosing an isomorphism -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

variable [CharZero F]

theorem CompletelyReducible.test (h : CompletelyReducible r) (t : G)
    (ht : ∀ g, (r (g*t)).trace = (r g).trace) : r t = 1 := by
  let x := r t - 1
  let W := Submodule.span F (Set.range (fun g ↦ r g * x))
  have hw (g) : r g * x ∈ W := Submodule.subset_span ⟨g,rfl⟩
  have hx : x ∈ W := by simpa using hw 1
  have hi : Invariant r W := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,rfl⟩ := hy
      rw [← Matrix.mul_assoc,← map_mul]
      exact hw _
    | zero => rw [Matrix.mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact W.add_mem hy hz
    | smul a y _ hy => rw [Matrix.mul_smul]; exact W.smul_mem _ hy
  obtain ⟨P,hp,hc⟩ := h.project hi
  have he : x * P 1 = x := by
    have hu := hc t 1
    rw [Matrix.mul_one] at hu
    calc
      _ = P x := by
        unfold x
        rw [Matrix.sub_mul,Matrix.one_mul,map_sub,hu]
      _ = x := hp.map_id x hx
  have test : ∀ e ∈ W, e * P 1 = e ∧ e.trace = 0 := by
    intro e h₀
    induction h₀ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      constructor
      · rw [Matrix.mul_assoc,he]
      · change (r k * (r t - 1)).trace = 0
        rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,← map_mul,ht,sub_self]
    | zero => simp
    | add y z _ _ hy hz => rw [Matrix.add_mul,trace_add,hy.1,hz.1,hy.2,hz.2,add_zero]; exact ⟨rfl,rfl⟩
    | smul a y _ hy => rw [Matrix.smul_mul,trace_smul,hy.1,hy.2,smul_zero]; exact ⟨rfl,rfl⟩
  obtain ⟨he₁,he₂⟩ := test _ (hp.map_mem 1)
  rw [zero_projection _ he₁ he₂,Matrix.mul_zero] at he
  exact sub_eq_zero.mp he.symm

theorem CompletelyReducible.transfer (h : CompletelyReducible r)
    {s : G →* Matrix ι ι F} (htr : ∀ g, (r g).trace = (s g).trace)
    {t : G} (hs : s t = 1) : r t = 1 := by
  apply h.test
  intro g
  rw [htr,htr,map_mul,hs,Matrix.mul_one]

end BUFM.Isobaric

end
end


-- Positive.CosetDimension
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open BUFM.PositiveBG
open Matrix IsLocalRing Curves Primes NumberField
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O]
set_option maxHeartbeats 650000
namespace Transversal

omit [NumberField F] [Fact p.Prime] [Fintype J] [DecidableEq J] in
theorem distinct_overAny (T : Transversal e J)
    (hj : Function.Injective j) (hf : ∀ x, j (e x) = V.emb x) :
    Function.Injective (fun i ↦ (QuotientGroup.mk (j (T.rep i)) : GK F ⧸ V.emb.range)) := by
  intro i k he
  obtain ⟨x,hx⟩ := QuotientGroup.eq.mp he
  exact T.distinct ⟨x,hj (by rw [hf,map_mul,map_inv]; exact hx)⟩

omit [Fact p.Prime] [DecidableEq J] in
theorem index_leAny (T : Transversal e J)
    (hj : Function.Injective j) (hf : ∀ x, j (e x) = V.emb x) :
    Fintype.card J ≤ Module.finrank F U.K := by
  haveI := V.finite
  rw [← V.index,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ (T.distinct_overAny hj hf)

open PairedModel

omit [Fact p.Prime] [DecidableEq J] in
theorem sizeAny [Subsingleton O] (T : Transversal e J)
    (hj : Function.Injective j) (hf : ∀ x, j (e x) = V.emb x)
    (h : 2 * Module.finrank F U.K * n + 1 ≤ Nat.card (ResidueField U.D.D)) :
    Nat.card (Rows (J × Fin n) O) ≤ Nat.card (ResidueField U.D.D) := by
  have hc := Nat.mul_le_mul_right n (T.index_leAny hj hf)
  have ho : Fintype.card O ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  unfold Rows
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin]
  rw [mul_assoc] at h
  omega
end Transversal
end BUFM.Reduction

end
end


-- Positive.InductionCoordinates
section




set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
set_option maxHeartbeats 1100000
namespace InductionDomain
variable (D : InductionDomain V p) (P : IsolatingPrime U V)


abbrev JAny := D.A ⧸ D.e.range

def representativesAny : Transversal D.e D.JAny :=
  .ofQuotient D.faithful (Equiv.refl _)

instance finiteAny : Finite D.JAny := by
  haveI := V.finite
  exact Finite.of_injective _ (D.representativesAny.distinct_overAny (U := U)
    D.open_subgroup.injective D.compose)

noncomputable instance rowsAny : Fintype D.JAny := Fintype.ofFinite _
noncomputable instance decAny : DecidableEq D.JAny := Classical.decEq _

abbrev modelAny := P.model D.representativesAny
abbrev HAny := (epsilon F p).ker.comap D.j

theorem dualAny (hc : c * c = 1) :
    Nonempty (RichDual (D.modelAny P) D.HAny (D.conjugate c)) :=
  P.dual D.representativesAny D.open_subgroup.injective D.compose hc (D.conj c)

omit [DecidableEq O] in
theorem rankAny [Subsingleton O]
    (h : 2 * Module.finrank F U.K * n + 1 ≤ Nat.card (ResidueField U.D.D)) :
    Nat.card (Rows (D.JAny × Fin n) O) ≤ Nat.card (ResidueField U.D.D) :=
  D.representativesAny.sizeAny D.open_subgroup.injective D.compose h

omit [DecidableEq O] in
theorem lowerAny (O : Type u) [Fintype O] :
    2*n + Fintype.card O ≤ Fintype.card (Rows (D.JAny × Fin n) O) := by
  letI : Nonempty D.JAny := ⟨QuotientGroup.mk 1⟩
  have h := Nat.mul_le_mul_right n (show 1 ≤ Fintype.card D.JAny from Fintype.card_pos)
  unfold Rows
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem dyadic_fullAny (P : IsolatingPrime U V)
    (L : RichDual ((cyclotomic V p).modelAny P)
      (cyclotomic V p).HAny ((cyclotomic V p).conjugate c)) :
    ∀ i j, HalfAction.coarse ((cyclotomic V p).modelAny P) (cyclotomic V p).HAny i j :=
  P.single_orbit (cyclotomic V p).representativesAny (cyclotomic V p).compose same_range
    L.toRichHalf

end InductionDomain
end BUFM.Reduction

end
end


-- Positive.HodgeResidues
section


/-! # Least residues in the Hodge calculation -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable (u : (ZMod m)ˣ)

def digit (z : ZMod m) : ℤ := (u.val*z).val

theorem digit_inj : Function.Injective (digit u) := fun _ _ h ↦
  u.isUnit.mul_right_inj.mp (ZMod.val_injective m (Int.ofNat_inj.mp h))

theorem opposed {z : ZMod m} (hz : z ≠ 0) :
    digit u z + digit u (-z) = m := by
  haveI : NeZero (u.val*z) := ⟨u.isUnit.mul_right_eq_zero.not.mpr hz⟩
  unfold digit
  rw [mul_neg,ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt (u.val*z)
  omega

theorem residue_sum (t : ZMod m) :
    2 * (∑ z, digit u (z + t)) = (m:ℤ) * (m-1) := by
  have he : ∑ z, digit u (z+t) = ∑ z, digit u z :=
    Equiv.sum_comp (Equiv.addRight t) (digit u)
  have hn : ∑ z, digit u (-z) = ∑ z, digit u z :=
    Equiv.sum_comp (Equiv.neg (ZMod m)) (digit u)
  have ha (z : ZMod m) :
      digit u z + digit u (-z) = (m:ℤ) - if z = 0 then (m:ℤ) else 0 := by
    by_cases hz : z = 0
    · simp [hz,digit]
    rw [if_neg hz,sub_zero,opposed u hz]
  rw [he,two_mul,← hn]
  conv_lhs => lhs; rw [hn]
  rw [← sum_add_distrib]
  simp only [ha,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    Fintype.sum_ite_eq']
  ring

theorem digit_difference (a b : ZMod m) :
    digit u (a-b) = digit u a - digit u b +
      m * (if digit u a < digit u b then (1:ℤ) else 0) := by
  by_cases h : digit u a < digit u b
  · rw [if_pos h,mul_one]
    have hne : b - a ≠ 0 := sub_ne_zero.mpr fun he ↦ h.ne (congrArg (digit u) he.symm)
    have hh := opposed u hne
    rw [neg_sub] at hh
    have hlt : (u.val*a).val < (u.val*b).val := Int.ofNat_lt.mp h
    unfold digit at hh ⊢
    rw [mul_sub,ZMod.val_sub hlt.le] at hh
    omega
  rw [if_neg h,mul_zero,add_zero]
  have hle : (u.val*b).val ≤ (u.val*a).val := Int.ofNat_le.mp (le_of_not_gt h)
  unfold digit
  rw [mul_sub,ZMod.val_sub hle]
  omega

end BUFM.Dwork.Fermat

end
end


-- Positive.HodgeFormula
section


/-! # Hodge numbers of the surviving Fermat characters -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable (u : (ZMod m)ˣ)

def carry (s : ι → ZMod m) : ℤ := (∑ i, digit u (s i)) / m
def higher (s : ι → ZMod m) (i : ι) : Finset ι := univ.filter fun j ↦ digit u (s i) < digit u (s j)
def hodgeAt (s : ι → ZMod m) (i : ι) : ℤ :=
  (∑ x, digit u (exponentAt s x + s i)) / m - 1

theorem carry_exact (hs : ∑ i, s i = 0) :
    carry u s * m = ∑ i, digit u (s i) := by
  apply Int.ediv_mul_cancel
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [digit,Int.cast_sum,Int.cast_natCast,ZMod.natCast_zmod_val,← mul_sum,hs,mul_zero]

theorem carry_pair (hs : ∑ i, s i = 0) (hn : ∀ i, s i ≠ 0) :
    carry u s + carry (-u) s = Fintype.card ι := by
  apply mul_right_cancel₀ (show (m:ℤ) ≠ 0 from by exact_mod_cast NeZero.ne m)
  rw [add_mul,carry_exact u hs,carry_exact _ hs,← sum_add_distrib]
  have hh (i : ι) : digit (-u) (s i) = digit u (-s i) := by
    simp [digit]
  simp only [hh,fun i ↦ opposed u (hn i),sum_const,card_univ,nsmul_eq_mul]

theorem hodge_formula (hs : ∑ i, s i = 0) (h : Function.Injective s)
    (ho : Odd m) (i : ι) :
    hodgeAt u s i = ((m:ℤ)-3)/2 + carry u s - (higher u s i).card := by
  have ha := sum_slots h (fun z ↦ digit u (z + s i))
  have hh (b : ZMod m) : -b + s i = s i - b := by abel
  simp only [hh,digit_difference,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,
    sum_const,card_univ,nsmul_eq_mul,zero_add] at ha
  have hb := carry_exact u hs
  have hc := residue_sum u (s i)
  have he : ((m:ℤ)-3)/2*2 = m-3 := by obtain ⟨k,hk⟩ := ho; omega
  rw [hodgeAt,sub_eq_iff_eq_add]
  apply Int.ediv_eq_of_eq_mul_left (by exact_mod_cast NeZero.ne m)
  unfold higher
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination 2 * ha + hc - 2 * hb - (m:ℤ)*he

end BUFM.Dwork.Fermat

end
end


-- Positive.HodgeIndex
section


/-! # Consecutive labels via strict upper sets -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable (u : (ZMod m)ˣ)

omit [NeZero m] in
theorem higher_lt (s : ι → ZMod m) (i : ι) :
    (higher u s i).card < Fintype.card ι := by
  rw [← card_univ]
  apply card_lt_card ((ssubset_iff_of_subset (subset_univ _)).mpr ?_)
  exact ⟨i,mem_univ _,by simp [higher]⟩

omit [NeZero m] in
theorem strict_higher {i j : ι} (h : digit u (s i) < digit u (s j)) :
    (higher u s j).card < (higher u s i).card := by
  have hin : higher u s j ⊆ higher u s i := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,lt_trans h (mem_filter.mp hk).2⟩
  exact card_lt_card ((ssubset_iff_of_subset hin).mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [higher]⟩)

def numbering (h : Function.Injective s) : ι ≃ Fin (Fintype.card ι) :=
  Equiv.ofBijective (fun i ↦ ⟨(higher u s i).card,higher_lt u s i⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,(Fintype.card_fin _).symm⟩
    intro i j he
    have hh : (higher u s i).card = (higher u s j).card := congrArg Fin.val he
    rcases lt_trichotomy (digit u (s i)) (digit u (s j)) with ht|ht|ht
    · exact False.elim ((strict_higher u ht).ne hh.symm)
    · exact h (digit_inj u ht)
    exact False.elim ((strict_higher u ht).ne hh))

def lowerEnd (s : ι → ZMod m) : ℤ :=
  ((m:ℤ) - 3)/2 + carry u s - Fintype.card ι + 1

theorem full_interval (hs : ∑ i, s i = 0) (h : Function.Injective s)
    (ho : Odd m) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i, hodgeAt u s i = lowerEnd u s + (e i).val := by
  refine ⟨(numbering u h).trans (Fin.revPerm),fun i ↦ ?_⟩
  rw [hodge_formula u hs h ho,lowerEnd]
  change _ = _ + (↑(Fintype.card ι - ((higher u s i).card + 1)) : ℤ)
  have := higher_lt u s i
  omega

theorem conjugate_minima (hs : ∑ i, s i = 0) (hn : ∀ i, s i ≠ 0) (ho : Odd m) :
    lowerEnd u s + lowerEnd (-u) s = (m:ℤ) - Fintype.card ι - 1 := by
  have := carry_pair u hs hn
  obtain ⟨k,hk⟩ := ho
  unfold lowerEnd
  omega

end BUFM.Dwork.Fermat

end
end
