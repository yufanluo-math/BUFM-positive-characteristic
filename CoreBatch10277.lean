import CoreBatch00741
import CoreBatch10270
import CoreBatch10273
import CoreBatch00352
import CoreBatch10254
import CoreBatch00735
import CoreBatch00250
import CoreBatch00286
import CoreBatch10174
import CoreBatch00285
import CoreBatch00282
import CoreBatch00301


-- Positive.OddBoundary
section




/-! # The two inertia consequences of bad reduction of the odd-prime pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

open Polynomial

def OddBoundary (m ℓ : ℕ) (t : K) (T : GK K →* GL ι k) :=
  ∀ z : Frobenius K, 2 < Primes.below z.v → ¬ Primes.below z.v ∣ m →
    Primes.below z.v ≠ ℓ → Small z.v 1 t →
    ∃ g : inertia z.w, minpoly k (action (T g.val)) = (X - 1)^Fintype.card ι

omit [NumberField K] [Fact ℓ.Prime] in
theorem OddBoundary.further (h : OddBoundary m ℓ t T) (hm : 0 < m) :
    AtInfinity m ℓ t T :=
  fun z h₂ hq ↦ h z h₂ (fun hd ↦ not_le_of_gt hq (Nat.le_of_dvd hm hd))

omit [Fact p.Prime] [Fact ℓ.Prime] in
theorem OddBoundary.primary (h : OddBoundary m ℓ t T) (A : Arithmetic.{u})
    (hp : 2 < p) (hm : ¬ p ∣ m) (hl : p ≠ ℓ)
    (ht : ∀ v : Place K, Primes.below v = p → Small v 1 t) :
    BlocksOver p T := by
  intro v hv w hw
  obtain ⟨g,hg⟩ := A.fields.frobenius K v w hw
  let z : Frobenius K := ⟨v,w,g,hg⟩
  obtain ⟨u,hu⟩ := h z (hv ▸ hp) (hv ▸ hm) (hv ▸ hl) (ht v hv)
  exact ⟨u.val,u.property,minimum_block hu⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TheExactPolynomialOfInertiaAfterAChangeOfCoefficients
section



/-! # Preservation of the exact minimal polynomial at the boundary -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Matrix Module SingleBlock Polynomial SinglePlace Primes Completions
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
variable {ι E F : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Field F]

theorem minimum_of_block {A : GL ι E} (h : Block A) :
    minpoly E (action A) = (X - 1)^Fintype.card ι := by
  have hu : (action A - 1)^Fintype.card ι = 0 := by
    rw [← finrank_pi E]
    exact h.zero
  have hd : minpoly E (action A) ∣ (X - 1)^Fintype.card ι := by
    apply minpoly.dvd
    rw [map_pow,map_sub,aeval_X,map_one,hu]
  have hq : Prime (X - 1 : Polynomial E) := by simpa using prime_X_sub_C (1 : E)
  obtain ⟨i,hi,he⟩ := (dvd_prime_pow hq _).mp hd
  have hm : (X - 1 : Polynomial E).Monic := by simpa using monic_X_sub_C (1 : E)
  have hm' := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=E) (action A))
  have h₁ := eq_of_monic_of_associated hm' (hm.pow i) he
  rw [h₁]
  have hh : i = Fintype.card ι := by
    apply hi.eq_or_lt.resolve_right
    intro ht
    have hz := minpoly.aeval E (action A)
    rw [h₁,map_pow,map_sub,aeval_X,map_one] at hz
    apply h.lower i _ hz
    rwa [finrank_pi]
  rw [hh]

theorem transport_minimum (σ : E →+* F) (C : GL ι F) (M : GL ι E)
    (h : minpoly E (action M) = (X - 1)^Fintype.card ι) :
    minpoly F (action (C * GeneralLinearGroup.map σ M * C⁻¹)) =
      (X - 1)^Fintype.card ι := by
  apply minimum_of_block
  have hx : Long ((toLin' M.val)^1 - 1) := by
    rw [pow_one]
    exact minimum_block h
  have h' := Dwork.extend_single_block σ C hx
  rw [pow_one] at h'
  exact h'

end BUFM.PositiveBG.Specialization

end
end


-- Positive.WithoutCharacter
section


/-! # Change of prime with no Hecke twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {T : GK K →* GL ι k} {z : Frobenius K}

variable {Ω E : Type u} [Field Ω] [Field E] {i : k →+* Ω} {j : E →+* Ω}
    {N : Matrix ι ι Ω} {M : Module.End k (ι → k)}
    {M' : Module.End E (ι → E)}

variable {ℓ : ℕ} {R : GK K →* GL ι E}

open Ordinary OrderedFlag AtCoefficient CutAt Reduction.Avoidance
variable {π : ParameterData K ι Ω} {χ : Place K → Ω}
    {V : Curves.Valuation.{u} p} {b : FractionRing V.D →+* E}
    {W : GK K →* GL ι V.D} {μ : GK K →* V.Dˣ}

variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]

omit [NumberField K] [Fact p.Prime] in
theorem trivial_twist (W : GK K →* GL ι V.D) :
    twist W 1 = W := by
  ext g : 1
  apply Units.ext
  change (1 : V.D) • (W g).val = (W g).val
  exact one_smul _ _

theorem Auxiliary.untwisted [Nonempty ι] (A : Arithmetic.{u}) (h : Auxiliary π b j W)
    (a : AutomorphicAt π p j R) (hj : AdicMap b)
    (hr : ∀ n, IsLocallyConstant (modLevel W n)) :
    GoodTraces b W R ∧ Semisimple R.range ∧ Nonempty (Parameter R (epsilon K p).ker) := by
  have he : π.twisted 1 = π := by
    unfold ParameterData.twisted
    simp only [Pi.one_apply,one_mul]
  have h₁ : IntegralChar (1 : GK K →* V.Dˣ) :=
    fun n ↦ IsLocallyConstant.const (coeffMod V.D n 1)
  have h₂ : CharValues b j (1 : GK K →* V.Dˣ) 1 := by
    refine ⟨∅,Set.finite_empty,fun z _ ↦ ?_⟩
    simp
  simpa only [trivial_twist] using h.identify A (χ := 1) (R := R) (by rwa [he]) hj hr h₁ h₂

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OrdinaryTransfer
section


/-! # Ordinary and diagonal eigenvalues on the same irreducible factor -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

namespace OrdinaryPart
variable (C : OrdinaryPart D₀ q P₀ U₀ Ω₀ b')

def atIndex (k : X.t) (u : X.t × Fin (Fintype.card ι) → F) : ℕ → F
  | 0 => 1
  | j+1 => if h : j < Fintype.card ι then u (k,⟨j,h⟩) else 1

omit [Algebra O F] [DecidableEq X.WeightIndex] in
theorem index_eq (k : X.t) (u : X.t × Fin (Fintype.card ι) → F) (i : Fin (Fintype.card ι)) :
    atIndex k u (i.val+1) = u (k,i) := by rw [atIndex,dif_pos i.isLt]

theorem localize (hy : y ≠ 0) (h : C.Contains y) (hz : ∀ d, shift d y = z d • y)
    (hu : ∀ i, Eigen P₀ (U₀ i) y (u i)) :
    Nonempty (OrdinaryCompatibility D₀ z q u) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨b,hv⟩ := SummandFactor.some_nonzero hw hy
  letI := C.top
  letI := C.group
  letI := C.units
  refine ⟨{ natural := C.natural
            twisted := C.twisted
            ν := C.ν
            integral := C.integral
            sq := C.sq
            scale := C.scale
            ne := C.ne
            I := C.I
            P := C.P
            d := C.d
            D := C.D
            size := C.size
            compact := C.compact
            W := C.W
            r := C.r
            irr := C.irr
            v := C.localFactor.b b w
            nonzero := hv
            U := atIndex k u
            matches_eigenvalues := index_eq k u
            positive := ⟨fun g ↦ SummandFactor.fixed b hw (C.unipotent g),rfl,?_⟩
            δ := C.δ
            basis := ⟨C.units_value,C.units_onto,?_,?_⟩
            criterion := C.criterion
            geometric := C.geometric
            comparison := C.comparison }⟩
  · rintro (_|j) hj hl
    · exact False.elim (by omega)
    let i : Fin (Fintype.card ι) := ⟨j,hl⟩
    rw [show atIndex k u (j+1) = u (k,i) from index_eq k u i]
    exact SummandFactor.positive b hw (C.columns i) (hu _)
  · intro i x t he
    have hd : D₀.localDiamond b' i x = 1 := by
      change D₀.diamonds b' i (D₀.freeUnit x) = 1
      rw [← he,map_pow]
      exact BUFM.Patch.Coefficients.pow_group _
    apply SummandFactor.fixed b hw
    intro m
    refine (C.units_action i x m).trans ?_
    rw [hd,show ((1,1) : Factors X.WeightIndex Ω₀ p b') = 1 from rfl,one_smul]
  intro i l
  have hd := SummandFactor.diamond b hw _ (C.units_action i (D₀.u l)) hz
  rw [D₀.local_basis] at hd
  exact hd

end OrdinaryPart

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.BeforeOrdinary
section





/-! # Local hypotheses on a summand of the full automorphic representation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F]

open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

/-- The comparison is imposed on a whole summand, before any positive
eigenvalues or ordinary line have been chosen. -/
def BeforeOrdinary (A : Type u) (b' : ℕ) (B : Primes.Ground L p ρ) (χ : Z →* Oˣ)
    (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ) (D₁ : ∀ k, UnitScalars S₀ θ k)
    (η : Ω₀ →* Oˣ) (V₀ : Set (Place K)) :
    OnSpaces (Factors X.WeightIndex Ω₀ p b') A (X.t × Fin (Fintype.card ι)) F
      (cmGroup ρ →* Matrix ι ι F) :=
  fun {_} [_] P₀ U₀ s r ↦
    Nonempty (RealizedPacket L χ V₀ r) ∧
    (∀ k : X.t, ∃ c : OrdinaryPart (D₁ k) (r.comp (cmOld B k)) P₀ U₀ Ω₀ b',
      ∀ y ∈ s, c.Contains y) ∧
    OldSpace (Δ := Factors X.WeightIndex Ω₀ p b') X η r (fun k ↦ cmOld B k (X.away k).τ) P₀ s (MonoidHom.inr _ Ω₀)

variable {D₁ : ∀ k, UnitScalars S₀ θ k}

theorem BeforeOrdinary.reads :
    Reads (Δ := Factors X.WeightIndex Ω₀ p b') (fun {_} [_] ↦ BeforeOrdinary (F := F) A b' B₀ χ S₀ θ D₁ η V₀) (ColumnRow B₀ χ S₀ θ D₁ η V₀) := by
  intro Y _ P U s r y ψ u h hy hn hw he
  refine ⟨h.1,fun k ↦ ?_,h.2.2.spectrum hy hn hw⟩
  obtain ⟨c,hc⟩ := h.2.1 k
  exact c.localize hn (hc y hy) hw he

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiscreteBefore
section




/-! # The complete good comparison for the auxiliary level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]


open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

open Control.Cover
def DiscreteBefore (A : Type u) (b' : ℕ) (B : Primes.Ground L p ρ) (χ : Z →* Oˣ)
    (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ) (D₁ : ∀ k, UnitScalars S₀ θ k)
    (η : Ω₀ →* Oˣ) (V₀ : Set (Place K))
    (D : GoodLabels (GoodIndex ρ V₀) O) (R₀ : Representatives A (GoodIndex ρ V₀))
    (α : GoodIndex ρ V₀ → ℕ → F) :
    OnSpaces (Factors X.WeightIndex Ω₀ p b') A (X.t × Fin (Fintype.card ι)) F
      (cmGroup ρ →* Matrix ι ι F) :=
  fun {_} [_] P₀ U₀ s r ↦
    (∃ A₀ : DiscreteSource L χ V₀ r, ∀ i : GoodIndex ρ V₀,
      A₀.Split i.z i.g (algebraMap O F (D.u i).val) P₀ (R₀.good i) s ∧ α i = A₀.labelsAt i.z) ∧
    (∀ k : X.t, ∃ c : OrdinaryPart (D₁ k) (r.comp (cmOld B k)) P₀ U₀ Ω₀ b',
      ∀ y ∈ s, c.Contains y) ∧
    OldSpace (Δ := Factors X.WeightIndex Ω₀ p b') X η r (fun k ↦ cmOld B k (X.away k).τ) P₀ s (MonoidHom.inr _ Ω₀)

variable {D₁ : ∀ k, UnitScalars S₀ θ k} {R₀ : Representatives A (GoodIndex ρ V₀)}

omit [IsTopologicalRing F] in
theorem DiscreteBefore.action [CharZero F] {D : GoodLabels (GoodIndex ρ V₀) O} :
    ActsAtGood R₀ (DiscreteBefore (F := F) A b' B₀ χ S₀ θ D₁ η V₀ D R₀) := by
  intro Y _ P U s r α h i j x hx
  obtain ⟨⟨A₀,ha⟩,_⟩ := h
  rw [(ha i).2]
  exact (ha i).1.eigen j hx


theorem DiscreteBefore.supplies [NumberField K] [T2Space F] [Nonempty ι]
    (hv : V₀.Finite) (C : Chebotarev K)
    {D : GoodLabels (GoodIndex ρ V₀) O} (hd : ∀ i, D.q i = Primes.norm i.z.v) :
    Supplies D GoodIndex.g
      (DiscreteBefore (F := F) A b' B₀ χ S₀ θ D₁ η V₀ D R₀)
      (fun {_} [_] ↦ BeforeOrdinary (F := F) A b' B₀ χ S₀ θ D₁ η V₀) := by
  intro Y _ P U s r α h
  obtain ⟨⟨A₀,ha⟩,h⟩ := h
  refine ⟨⟨A₀.packet hv,h⟩,fun i ↦ ?_⟩
  rw [hd,(ha i).2]
  exact A₀.parameter hv B₀ C i.outside i.lift (ha i).1.spherical


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CountsAtBase
section



/-! # Restriction of the projected Lefschetz calculation to a larger field -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

open SinglePlace OrderedFlag
variable {ι E E' Ω : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Field E'] [Field Ω]
    [CharZero E'] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} {V' : Curves.Valuation.{u} ℓ}
    {c : FractionRing V.D →+* E} {c' : FractionRing V'.D →+* E'}
    {j : E →+* Ω} {i : E' →+* Ω} {r : GK K →* GL ι V.D} {s : GK K →* GL ι V'.D}

def Counts (c : FractionRing V.D →+* E) (j : E →+* Ω)
    (c' : FractionRing V'.D →+* E') (i : E' →+* Ω)
    (r : GK K →* GL ι V.D) (s : GK K →* GL ι V'.D) :=
  AllPowers r s (fun q g h ↦ CommonCounts j i q
    ((c.comp (inc V)).mapMatrix g.val) ((c'.comp (inc V')).mapMatrix h.val))

omit [CharZero E'] [Fact p.Prime] [Fact ℓ.Prime] in
theorem Counts.extend (h : Counts c j c' i r s) (Y : FieldView K B) :
    FibreCounts c j i (r.comp Y.emb) (scalarExtension c' (s.comp Y.emb)) :=
  AllPowers.over h Y

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.BothLefschetzFormulas
section




/-! # Comparisons at every residue degree for the two projectors -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

open SinglePlace OrderedFlag
variable {ι E E' Ω : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Field E'] [Field Ω]
    [CharZero E'] {m p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} {V' : Curves.Valuation.{u} ℓ}
    {c : FractionRing V.D →+* E} {c' : FractionRing V'.D →+* E'}
    {j : E →+* Ω} {i : E' →+* Ω} {r : GK K →* GL ι V.D} {s : GK K →* GL ι V'.D}


open SinglePlace.Middle
def RealPlaces (m : ℕ) (c : FractionRing V.D →+* E) (j : E →+* Ω)
    (c' : FractionRing V'.D →+* E') (i : E' →+* Ω)
    (r : GK K →* GL ι V.D) (s : GK K →* GL ι V'.D) :=
  AllPowers r s (fun q g h ↦ RealCount m j i q
    ((c.comp (inc V)).mapMatrix g.val) ((c'.comp (inc V')).mapMatrix h.val))

omit [Fact p.Prime] [Fact ℓ.Prime] [NumberField K] in
theorem RealPlaces.counts (h : RealPlaces m c j c' i r s) : Counts c j c' i r s := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  obtain ⟨hr,hs,hq⟩ := he z hz
  exact ⟨hr,hs,fun n hn ↦ (hq n hn).common⟩

def SinglePlaces (m : ℕ) (c : FractionRing V.D →+* E) (j : E →+* Ω)
    (c' : FractionRing V'.D →+* E') (i : E' →+* Ω)
    (r : GK K →* GL ι V.D) (s : GK K →* GL ι V'.D) :=
  AllPowers r s (fun q g h ↦ SingleCount m j i q
    ((c.comp (inc V)).mapMatrix g.val) ((c'.comp (inc V')).mapMatrix h.val))

omit [Fact p.Prime] [Fact ℓ.Prime] [NumberField K] in
theorem SinglePlaces.counts (h : SinglePlaces m c j c' i r s) : Counts c j c' i r s := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  obtain ⟨hr,hs,hq⟩ := he z hz
  exact ⟨hr,hs,fun n hn ↦ (hq n hn).common⟩

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.CharacterAverageMatrix
section



/-! # An individual character idempotent on the middle cohomology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

open Control.Adeles.Pieces
variable [DecidableEq V] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
    {x : V → E} {u : Eˣ} {a : α → ℕ}

def linear (ρ : α →* Matrix V V E) : α →* Module.End E (V → E) where
  toFun g := Matrix.toLin' (ρ g)
  map_one' := by
    rw [map_one,Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    rw [map_mul,Matrix.toLin'_mul]
    rfl

def cut (ρ : α →* Matrix V V E) (χ : α →* Eˣ) :=
  ∑ g, (Diamond.value χ g⁻¹ / Fintype.card α) • ρ g

theorem cut_linear (ρ : α →* Matrix V V E) (χ : α →* Eˣ) :
    Matrix.toLin' (cut ρ χ) = Diamond.projector (linear ρ) χ := by
  rw [cut,map_sum,Diamond.projector,Diamond.average,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul,smul_smul,div_eq_inv_mul]
  rfl

theorem cut_applied (ρ : α →* Matrix V V E) (χ : α →* Eˣ) (x : V → E) :
    cut ρ χ *ᵥ x = Diamond.projector (linear ρ) χ x :=
  DFunLike.congr_fun (cut_linear ρ χ) x

theorem cut_fixed [CharZero E] (hx : x ∈ Diamond.weight (linear ρ) χ) :
    cut ρ χ *ᵥ x = x := by
  rw [cut_applied,Diamond.fixed hx]

theorem cut_image (ρ : α →* Matrix V V E) (χ : α →* Eˣ) (x : V → E) :
    cut ρ χ *ᵥ x ∈ Diamond.weight (linear ρ) χ := by
  rw [cut_applied]
  exact Diamond.projects _ _ _

theorem cut_square [CharZero E] (ρ : α →* Matrix V V E) (χ : α →* Eˣ) :
    cut ρ χ * cut ρ χ = cut ρ χ := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  exact cut_fixed (cut_image _ _ _)

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReversalEigenlines
section


/-! # An involution interchanging the two character spaces -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

open Control.Adeles.Pieces
variable [DecidableEq V] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
    {x : V → E} {u : Eˣ} {a : α → ℕ}

structure Reversal (ρ : α →* Matrix V V E) (χ : α →* Eˣ) where
  J : Matrix V V E
  square : J * J = 1
  flip : ∀ g, ∃ h, ρ g * J = J * ρ h ∧ χ h = χ g⁻¹
  distinct : χ ≠ χ⁻¹

namespace Reversal
variable (R : Reversal ρ χ)

omit [Fintype α] in
theorem reverse_mem (hx : x ∈ Diamond.weight (linear ρ) χ) :
    R.J *ᵥ x ∈ Diamond.weight (linear ρ) χ⁻¹ := by
  intro g
  obtain ⟨h,he,ht⟩ := R.flip g
  change ρ g *ᵥ (R.J *ᵥ x) = (χ⁻¹ g).val • R.J *ᵥ x
  have h₀ : ρ h *ᵥ x = (χ h).val • x := hx h
  rw [mulVec_mulVec,he,← mulVec_mulVec,h₀,ht,map_inv,MonoidHom.inv_apply,mulVec_smul]

omit [Fintype α] in
theorem forward_mem (hx : x ∈ Diamond.weight (linear ρ) χ⁻¹) :
    R.J *ᵥ x ∈ Diamond.weight (linear ρ) χ := by
  intro g
  obtain ⟨h,he,ht⟩ := R.flip g
  change ρ g *ᵥ (R.J *ᵥ x) = (χ g).val • R.J *ᵥ x
  have h₀ : ρ h *ᵥ x = (χ⁻¹ h).val • x := hx h
  rw [mulVec_mulVec,he,← mulVec_mulVec,h₀,MonoidHom.inv_apply,ht,map_inv,inv_inv,mulVec_smul]

def fixed (x : V → E) := ∃ y ∈ Diamond.weight (linear ρ) χ, x = y + R.J *ᵥ y

def idempotent := (2:E)⁻¹ • ((1 + R.J) * (cut ρ χ + cut ρ χ⁻¹))

theorem applied (x : V → E) :
    R.idempotent *ᵥ x =
      (2:E)⁻¹ • ((cut ρ χ *ᵥ x + cut ρ χ⁻¹ *ᵥ x) +
        R.J *ᵥ (cut ρ χ *ᵥ x + cut ρ χ⁻¹ *ᵥ x)) := by
  rw [idempotent,smul_mulVec_assoc,← mulVec_mulVec,add_mulVec,
    one_mulVec,add_mulVec]

end Reversal

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReversalProjection
section


/-! # The reversal projector and its exact image -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

open Control.Adeles.Pieces
variable [DecidableEq V] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
    {x : V → E} {u : Eˣ} {a : α → ℕ}

namespace Reversal
variable (R : Reversal ρ χ)

theorem image (x : V → E) : R.fixed (R.idempotent *ᵥ x) := by
  refine ⟨(2:E)⁻¹ • (cut ρ χ *ᵥ x + R.J *ᵥ (cut ρ χ⁻¹ *ᵥ x)),
    (Diamond.weight (linear ρ) χ).smul_mem _ ((Diamond.weight _ _).add_mem
      (cut_image _ _ _) (R.forward_mem (cut_image _ _ _))),?_⟩
  rw [R.applied,mulVec_smul,mulVec_add,mulVec_add,mulVec_mulVec _ R.J R.J,R.square,
    one_mulVec,← smul_add]
  congr 1
  abel

theorem fixed_point [CharZero E] (h : R.fixed x) :
    R.idempotent *ᵥ x = x := by
  obtain ⟨y,hy,rfl⟩ := h
  have hz := R.reverse_mem hy
  have h₁ : cut ρ χ *ᵥ (y + R.J *ᵥ y) = y := by
    rw [mulVec_add,cut_fixed hy,cut_applied,Diamond.vanishes R.distinct.symm hz,add_zero]
  have h₂ : cut ρ χ⁻¹ *ᵥ (y + R.J *ᵥ y) = R.J *ᵥ y := by
    rw [mulVec_add,cut_fixed hz,cut_applied,Diamond.vanishes R.distinct hy,zero_add]
  rw [R.applied,h₁,h₂,mulVec_add,mulVec_mulVec,R.square,one_mulVec,
    add_comm (R.J *ᵥ y) y,← two_smul E,inv_smul_smul₀ (by norm_num : (2:E) ≠ 0)]

theorem idem [CharZero E] : R.idempotent * R.idempotent = R.idempotent := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  exact R.fixed_point (R.image _)

end Reversal

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReversalCharacterSum
section


/-! # The two character sums and the averaging factor for reversal -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

open Control.Adeles.Pieces
variable [DecidableEq V] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
    {x : V → E} {u : Eˣ} {a : α → ℕ}

theorem single_sum (h : ∀ g, χ g⁻¹ = u ^ a g) (ρ : α →* Matrix V V E) :
    (∑ g, singleWeight u a g • ρ g) = cut ρ χ := by
  apply Finset.sum_congr rfl
  intro g _
  change (u.val ^ a g / (Fintype.card α:E)) • ρ g =
    ((χ g⁻¹).val / (Fintype.card α:E)) • ρ g
  rw [h,Units.val_pow_eq_pow_val]

namespace Reversal
variable (R : Reversal ρ χ)

def automorphism (g : Bool × α) := if g.1 then ρ g.2 else R.J * ρ g.2

theorem real_sum (h : ∀ g, χ g⁻¹ = u ^ a g) :
    (∑ g, realWeight u a g • R.automorphism g) = R.idempotent := by
  have h₀ (b : Bool) : (∑ g, realWeight u a (b,g) • ρ g) =
      (2:E)⁻¹ • (cut ρ χ + cut ρ χ⁻¹) := by
    rw [cut,cut,← Finset.sum_add_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun g _ ↦ ?_)
    rw [← add_smul,smul_smul]
    congr 1
    change symmetric u (a g) / (2 * (Fintype.card α:E)) =
      (2:E)⁻¹ * ((χ g⁻¹).val / Fintype.card α + (χ⁻¹ g⁻¹).val / Fintype.card α)
    rw [MonoidHom.inv_apply,h,symmetric,← add_div,div_eq_inv_mul,
      div_eq_inv_mul,_root_.mul_inv_rev,mul_comm _ (2:E)⁻¹,mul_assoc]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [automorphism,if_true,Bool.false_eq_true,if_false]
  simp_rw [← Matrix.mul_smul]
  rw [← Finset.mul_sum,h₀,h₀,Matrix.mul_smul,← smul_add,
    idempotent,add_mul,one_mul]

end Reversal

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SingleMiddleAction
section


/-! # Lefschetz input on a single character space -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

open Control.Adeles.Pieces
variable [DecidableEq V] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
    {x : V → E} {u : Eˣ} {a : α → ℕ}

variable [LinearOrder ι] {S : Matrix ι ι E}
    {m q : ℕ}

/-- The single character space with pullback action, in arbitrary
coordinates on the full middle cohomology. -/
structure SingleAction (S : Matrix ι ι E) (u : Eˣ)
    (a : α → ℕ) (n : α → ℕ) (m q : ℕ) where
  V : Type u
  [fin : Fintype V]
  [dec : DecidableEq V]
  ρ : α →* Matrix V V E
  χ : α →* Eˣ
  exponent : ∀ g, χ g⁻¹ = u ^ a g
  Φ : Matrix V V E
  lefschetz : ∀ g, (n g : E) =
    ∑ i ∈ Finset.range (m-2+1), (q:E)^i - Matrix.trace (ρ g * Φ)
  j : Matrix V ι E
  faithful : Function.Injective j.mulVec
  character : ∀ x, x ∈ Diamond.weight (linear ρ) χ ↔ ∃ v, j *ᵥ v = x
  action : j * S = Φ * j

attribute [instance] SingleAction.fin SingleAction.dec

def SingleAction.fibre [CharZero E] {n : α → ℕ} (C : SingleAction S u a n m q) :
    Fibre S n (singleWeight u a) 1 (m-2) q := by
  refine ⟨C.V,C.Φ,C.ρ,C.lefschetz,C.j,C.faithful,?_,?_,by rw [one_smul,C.action]⟩
  · rw [single_sum C.exponent]
    exact cut_square _ _
  intro x
  rw [single_sum C.exponent,← C.character]
  exact ⟨fun h ↦ h ▸ cut_image C.ρ C.χ x,cut_fixed⟩

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReindexIntegralProjector
section



/-! # Scalar extension and relabelling of a character summand -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open PositiveBG.SinglePlace.Middle Control.Adeles.Pieces
variable {E α : Type u} [Field E] [CommGroup α] [Fintype α]
    (b : α ≃* H) (f : O →+* E)

def scalarAction (a : H →* Matrix V V O) : α →* Matrix V V E :=
  f.mapMatrix.toMonoidHom.comp (a.comp b.toMonoidHom)

def scalarWeight (χ : H →* Oˣ) : α →* Eˣ :=
  (Units.map f.toMonoidHom).comp (χ.comp b.toMonoidHom)

theorem change_projector (a : H →* Matrix V V O) (χ : H →* Oˣ)
    (hc : c * (Fintype.card H : O) = 1) :
    cut (scalarAction b f a) (scalarWeight b f χ) = f.mapMatrix (part a χ c) := by
  have hm : f c * (Fintype.card α : E) = 1 := by
    rw [Fintype.card_congr b.toEquiv,← map_natCast f,← map_mul,hc,map_one]
  have he : f c = (Fintype.card α : E)⁻¹ := eq_inv_of_mul_eq_one_left hm
  rw [cut,part,Finset.smul_sum,map_sum]
  refine Fintype.sum_equiv b.toEquiv _ _ (fun x ↦ ?_)
  change (f (χ (b x⁻¹)).val / (Fintype.card α : E)) • f.mapMatrix (a (b x)) =
    f.mapMatrix (c • (χ ((b x)⁻¹)).val • a (b x))
  rw [map_inv b,div_eq_inv_mul,← he]
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.smul_apply,smul_eq_mul,map_apply,map_mul,mul_assoc]

theorem image_after_scalars [CharZero E]
    (F : Frame (part a χ c) ι) (hc : c * (Fintype.card H : O) = 1)
    (x : V → E) :
    x ∈ Diamond.weight (linear (scalarAction b f a)) (scalarWeight b f χ) ↔
      ∃ y, F.U.map f *ᵥ y = x := by
  have he : cut (scalarAction b f a) (scalarWeight b f χ) = F.U.map f * F.L.map f := by
    rw [change_projector b f a χ hc,← Matrix.map_mul,F.ul]
    rfl
  constructor
  · intro h
    refine ⟨F.L.map f *ᵥ x,?_⟩
    rw [Matrix.mulVec_mulVec,← he]
    exact cut_fixed h
  rintro ⟨y,rfl⟩
  have hi := cut_image (scalarAction b f a) (scalarWeight b f χ) (F.U.map f *ᵥ y)
  rw [he,mulVec_mulVec,Matrix.mul_assoc,← Matrix.map_mul,F.lu,show (1 : Matrix ι ι O).map f =
    (1 : Matrix ι ι E) from f.mapMatrix.map_one,Matrix.mul_one] at hi
  exact hi

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.SharedDiagonalLabels
section



/-! # One common finite diagonal group for the two coefficient primes -/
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

variable {B : Type u} [Field B] {ζ : B} (hz : IsPrimitiveRoot ζ m)
    (hx : IsPrimitiveRoot ξ m)

def matchRoots (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) : rootsOfUnity m B ≃* rootsOfUnity m O := by
  apply MulEquiv.ofBijective (liftRoot hz hx)
  rw [Fintype.bijective_iff_injective_and_card,hz.card_rootsOfUnity,hx.card_rootsOfUnity']
  refine ⟨fun x y h ↦ ?_,rfl⟩
  have he := IsFractionRing.injective O (FractionRing O)
  apply Orientation.injective hz (fraction_root _ he hx)
  rw [← mapped hz hx he,← mapped hz hx he]
  exact congrArg (fun z : rootsOfUnity m O ↦ algebraMap O (FractionRing O) z.val.val) h

def matchGroup (s : ι → ZMod m) (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) :
    symmetry s B ≃* symmetry s O where
  toFun z := ⟨matchRoots hz hx ∘ z.val,by
    change ∏ i, matchRoots hz hx (z.val i) = 1
    rw [← map_prod,show ∏ i, z.val i = 1 from z.property,map_one]⟩
  invFun z := ⟨(matchRoots hz hx).symm ∘ z.val,by
    change ∏ i, (matchRoots hz hx).symm (z.val i) = 1
    rw [← map_prod,show ∏ i, z.val i = 1 from z.property,map_one]⟩
  left_inv z := Subtype.ext (funext fun i ↦ (matchRoots hz hx).symm_apply_apply (z.val i))
  right_inv z := Subtype.ext (funext fun i ↦ (matchRoots hz hx).apply_symm_apply (z.val i))
  map_mul' x y := Subtype.ext (funext fun i ↦ map_mul (matchRoots hz hx) _ _)

def inverseWeight (s : ι → ZMod m) (z : symmetry s B) : rootsOfUnity m B :=
  ∏ i, ((z⁻¹).val i) ^ (exponentAt s i).val

def power (s : ι → ZMod m) (hz : IsPrimitiveRoot ζ m) (z : symmetry s B) :=
  Orientation.index hz (inverseWeight s z)

theorem power_evaluation (s : ι → ZMod m) (f : O →+* E) (z : symmetry s B) :
    scalarWeight (matchGroup s hz hx) f (select s O) z⁻¹ =
      (Units.map f.toMonoidHom ξ) ^ power s hz z := by
  have he : select s O (matchGroup s hz hx z⁻¹) = (matchRoots hz hx (inverseWeight s z)).val := by
    rw [inverseWeight,map_prod]
    change _ = (rootsOfUnity m O).subtype _
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_pow,map_pow]
    rfl
  change Units.map f.toMonoidHom (select s O (matchGroup s hz hx z⁻¹)) = _
  rw [he,← map_pow]
  rfl

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end
