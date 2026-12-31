import CoreBatch00128
import CoreBatch00190
import CoreBatch10156
import CoreBatch00195
import CoreBatch00252
import CoreBatch00260
import BUFM.ContinuousEigenvalues
import CoreBatch00283
import CoreBatch00300
import CoreBatch00388
import BUFM.AbsoluteCM
import CoreBatch00391


-- Positive.SatakeAgreement
section




/-! # Agreement of kernels at a dense set of good split places -/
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
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F]
    {s' : cmGroup ρ →* Matrix ι ι F} {V₀ : Set (Place K)}

def CommonParameters (V₀ : Set (Place K)) (r s' : cmGroup ρ →* Matrix ι ι F) :=
  ∀ z : Frobenius K, z.v ∉ V₀ → ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    ∃ (α : ℕ → F) (u : Fˣ), Spherical.Parameter (Primes.norm z.v) (r g) α u.val ∧
      Spherical.Parameter (Primes.norm z.v) (s' g) α u.val

variable [T2Space F] [CharZero F] [CharZero K] [Nonempty ι]

theorem good_kernel (B : Primes.Ground L p ρ) (C : Chebotarev K) (hv : V₀.Finite)
    (cr : CompletelyReducible r) (hr : Continuous r) (hs : Continuous s')
    (hc : CommonParameters V₀ r s') {t : cmGroup ρ} (ht : s' t = 1) : r t = 1 := by
  apply cr.transfer (s := s') _ ht
  apply congrFun
  refine Continuous.ext_on (B.dense_cm C hv) hr.matrix_trace hs.matrix_trace ?_
  rintro g ⟨z,hz,he⟩
  obtain ⟨α,u,h₁,h₂⟩ := hc z hz g he
  exact (h₁.first u.ne_zero).trans (h₂.first u.ne_zero).symm

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AvoidCorrection
section


/-! # Avoiding one prime at a time in the correcting Hecke characters -/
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
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F]
    {s' : cmGroup ρ →* Matrix ι ι F} {V₀ : Set (Place K)}

structure CuspidalFactors (L : Catalogue S T) (ε ξ : GK K →* Fˣ)
    (r : cmGroup ρ →* Matrix ι ι F) extends Spectrum (cmConj L ρ) (CMChar ρ ε) (CMChar ρ ξ) r where
  cuspidal : ∀ i, Continuous (s i)
  character : ∀ i, Continuous (values (ψ i))

variable {D : CuspidalFactors L ε ξ r}

theorem CuspidalFactors.continuous (D : CuspidalFactors L ε ξ r)
    (he : Continuous (values ε)) (hx : Continuous (values ξ)) : Continuous r :=
  D.toSpectrum.continuous (he.comp continuous_subtype_val)
    (hx.comp continuous_subtype_val) D.cuspidal D.character

def AvoidCorrection (L : Catalogue S T) (ε ξ : GK K →* Fˣ)
    (V₀ : Set (Place K)) (r : cmGroup ρ →* Matrix ι ι F) :=
  ∀ v ∉ V₀, ∃ (r' : cmGroup ρ →* Matrix ι ι F)
      (D' : CuspidalFactors L ε ξ r') (A : Set (Place K)),
    A.Finite ∧ CommonParameters A r r' ∧
    ∀ w, Above w v → ∀ g : cmGroup ρ, InertiaAt w g.val →
      ∀ i, D'.s i g = 1 ∧ D'.ψ i g = 1

variable [T2Space F] [CharZero F] [CharZero K] [Nonempty ι]

theorem AvoidCorrection.unramified (B : Primes.Ground L p ρ) (C : Chebotarev K)
    (he : Continuous (values ε)) (hx : Continuous (values ξ))
    (hu : ∀ v ∉ V₀, Unramified ε v ∧ Unramified ξ v)
    (cr : CompletelyReducible r) (D : CuspidalFactors L ε ξ r)
    (ha : AvoidCorrection L ε ξ V₀ r) :
    CMUnramified V₀ r := by
  intro v hv w hw g hg
  obtain ⟨s₀,D',A,hA,hc,h⟩ := ha v hv
  have hm := h w hw g hg
  exact good_kernel B C hA cr (D.continuous he hx) (D'.continuous he hx) hc
    (D'.toSpectrum.trivial_at g ((hu v hv).1 w hw g.val hg) ((hu v hv).2 w hw g.val hg)
      (fun i ↦ (hm i).1) (fun i ↦ (hm i).2))

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RealizedPacket
section



/-! # Global packet constructed from corrected cuspidal constituents -/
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

structure RealizedPacket (L : Catalogue S T) (χ : Z →* Oˣ) (V₀ : Set (Place K))
    (r : cmGroup ρ →* Matrix ι ι F) where
  ε : GK K →* Fˣ
  ξ : GK K →* Fˣ
  he : Continuous (values ε)
  hx : Continuous (values ξ)
  hu : ∀ v ∉ V₀, Unramified ε v ∧ Unramified ξ v
  ht : Twisting ρ χ ε ξ
  blocks : CuspidalFactors L ε ξ r
  simple : ∀ i, CompletelyReducible (blocks.s i)
  choices : AvoidCorrection L ε ξ V₀ r

variable (A₀ : RealizedPacket L χ V₀ r)

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]
include A₀

theorem RealizedPacket.continuous : ∀ i j, Continuous fun g ↦ r g i j :=
  (A₀.blocks.continuous A₀.he A₀.hx).matrix_elem

omit [IsTopologicalRing F] in
theorem RealizedPacket.polar : Form (cmConj L ρ) (CMFactor ρ χ) r :=
  CM_sign A₀.ht A₀.blocks.toSpectrum

theorem RealizedPacket.unramified [T2Space F] [CharZero F] [CharZero K] [Nonempty ι]
    (B : Primes.Ground L p ρ) (C : Chebotarev K) : CMUnramified V₀ r :=
  A₀.choices.unramified B C A₀.he A₀.hx A₀.hu
    (A₀.blocks.toSpectrum.semisimple A₀.simple) A₀.blocks

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiscretePlaces
section




/-! # Local cuspidal data before and after the parity correction -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Split cuspidal parameters and the place of the chosen uniformizer
in the finite ideles. -/
structure DiscretePlaces (ρ : GK K →* Point d ν) (V₀ : Set (Place K)) (ε : GK K →* Fˣ) where
  D : AngularData K
  ranks : Ranks ι
  comparison : ℂ →+* F
  uniformizer : Frobenius K → D.I
  w : Frobenius K → Fˣ
  rootsAt : Frobenius K → ∀ i, Fin (ranks.a i) → F
  square : ∀ z, (w z).val^2 = (Primes.norm z.v : F)
  reciprocal : ∀ z : Frobenius K, z.v ∉ V₀ → ε z.φ⁻¹ = ((w z)^2)⁻¹

namespace DiscretePlaces
variable (A₀ : DiscretePlaces ρ V₀ ε)

def roots (z : Frobenius K) := orderedRoots A₀.ranks.e (A₀.w z) (A₀.rootsAt z)

def valuesAt (z : Frobenius K) := sphericalValues (A₀.w z) (A₀.roots z)

def twist (f : A₀.D.Choice q) (i : A₀.ranks.A) (z : Frobenius K) : Fˣ :=
  if 2 ∣ twiceShift (A₀.ranks.a i) (A₀.ranks.b i) (Fintype.card ι) then 1
  else Units.map A₀.comparison.toMonoidHom (f.f (A₀.uniformizer z))

abbrev Piece (L : Catalogue S T) (i : A₀.ranks.A) :=
  Isobaric.Pair (cmConj L ρ) (CMChar ρ ε) (A₀.ranks.a i) (A₀.ranks.b i) (Fintype.card ι)

structure MatchesAt (f : A₀.D.Choice q) {i : A₀.ranks.A} (P : A₀.Piece L i) : Prop where
  cuspidal : ∀ z : Frobenius K, z.v ∉ V₀ → z.v ∉ AngularData.bad K q →
    ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    (P.s g).charpoly = (((A₀.w z)^(A₀.ranks.a i-1)*A₀.twist f i z).val •
      diagonal (A₀.rootsAt z i)).charpoly
  algebraic : ∀ z : Frobenius K, z.v ∉ V₀ → z.v ∉ AngularData.bad K q →
    ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    P.ψ g = correcting (A₀.ranks.a i) (A₀.ranks.b i) (Fintype.card ι)
      (A₀.w z) (A₀.twist f i z)
  inertia : ∀ v ∉ V₀, v ∉ AngularData.bad K q →
    ∀ w, Above w v → ∀ g : cmGroup ρ, InertiaAt w g.val → P.s g = 1 ∧ P.ψ g = 1

def CuspidalInputs (L : Catalogue S T) : Prop :=
  ∀ q, q.Prime → ∀ f : A₀.D.Choice q, ∀ i : A₀.ranks.A,
    ∃ P : A₀.Piece L i, A₀.MatchesAt f P

end DiscretePlaces


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.GaloisChoice
section


/-! # Simultaneous choice of the corrected cuspidal realizations -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

namespace DiscretePlaces
variable {A₀ : DiscretePlaces ρ V₀ ε}

structure System (A₀ : DiscretePlaces ρ V₀ ε) (L : Catalogue S T) where
  q : ℕ
  f : A₀.D.Choice q
  piece : ∀ i, A₀.Piece L i
  compatible : ∀ i, A₀.MatchesAt f (piece i)

omit [IsTopologicalRing F] in
theorem CuspidalInputs.avoid (h : A₀.CuspidalInputs L)
    {B : Set (Place K)} (hb : B.Finite) :
    ∃ P : System A₀ L, Disjoint B (AngularData.bad K P.q) := by
  obtain ⟨q,hq,⟨f⟩,hd⟩ := A₀.D.avoid_any hb
  choose P hP using h q hq f
  exact ⟨⟨q,f,P,hP⟩,hd⟩

namespace System
variable (P : System A₀ L) (ξ : GK K →* Fˣ) (B : GL ι F)

def rep := A₀.ranks.packet P.piece (CMChar ρ ξ) B

def factors : CuspidalFactors L ε ξ (P.rep ξ B) where
  toSpectrum := A₀.ranks.realize P.piece (CMChar ρ ξ) B
  cuspidal i := (P.piece i).cusp
  character i := (P.piece i).character

omit [IsTopologicalRing F] in
theorem splits [Nonempty ι] (z : Frobenius K) (hz : z.v ∉ V₀)
    (he : z.v ∉ AngularData.bad K P.q) (g : cmGroup ρ) (hg : z.φ⁻¹ = g.val) :
    Parameter (Primes.norm z.v) (P.rep ξ B g) (A₀.valuesAt z) (ξ g.val).val := by
  have hi : CMChar ρ ε g = ((A₀.w z)^2)⁻¹ := by
    change ε g.val = _
    rw [← hg,A₀.reciprocal z hz]
  exact has_parameter (l:=A₀.ranks.b) (e:=A₀.ranks.e) (s:=fun i ↦ (P.piece i).s)
    (ψ:=fun i ↦ (P.piece i).ψ) (U:=B) (ξ:=CMChar ρ ξ)
    (x:=A₀.rootsAt z) A₀.ranks.positive Fintype.card_pos hi (A₀.square z)
    (fun i ↦ ⟨_,(P.compatible i).cuspidal z hz he g hg,
      (P.compatible i).algebraic z hz he g hg⟩) (fun _ _ _ ↦ rfl) rfl

end System

end DiscretePlaces


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.InvariantPolynomials
section



/-! # Independence of every characteristic coefficient from the angular correction -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

namespace DiscretePlaces
variable {A₀ : DiscretePlaces ρ V₀ ε}

namespace System
variable (P Q : System A₀ L) (ξ : GK K →* Fˣ) (U V : GL ι F)
    [NumberField K] [Nonempty ι]

def excluded (P Q : System A₀ L) :=
  V₀ ∪ AngularData.bad K P.q ∪ AngularData.bad K Q.q

omit [IsTopologicalRing F] [Nonempty ι] in
theorem finite (h : V₀.Finite) : (excluded P Q).Finite :=
  (h.union (AngularData.finite _)).union (AngularData.finite _)

omit [IsTopologicalRing F] [NumberField K] in
theorem shared : CommonParameters (excluded P Q) (P.rep ξ U) (Q.rep ξ V) := by
  intro z hz g hg
  exact ⟨A₀.valuesAt z,ξ g.val,
    P.splits ξ U z (fun h ↦ hz (.inl (.inl h))) (fun h ↦ hz (.inl (.inr h))) g hg,
    Q.splits ξ V z (fun h ↦ hz (.inl (.inl h))) (fun h ↦ hz (.inr h)) g hg⟩

variable [T2Space F]

theorem independent (h : V₀.Finite) (B : Primes.Ground L p ρ) (C : Chebotarev K)
    (he : Continuous (values ε)) (hx : Continuous (values ξ)) (g : cmGroup ρ) :
    (P.rep ξ U g).charpoly = (Q.rep ξ V g).charpoly := by
  have ha := (P.factors ξ U).continuous he hx
  have hb := (Q.factors ξ V).continuous he hx
  ext k
  apply congrFun (f:=fun g ↦ (P.rep ξ U g).charpoly.coeff k)
    (g:=fun g ↦ (Q.rep ξ V g).charpoly.coeff k) _ g
  refine Continuous.ext_on (B.dense_cm C (P.finite Q h))
    (Patch.poly_continuous _ ha.matrix_elem k) (Patch.poly_continuous _ hb.matrix_elem k) ?_
  rintro t ⟨z,hz,ht⟩
  obtain ⟨α,u,ha',hb'⟩ := P.shared Q ξ U V z hz t ht
  have ht' : (P.rep ξ U t).charpoly = (Q.rep ξ V t).charpoly := by
    apply Polynomial.ext
    intro n
    rcases lt_trichotomy n (Fintype.card ι) with hk|rfl|hk
    · let j := Fintype.card ι - n
      have hj : 0 < j := Nat.sub_pos_of_lt hk
      have hl : j ≤ Fintype.card ι := Nat.sub_le _ _
      have w := (ha'.value u.ne_zero hj hl).trans (hb'.value u.ne_zero hj hl).symm
      rw [show Fintype.card ι - j = n from Nat.sub_sub_self hk.le] at w
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w
    · have h₁ := (P.rep ξ U t).charpoly_monic.coeff_natDegree
      have h₂ := (Q.rep ξ V t).charpoly_monic.coeff_natDegree
      rw [charpoly_natDegree_eq_dim] at h₁ h₂
      exact h₁.trans h₂.symm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim];exact hk),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim];exact hk)]
  exact congrArg (fun p : Polynomial F ↦ p.coeff k) ht'

end System

end DiscretePlaces


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ChangingCorrection
section


/-! # Removing one exceptional prime at a time -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

namespace DiscretePlaces
variable {A₀ : DiscretePlaces ρ V₀ ε}

namespace System
variable (P Q : System A₀ L) (ξ : GK K →* Fˣ) (U V : GL ι F)
    [NumberField K] [Nonempty ι]

omit [IsTopologicalRing F] in
theorem eliminates (h : V₀.Finite) (a : A₀.CuspidalInputs L) :
    AvoidCorrection L ε ξ V₀ (P.rep ξ U) := by
  intro v hv
  obtain ⟨Q,hq⟩ := a.avoid (Set.finite_singleton v)
  have hc : v ∉ AngularData.bad K Q.q := Set.disjoint_left.mp hq (Set.mem_singleton v)
  exact ⟨_,Q.factors ξ U,excluded P Q,P.finite Q h,P.shared Q ξ U U,
    fun w hw g hg i ↦ (Q.compatible i).inertia v hv hc w hw g hg⟩

theorem at_good [T2Space F] (h : V₀.Finite) (a : A₀.CuspidalInputs L)
    (B : Primes.Ground L p ρ) (C : Chebotarev K)
    (he : Continuous (values ε)) (hx : Continuous (values ξ))
    (z : Frobenius K) (hz : z.v ∉ V₀) (g : cmGroup ρ) (hg : z.φ⁻¹ = g.val) :
    Parameter (Primes.norm z.v) (P.rep ξ U g) (A₀.valuesAt z) (ξ g.val).val := by
  obtain ⟨Q,hq⟩ := a.avoid (Set.finite_singleton z.v)
  have hc : z.v ∉ AngularData.bad K Q.q := Set.disjoint_left.mp hq (Set.mem_singleton z.v)
  obtain ⟨w,x,hw,hs,hc',ht⟩ := Q.splits ξ U z hz hc g hg
  exact ⟨w,x,hw,hs,(P.independent Q ξ U U h B C he hx g).trans hc',ht⟩

end System

end DiscretePlaces


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiscreteSource
section


/-! # A classical realization from its corrected cuspidal constituents -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

structure DiscreteSource (L : Catalogue S T) (χ : Z →* Oˣ) (V₀ : Set (Place K))
    (r : cmGroup ρ →* Matrix ι ι F) where
  ε : GK K →* Fˣ
  ξ : GK K →* Fˣ
  he : Continuous (values ε)
  hx : Continuous (values ξ)
  hu : ∀ v ∉ V₀, Unramified ε v ∧ Unramified ξ v
  twisting : Twisting ρ χ ε ξ
  places : DiscretePlaces ρ V₀ ε
  inputs : places.CuspidalInputs L
  system : places.System L
  U : GL ι F
  realized : r = system.rep ξ U

namespace DiscreteSource
variable (A₀ : DiscreteSource L χ V₀ r)
variable [Nonempty ι] [NumberField K]

include A₀ in
omit [IsTopologicalRing F] in
theorem packet (hv : V₀.Finite) : Nonempty (RealizedPacket L χ V₀ r) := by
  obtain ⟨ε,ξ,he,hx,hu,ht,A,i,P,B,rfl⟩ := A₀
  exact ⟨⟨ε,ξ,he,hx,hu,ht,P.factors ξ B,fun j ↦ (P.piece j).simple,
    P.eliminates ξ B hv i⟩⟩

variable {Z₀ : Type u}

/-- The two normalizations of the unramified spherical action. -/
def SphericalAt (A₀ : DiscreteSource L χ V₀ r) (z : Frobenius K) (g : cmGroup ρ)
    (α : ℕ → F) (u : F) :=
  u = (A₀.ξ g.val).val ∧
  ∀ j, 0 < j → j ≤ Fintype.card ι → α j = A₀.places.valuesAt z j

theorem parameter [T2Space F] (hv : V₀.Finite)
    (B : Primes.Ground L p ρ) (C : Chebotarev K)
    {z : Frobenius K} (hz : z.v ∉ V₀) {g : cmGroup ρ} (hg : z.φ⁻¹ = g.val)
    {α : ℕ → F} {u : F} (hs : A₀.SphericalAt z g α u) :
    Parameter (Primes.norm z.v) (r g) α u := by
  obtain ⟨w,x,hw,eq,hm,ha⟩ :=
    A₀.system.at_good A₀.ξ A₀.U hv A₀.inputs B C A₀.he A₀.hx z hz g hg
  refine ⟨w,x,hw,eq,?_,fun j hj hb ↦ (hs.2 j hj hb).trans (ha j hj hb)⟩
  rw [hs.1]
  exact (congrArg (fun t : cmGroup ρ →* Matrix ι ι F ↦ (t g).charpoly) A₀.realized).trans hm

end DiscreteSource


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AtSplitPlaces
section



/-! # The good comparison from a local spherical model and a correcting character -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open Adeles Isobaric.Chamber

namespace DiscreteSource
variable {A₁ : Type u} {P₁ : Adeles.Level A₁ Y} {G₁ : ℕ → Translates A₁}
    {s₁ : Set (Y → F)} {z : Frobenius K} {g : cmGroup ρ} {u₁ : F} {x : Y → F}

def labelsAt (D : DiscreteSource L χ V₀ r) (z : Frobenius K) :=
  Chamber.labels (D.places.w z) (D.places.roots z)

def Split (D : DiscreteSource L χ V₀ r) (z : Frobenius K) (g : cmGroup ρ) (u₁ : F)
    (P₁ : Adeles.Level A₁ Y) (G₁ : ℕ → Translates A₁) (s₁ : Set (Y → F)) :=
  u₁ = (D.ξ g.val).val ∧
  Nonempty (SphericalModel P₁ G₁ s₁ (D.places.w z) (D.places.roots z) (Primes.norm z.v))

variable {D : DiscreteSource L χ V₀ r}

omit [IsTopologicalRing F] in
theorem Split.spherical (h : D.Split z g u₁ P₁ G₁ s₁) :
    D.SphericalAt z g (D.labelsAt z) u₁ :=
  ⟨h.1,fun _ _ hj ↦ labels_of_le hj⟩

omit [IsTopologicalRing F] in
theorem Split.eigen [CharZero F] (h : D.Split z g u₁ P₁ G₁ s₁) (j : ℕ) (hx : x ∈ s₁) :
    Eigen P₁ (G₁ j) x (D.labelsAt z j) :=
  h.2.some.eigen (D.places.square z) j hx

end DiscreteSource

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AngularCoordinates
section



/-! # Angular twists at the two sides of a split pair -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

namespace DiscretePlaces
variable {A : DiscretePlaces ρ V₀ ε} {f : A.D.Choice q} {i : A.ranks.A}

/-- Geometric local coordinates. At the conjugate split prime the two
idele uniformizers agree modulo integral units. -/
structure Coordinates (A : DiscretePlaces ρ V₀ ε) (L : Catalogue S T) : Prop where
  root : ∀ z : Frobenius K, A.w (z.moved (arch L)) = A.w z
  uniform : ∀ z : Frobenius K, ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    ∃ u ∈ A.D.U z.v, A.uniformizer (z.moved (arch L)) = A.D.relative.σ (A.uniformizer z) * u

omit [TopologicalSpace F] [IsTopologicalRing F] in
theorem Coordinates.twist (h : A.Coordinates L) (f : A.D.Choice q) (i : A.ranks.A)
    (z : Frobenius K) (hz : z.v ∉ AngularData.bad K q) (g : cmGroup ρ) (hg : z.φ⁻¹ = g.val) :
    A.twist f i (z.moved (arch L)) * A.twist f i z = 1 := by
  unfold DiscretePlaces.twist
  split
  · exact one_mul _
  obtain ⟨u,hu,he⟩ := h.uniform z g hg
  rw [he,map_mul,f.unramified z.v hz u hu,mul_one,← map_mul,f.conjugate,map_one]

theorem moved_frobenius (L : Catalogue S T) (z : Frobenius K) (g : cmGroup ρ)
    (hg : z.φ⁻¹ = g.val) :
    (z.moved (arch L)).φ⁻¹ = (cmConj L ρ g).val := by
  rw [Frobenius.moved_geo,hg]
  rfl

end DiscretePlaces

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.GlobalCorrectionIdentity
section




/-! # Determining the correction norm by Chebotarev -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

namespace DiscretePlaces
variable {A : DiscretePlaces ρ V₀ ε} {f : A.D.Choice q} {i : A.ranks.A}

/-- Values at geometric Frobenius of the algebraic character
correcting both shifts, as given by rank-one reciprocity. -/
def CharacterValues (A : DiscretePlaces ρ V₀ ε) (f : A.D.Choice q) (i : A.ranks.A)
    (χ : cmGroup ρ →* Fˣ) :=
  ∀ z : Frobenius K, z.v ∉ V₀ → z.v ∉ AngularData.bad K q →
    ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    χ g = correcting (A.ranks.a i) (A.ranks.b i) (Fintype.card ι) (A.w z) (A.twist f i z)

variable {χ : cmGroup ρ →* Fˣ}

omit [TopologicalSpace F] [IsTopologicalRing F] in
theorem CharacterValues.frob_norm (h : A.CharacterValues f i χ) (D : A.Coordinates L)
    (z : Frobenius K) (hz : z.v ∉ V₀) (h₀ : z.v ∉ AngularData.bad K q)
    (g : cmGroup ρ) (hg : z.φ⁻¹ = g.val) :
    χ (cmConj L ρ g) * χ g = CMChar ρ ε g ^
      twiceShift (A.ranks.a i) (A.ranks.b i) (Fintype.card ι) := by
  have he : CMChar ρ ε g = ((A.w z)^2)⁻¹ := by
    change ε g.val = _
    rw [← hg,A.reciprocal z hz]
  rw [h (z.moved (arch L)) hz h₀ (cmConj L ρ g) (moved_frobenius L z g hg),h _ hz h₀ _ hg,he,D.root]
  exact correcting_norm _ _ _ (D.twist f i z h₀ g hg) _

theorem continuous_conjugation (L : Catalogue S T) (ρ : GK K →* Point d ν) :
    Continuous (cmConj L ρ) := by
  exact (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _

variable [NumberField K] [T2Space F]
theorem CharacterValues.norm (h : A.CharacterValues f i χ) (D : A.Coordinates L)
    (B : Primes.Ground L p ρ) (C : Chebotarev K) (hv : V₀.Finite)
    (hχ : Continuous (values χ)) (he : Continuous (values (CMChar ρ ε))) (g : cmGroup ρ) :
    χ (cmConj L ρ g) * χ g = CMChar ρ ε g ^
      twiceShift (A.ranks.a i) (A.ranks.b i) (Fintype.card ι) := by
  let n := twiceShift (A.ranks.a i) (A.ranks.b i) (Fintype.card ι)
  have H := Continuous.ext_on (B.dense_cm C (hv.union (AngularData.finite q)))
    ((hχ.comp (continuous_conjugation L ρ)).mul hχ) (power_continuous he n)
  apply Units.ext
  refine congrFun (H ?_) g
  rintro y ⟨z,hz,hy⟩
  exact congrArg Units.val (h.frob_norm D z (fun u ↦ hz (.inl u)) (fun u ↦ hz (.inr u)) y hy)

end DiscretePlaces

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CuspidalLineIdentity
section



/-! # Conjugate duality of the twisted rank-one realization -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

namespace DiscretePlaces
variable {A : DiscretePlaces ρ V₀ ε} {f : A.D.Choice q} {i : A.ranks.A}

def CuspidalValues (A : DiscretePlaces ρ V₀ ε) (f : A.D.Choice q) (i : A.ranks.A)
    (s : cmGroup ρ →* Matrix (Fin (A.ranks.a i)) (Fin (A.ranks.a i)) F) :=
  ∀ z : Frobenius K, z.v ∉ V₀ → z.v ∉ AngularData.bad K q →
    ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    (s g).charpoly = (((A.w z)^(A.ranks.a i-1)*A.twist f i z).val •
      diagonal (A.rootsAt z i)).charpoly

/-- At a split unramified place a conjugate self-dual Hecke
character has inverse unshifted Satake roots at the two primes. -/
def LineRoots (A : DiscretePlaces ρ V₀ ε) (L : Catalogue S T) :=
  ∀ i, A.ranks.a i = 1 → ∀ z : Frobenius K, z.v ∉ V₀ →
    ∀ g : cmGroup ρ, z.φ⁻¹ = g.val → ∀ k,
      A.rootsAt (z.moved (arch L)) i k * A.rootsAt z i k = 1

variable [NumberField K] [T2Space F]

theorem CuspidalValues.line {s : cmGroup ρ →* Matrix (Fin (A.ranks.a i)) (Fin (A.ranks.a i)) F}
    (h : A.CuspidalValues f i s) (D : A.Coordinates L) (h₀ : A.LineRoots L)
    (B : Primes.Ground L p ρ) (C : Chebotarev K) (hv : V₀.Finite)
    (hc : Continuous s) (hi : A.ranks.a i = 1) : ∀ g, s (cmConj L ρ g) = s g⁻¹ := by
  refine anticyclotomic s (B.dense_cm C (hv.union (AngularData.finite q))) hc
    (continuous_conjugation L ρ) ?_
  rintro g ⟨z,hz,hg⟩
  have hv' : z.v ∉ V₀ := fun e ↦ hz (.inl e)
  have hq : z.v ∉ AngularData.bad K q := fun e ↦ hz (.inr e)
  have h₁ := h (z.moved (arch L)) hv' hq _ (moved_frobenius L z g hg)
  have h₂ := h z hv' hq g hg
  have he : A.ranks.a i - 1 = 0 := Nat.sub_eq_zero_of_le hi.le
  rw [he,pow_zero,one_mul] at h₁ h₂
  exact two_lines _ _ hi (h₀ i hi z hv' g hg) _ _ (D.twist f i z hq g hg) h₁ h₂

end DiscretePlaces

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RealizeCorrectedPair
section


/-! # Combining the two separate global Galois realizations -/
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

namespace DiscretePlaces
variable {A : DiscretePlaces ρ V₀ ε} {f : A.D.Choice q} {i : A.ranks.A}

/-- The global part of the cuspidal Galois theorem for one twisted
cuspidal representation, using reciprocity in dimension one. -/
structure Cusp (A : DiscretePlaces ρ V₀ ε) (L : Catalogue S T)
    (f : A.D.Choice q) (i : A.ranks.A) where
  s : cmGroup ρ →* Matrix (Fin (A.ranks.a i)) (Fin (A.ranks.a i)) F
  cont : Continuous s
  semi : CompletelyReducible s
  form : 1 < A.ranks.a i → Nonempty (SymmetricPolarization (cmConj L ρ)
    (power (CMChar ρ ε) (1-A.ranks.a i)) s)
  frob : A.CuspidalValues f i s
  inertia : ∀ v ∉ V₀, v ∉ AngularData.bad K q →
    ∀ w, Above w v → ∀ g : cmGroup ρ, InertiaAt w g.val → s g = 1

/-- The separate rank-one realization of the algebraic correcting character. -/
structure Correction (A : DiscretePlaces ρ V₀ ε) (f : A.D.Choice q) (i : A.ranks.A) where
  ψ : cmGroup ρ →* Fˣ
  cont : Continuous (values ψ)
  frob : A.CharacterValues f i ψ
  inertia : ∀ v ∉ V₀, v ∉ AngularData.bad K q →
    ∀ w, Above w v → ∀ g : cmGroup ρ, InertiaAt w g.val → ψ g = 1

variable [NumberField K] [T2Space F]

structure Global (A : DiscretePlaces ρ V₀ ε) (L : Catalogue S T) (p : ℕ) [Fact p.Prime] : Prop where
  coordinates : A.Coordinates L
  lines : A.LineRoots L
  ground : Primes.Ground L p ρ
  chebotarev : Chebotarev K
  finite : V₀.Finite
  continuous : Continuous (values (CMChar ρ ε))

namespace Global
variable (H : A.Global L p) (P₀ : A.Cusp L f i) (Q : A.Correction f i)

def pair : A.Piece L i where
  s := P₀.s
  ψ := Q.ψ
  rankOne := P₀.frob.line H.coordinates H.lines H.ground H.chebotarev H.finite P₀.cont
  polarization := P₀.form
  norm := Q.frob.norm H.coordinates H.ground H.chebotarev H.finite Q.cont H.continuous
  cusp := P₀.cont
  character := Q.cont
  simple := P₀.semi

theorem compatible : A.MatchesAt f (H.pair P₀ Q) where
  cuspidal := P₀.frob
  algebraic := Q.frob
  inertia v hv hq w hw g h := ⟨P₀.inertia v hv hq w hw g h,Q.inertia v hv hq w hw g h⟩

end Global

end DiscretePlaces

end BUFM.Primes.Marking.Ambient.Projection

end
end
