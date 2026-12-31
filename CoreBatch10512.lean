import KDRegularMass
import CoreBatch10077
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Lattice
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.DedekindDomain.Ideal


-- KDOrbitBasis
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R S K L : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R S]
    [Algebra R L] [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L]
variable [Fintype G] (R) (b : Basis G K L) (v : G → S)
def lattice_map : (G → R) →ₗ[R] S where
  toFun x := ∑ g, x g • v g
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

variable {R} {d : R} (hd : d ≠ 0) (e : ∀ g, algebraMap S L (v g) = d • b g)

include e in
lemma lattice_eval (x : G → R) :
    algebraMap S L (lattice_map R v x) =
      d • ∑ g, algebraMap R K (x g) • b g := by
  change algebraMap S L (∑ g, x g • v g) = _
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply,e,
    IsScalarTower.algebraMap_smul,smul_comm d]
  exact (Algebra.smul_def _ _).symm

lemma into (R K L : Type u) [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L] :
    Function.Injective (algebraMap R L) := by
  rw [IsScalarTower.algebraMap_eq R K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)

include hd e in
lemma lattice_inj : Function.Injective (lattice_map R v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := (lattice_eval b v e x).symm.trans
    ((congrArg (algebraMap S L) hx).trans (map_zero _))
  rw [Algebra.smul_def] at h
  have h' := (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff _ (into R K L)).mpr hd)
  funext g
  exact (map_eq_zero_iff _ (IsFractionRing.injective R K)).mp
    ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ h' g)

variable [IsIntegralClosure S R L]
include hd e in
lemma lattice_den (y : S) : ∃ r : R, r ≠ 0 ∧ r • y ∈ LinearMap.range (lattice_map R v) := by
  let a := algebraMap S L y
  obtain ⟨u,hu⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    Finset.univ (fun i => b.repr a i)
  have h (i : G) : ∃ r : R, algebraMap R K r = u.val • b.repr a i := hu _ (Finset.mem_univ i)
  choose x hx using h
  refine ⟨d*u.val,mul_ne_zero hd (nonZeroDivisors.ne_zero u.property),x,?_⟩
  apply IsIntegralClosure.algebraMap_injective S R L
  rw [lattice_eval b v e]
  have e' : ∑ i, algebraMap R K (x i) • b i = u.val • a := by
    calc
      _ = u.val • ∑ i, b.repr a i • b i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hx,smul_assoc]
      _ = _ := by rw [b.sum_repr]
  rw [e',← mul_smul,Algebra.smul_def,Algebra.smul_def,map_mul (algebraMap S L),← IsScalarTower.algebraMap_apply]
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDIntegralBasis
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R S K L : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R S]
    [Algebra R L] [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L]
variable [IsIntegralClosure S R L] (ρ : G ≃* (L ≃ₐ[K] L)) (σ : G →* RingAut S)
    (ht : ∀ g x, algebraMap S L (σ g x) = ρ g (algebraMap S L x))

lemma commute (R : Type u) [CommRing R] [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    (g : L ≃ₐ[K] L) (r : R) (x : L) :
    g (r • x) = r • g x := by
  rw [← IsScalarTower.algebraMap_smul K r x,map_smul,IsScalarTower.algebraMap_smul]

variable [Fintype G] (b : Basis G K L) (v : G → S)
    {d : R} (e : ∀ g, algebraMap S L (v g) = d • b g)
    (hb : ∀ g, b g = ρ g (b 1))

include ht e hb in
lemma linear_eq : LocalRank.Equivariant (Orbit.base G G R) (ringAction σ)
    (lattice_map R v).toAddMonoidHom := by
  intro g x
  apply IsIntegralClosure.algebraMap_injective S R L
  change algebraMap S L (lattice_map R v (fun t => x (g⁻¹ * t))) =
    algebraMap S L (σ g (lattice_map R v x))
  rw [lattice_eval b v e,ht,lattice_eval b v e,commute R,map_sum,← Equiv.sum_comp (Equiv.mulLeft g)]
  apply congrArg (d • ·)
  apply Finset.sum_congr rfl
  intro t _
  change algebraMap R K (x (g⁻¹*(g*t))) • b (g*t) = _
  rw [inv_mul_cancel_left,hb (g*t),hb t,map_smul,map_mul]
  rfl

variable [FiniteDimensional K L] [IsGalois K L] [Infinite K]
    [IsDiscreteValuationRing S] [Finite (ResidueField S)] [Module.Finite R S]

include ht in
lemma integral_basis (R : Type u) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    [Algebra R S] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    [IsIntegralClosure S R L] [Module.Finite R S] :
    ∃ i : (G → R) →+ S, LocalRank.Equivariant (Orbit.base G G R) (ringAction σ) i ∧
      Function.Injective i ∧ Finite (S ⧸ i.range) := by
  obtain ⟨B,hB⟩ := PadicField.OrbitBasis.basis_exists K L
  let b := B.reindex ρ.symm.toEquiv
  have hb (g : G) : b g = ρ g (b 1) := by
    unfold b
    rw [Basis.reindex_apply,Basis.reindex_apply]
    change B (ρ g) = ρ g (B (ρ 1))
    rw [map_one]
    exact hB _
  have hal := (IsFractionRing.isAlgebraic_iff R K L).mpr (Algebra.IsAlgebraic.isAlgebraic (b 1))
  obtain ⟨d,hd,he⟩ := hal.exists_integral_multiple
  obtain ⟨a,ha⟩ := (IsIntegralClosure.isIntegral_iff (A:=S)).mp he
  let v := fun g => σ g a
  have h (g : G) : algebraMap S L (v g) = d • b g := by
    rw [show v g = σ g a from rfl,ht,ha,commute R,← hb]
  have hi : Function.Injective (algebraMap R S) := fun x y hxy => into R K L
    (by rw [IsScalarTower.algebraMap_apply R S L,IsScalarTower.algebraMap_apply R S L y,hxy])
  exact ⟨_,linear_eq ρ σ ht b v h hb,lattice_inj b v hd h,
    lattice hi (lattice_map R v) (lattice_den b v hd h)⟩
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDMonomial
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
open Orbit
variable {p : ℕ} [Fact p.Prime]
def total (G : Type u) [Group G] (p : ℕ) : Mass G p where
  value := fun {M} _ _ => Nat.card M
  pos := fun _ _ => Nat.cast_pos.mpr Nat.card_pos
  add := by
    intro M N L _ _ _ _ _ _ A B C i q s _
    have h : q.ker = i.range := AddSubgroup.ext s.exact
    rw [card_surj q s.sur,h,card_range i s.inj,mul_comm,Nat.cast_mul]

lemma count_mod (F : Mass G p) (A : Action G M)
    [Subsingleton (tors p M)] : F.norm A = F.value (rem p A) := by
  rw [Mass.norm,F.one (A:=tor p _),div_one]

lemma transfer_mod (F : Mass G p) (A : Action G M) (B : Action G N)
    [Subsingleton (tors p M)] [Subsingleton (tors p N)]
    {i : M →+ N} (h : LocalRank.Equivariant A B i)
    (hi : Function.Injective i) [Finite (N ⧸ i.range)] (hf : Parts p M) :
    F.value (rem p A) = F.value (rem p B) := by
  rw [← count_mod,← count_mod,F.norm_embed h hi hf]

lemma regular_norm [Finite G] (F : Mass G p) (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] [Finite (ResidueField R)] :
    F.norm (Orbit.base G G R) = F.value (Orbit.base G G (mod p R)) := by
  haveI := ring_tor R p
  haveI := pi_tors p G (M:=R)
  haveI := (ring_parts R p).right
  haveI := (pi_parts p G (ring_parts R p)).right
  rw [count_mod]
  apply F.iso (i:=piMap p G) (Orbit.twist_k _ (mod_k _)) _ (piMap_bij _ _)
  intro g x
  obtain ⟨x,rfl⟩ := take_surj p x
  rfl

variable [Finite G] [Finite M] [Finite N] (hp : p.Coprime (Nat.card G))

lemma regular_rate (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [Finite (ResidueField R)] (A : Action G M) (B : Action G N)
    (hm : Killed p M) (hn : Nat.card N = p)
    {d : ℕ} (hd : Nat.card (mod p R) = p^d) :
    (charge hp A B).norm (Orbit.base G G R) = (Nat.card M:ℚ)^d := by
  haveI := (ring_parts R p).right
  rw [regular_norm, regular_charge hp A B hm hn (mod_k p) hd]
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDRelativeDegree
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R S K L : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R S]
    [Algebra R L] [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L]
variable [FiniteDimensional K L] [IsIntegralClosure S R L] [Module.Finite R S]
    [IsDiscreteValuationRing S] [Finite (ResidueField S)]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [CharZero S] [CharZero R] {p : ℕ} [Fact p.Prime]

def degree (R : Type u) [CommRing R] (p : ℕ) := Nat.log p (Nat.card (mod p R))

lemma size (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [CharZero R] (p : ℕ) [Fact p.Prime] :
    Nat.card (mod p R) = p ^ degree R p := by
  haveI := (ring_parts R p).right
  letI : Module (ZMod p) (mod p R) := AddCommGroup.zmodModule (mod_k p)
  unfold degree
  rw [scalar_card p,Nat.log_pow (Fact.out : p.Prime).one_lt]

lemma scaled (R S : Type u) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R K] [IsFractionRing R K] [Algebra R S] [Algebra R L] [Algebra S L]
    [IsScalarTower R K L] [IsScalarTower R S L] [IsIntegralClosure S R L]
    {ι : Type u} [Fintype ι] (b : Basis ι K L) :
    ∃ d : R, d ≠ 0 ∧ ∃ v : ι → S, ∀ i, algebraMap S L (v i) = d • b i := by
  choose r hr he using fun i => ((IsFractionRing.isAlgebraic_iff R K L).mpr
    (Algebra.IsAlgebraic.isAlgebraic (b i))).exists_integral_multiple
  let d := ∏ i, r i
  have h (i) : IsIntegral R (d • b i) := by
    obtain ⟨x,hx⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    rw [show d = r i * x from hx,mul_comm,mul_smul]
    exact (he i).smul _
  choose v hv using fun i => (IsIntegralClosure.isIntegral_iff (A:=S)).mp (h i)
  exact ⟨d,Finset.prod_ne_zero_iff.mpr (fun i _ => hr i),v,hv⟩

lemma degree_tower (R S K L : Type u) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R S]
    [Algebra R L] [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L]
    [FiniteDimensional K L] [IsIntegralClosure S R L] [Module.Finite R S]
    [IsDiscreteValuationRing S] [Finite (ResidueField S)] [CharZero S]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)] [CharZero R]
    (p : ℕ) [Fact p.Prime] : degree S p = degree R p * Module.finrank K L := by
  let n := Module.finrank K L
  haveI : NeZero n := ⟨Module.finrank_pos.ne'⟩
  let ι := Multiplicative (ULift.{u} (ZMod n))
  have hι : Nat.card ι = n := (Nat.card_ulift _).trans (Nat.card_zmod n)
  letI := Fintype.ofFinite ι
  let w : Fin n ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hι])
  let b := (Module.finBasis K L).reindex w
  obtain ⟨d,hd,v,e⟩ := scaled R S b
  have hi : Function.Injective (algebraMap R S) := fun x y h => into R K L
    (by rw [IsScalarTower.algebraMap_apply R S L,IsScalarTower.algebraMap_apply R S L y,h])
  haveI := lattice hi (lattice_map R v) (lattice_den b v hd e)
  haveI := ring_tor R p
  haveI := ring_tor S p
  haveI := pi_tors p ι (M:=R)
  let F := total ι p
  have h := transfer_mod F (LocalRank.trivial ι (ι → R)) (LocalRank.trivial ι S)
    (i:=(lattice_map R v).toAddMonoidHom) (fun _ _ => rfl) (lattice_inj b v hd e)
    (pi_parts p ι (ring_parts R p))
  have hx : Nat.card (mod p (ι → R)) = Nat.card (mod p S) :=
    Nat.cast_injective (R:=ℚ) h
  rw [Nat.card_congr (Equiv.ofBijective _ (piMap_bij p ι (M:=R))),Nat.card_fun,
    hι,size R,size S,← pow_mul] at hx
  exact (Nat.pow_right_inj (Fact.out : p.Prime).two_le).mp hx.symm
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDLocalMass
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    (ρ : G ≃* (L ≃ₐ[K] L))

def fieldAut : G →* RingAut L where
  toFun g := (ρ g).toRingEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul];rfl

variable (R)
def stable : G →* RingAut (integralClosure R L) where
  toFun g := {
    toFun := fun x => ⟨ρ g x.val,(show IsIntegral R x.val from x.property).map
      ((ρ g).restrictScalars R)⟩
    invFun := fun x => ⟨(ρ g).symm x.val,(show IsIntegral R x.val from x.property).map
      ((ρ g).symm.restrictScalars R)⟩
    left_inv := fun x => Subtype.ext ((ρ g).symm_apply_apply _)
    right_inv := fun x => Subtype.ext ((ρ g).apply_symm_apply _)
    map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
    map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  map_one' := by
    apply RingEquiv.ext
    intro x
    exact Subtype.ext (show ρ 1 x.val = _ by rw [map_one];rfl)
  map_mul' g h := by
    apply RingEquiv.ext
    intro x
    exact Subtype.ext (show ρ (g*h) x.val = _ by rw [map_mul];rfl)

lemma stable_base (g : G) (r : R) :
    stable R ρ g (algebraMap R (integralClosure R L) r) = algebraMap R (integralClosure R L) r := by
  apply Subtype.ext
  exact ((ρ g).restrictScalars R).commutes r

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [Finite (ResidueField R)]
  [IsFractionRing R K] [Infinite K] [FiniteDimensional K L] [IsGalois K L]
  [IsDiscreteValuationRing (integralClosure R L)] [IsAdicComplete (maximalIdeal (integralClosure R L)) (integralClosure R L)] [Finite (ResidueField (integralClosure R L))]
  [CharZero (integralClosure R L)] [IsFractionRing (integralClosure R L) L] [IsLocalHom (algebraMap R (integralClosure R L))] [Module.Finite R (integralClosure R L)]
  [Finite G] {p : ℕ} [Fact p.Prime] [Finite M] [Finite N]

lemma unit_mass (hp : p.Coprime (Nat.card G)) (A : Action G M) (B : Action G N)
    (hm : Killed p M) (hn : Nat.card N = p) :
    Parts p (units L) ∧
    (charge hp A B).norm (unitAction (fieldAut ρ)) = (Nat.card M:ℚ)^degree R p *
      (charge hp A B).value (LocalRank.trivial G (digit.{u} p)) := by
  letI := Fintype.ofFinite G
  let σ := stable R ρ
  have e (g : G) (x : (integralClosure R L)) : algebraMap (integralClosure R L) L (σ g x) = ρ g (algebraMap (integralClosure R L) L x) := rfl
  obtain ⟨i,he,hi,fi⟩ := integral_basis ρ σ e R
  haveI := ring_tor R p
  let F := charge hp A B
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  let t := algebraMap R (integralClosure R L) u
  have ht : t ∈ maximalIdeal (integralClosure R L) := fun h => hu.not_isUnit (isUnit_of_map_unit (algebraMap R (integralClosure R L)) u h)
  have ht' : t ≠ 0 := fun h => hu.ne_zero ((map_eq_zero_iff _ (into R K L)).mp
    (show algebraMap R L u = 0 from congrArg Subtype.val h))
  obtain ⟨h,e'⟩ := fraction σ (fieldAut ρ) e (fun g => stable_base R ρ g u) ht ht' F
  exact ⟨h,e'.trans (by rw [← F.norm_embed he hi (pi_parts p G (ring_parts R p)),
    regular_rate hp R A B hm hn (size R p)])⟩
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- RedURank
section


/-! # Rank and nullity on an arbitrary finite-dimensional subspace -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k E F : Type u} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    {V W : Submodule k E}

theorem rank_image {f : E →ₗ[k] F} (hf : Injective f) (V : Submodule k E) :
    finrank k (V.map f) = finrank k V := by
  have e : Injective (f.comp V.subtype) := hf.comp V.subtype_injective
  have h := LinearMap.finrank_range_of_inj (f:=f.comp V.subtype) e
  rwa [LinearMap.range_comp,Submodule.range_subtype] at h

theorem rank_null (V : Submodule k E) [FiniteDimensional k V] (f : E →ₗ[k] F) :
    finrank k (V.map f) + finrank k (V ⊓ LinearMap.ker f : Submodule k E) = finrank k V := by
  have e := (f.comp V.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp] at e
  rw [← rank_image (f:=V.subtype) V.subtype_injective,Submodule.map_comap_eq,Submodule.range_subtype] at e
  exact e

theorem rank_grows (h : V ≤ W) [FiniteDimensional k V] [FiniteDimensional k W]
    (f : E →ₗ[k] F) :
    finrank k V + finrank k (W ⊓ LinearMap.ker f : Submodule k E) ≤
      finrank k W + finrank k (V ⊓ LinearMap.ker f : Submodule k E) := by
  have a : V.map f ≤ W.map f := Submodule.map_mono h
  have b := Submodule.finrank_mono a
  have v := rank_null V f
  have w := rank_null W f
  omega

end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUBound
section



/-! # Stabilization of a bounded ascending sequence via dimensions -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k E F : Type u} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    {V W : Submodule k E}

theorem stable (U : ℕ → Submodule k E) [∀ n, FiniteDimensional k (U n)]
    (h : Monotone U) {d : ℕ} (b : ∀ n, finrank k (U n) ≤ d) :
    ∃ n, ∀ m, U m ≤ U n := by
  let f (n : ℕ) := finrank k (U n)
  have B : BddAbove (Set.range f) := ⟨d,by rintro _ ⟨n,rfl⟩; exact b n⟩
  obtain ⟨n,hn⟩ := Nat.sSup_mem (Set.range_nonempty f) B
  refine ⟨n,fun m ↦ ?_⟩
  rcases le_total m n with hmn|hnm
  · exact h hmn
  have u : f m ≤ f n := by rw [hn]; exact le_csSup B (Set.mem_range_self m)
  exact (Submodule.eq_of_le_of_finrank_eq (h hnm)
    (le_antisymm (Submodule.finrank_mono (h hnm)) u)).ge

theorem bounded (U : ℕ → Submodule k E) [∀ n, FiniteDimensional k (U n)]
    (h : Monotone U) (e : ∀ x : E, ∃ n, x ∈ U n) {d : ℕ} (b : ∀ n, finrank k (U n) ≤ d) :
    ∃ n, U n = ⊤ := by
  obtain ⟨n,hn⟩ := stable U h b
  refine ⟨n,eq_top_iff.mpr (fun x _ ↦ ?_)⟩
  obtain ⟨m,hm⟩ := e x
  exact hn m hm

theorem finite_of_full {V : Submodule k E} [FiniteDimensional k V] (h : V = ⊤) :
    FiniteDimensional k E :=
  Module.Finite.of_surjective V.subtype (LinearMap.range_eq_top.mp (by rw [Submodule.range_subtype,h]))

end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUSystem
section



/-! # Elementary Hilbert filtration on a two-chart curve -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

abbrev principal (a : A) := Ideal.span ({a}:Set A)

abbrev degree (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (I : Ideal A) := finrank k (A ⧸ I)

abbrev reduce (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (I : Ideal A) := (Ideal.Quotient.mkₐ k I).toLinearMap

theorem ker_reduce (I : Ideal A) :
    LinearMap.ker (reduce k I) = I.restrictScalars k := by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

structure Series (k A : Type u) [Field k] [CommRing A] [Algebra k A] where
  t : A
  V : ℕ → Submodule k A
  mono : Monotone V
  one : 1 ∈ V 0
  param : t ∈ V 1
  prod : ∀ {a b m n}, a ∈ V m → b ∈ V n → a*b ∈ V (m+n)
  sat : ∀ {a n}, t*a ∈ V (n+1) → a ∈ V n
  sep : ∀ {a}, t*a ∈ V 0 → a = 0
  full : ∀ x : A, ∃ n, x ∈ V n
  [slices : ∀ n, FiniteDimensional k (V n)]
  [rank : FiniteDimensional k (A ⧸ principal t)]

attribute [instance] Series.slices Series.rank

namespace Series
variable (D : Series k A)

abbrev d := degree k (principal D.t)
abbrev size (n : ℕ) := finrank k (D.V n)
abbrev cut (J : Ideal A) (n : ℕ) : Submodule k A := D.V n ⊓ J.restrictScalars k
abbrev dim (J : Ideal A) (n : ℕ) := finrank k (D.cut J n)
abbrev residues (J : Ideal A) (n : ℕ) := (D.V n).map (reduce k J)
abbrev balanced (J : Ideal A) (n : ℕ) := D.residues J n = ⊤

instance slice (J : Ideal A) (n : ℕ) : FiniteDimensional k (D.cut J n) :=
  Submodule.finiteDimensional_inf_left _ _

instance image (J : Ideal A) (n : ℕ) : FiniteDimensional k (D.residues J n) :=
  inferInstanceAs (FiniteDimensional k ((D.V n).map (reduce k J)))

theorem cut_iff {x : A} {n : ℕ} : x ∈ D.cut I n ↔ x ∈ D.V n ∧ x ∈ I := Iff.rfl

theorem residue_rank (J : Ideal A) (n : ℕ) :
    finrank k (D.residues J n) + D.dim J n = D.size n := by
  have h := rank_null (D.V n) (reduce k J)
  rw [ker_reduce] at h
  exact h

theorem rank_exact {J : Ideal A} {n : ℕ} (h : D.balanced J n) :
    degree k J + D.dim J n = D.size n := by
  have a := D.residue_rank J n
  rw [h,finrank_top] at a
  exact a

theorem exists_balance (J : Ideal A) [FiniteDimensional k (A ⧸ J)] :
    ∃ s, ∀ n ≥ s, D.balanced J n := by
  have h : Monotone (D.residues J) := fun _ _ e ↦ Submodule.map_mono (D.mono e)
  have e (x : A ⧸ J) : ∃ n, x ∈ D.residues J n := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
    obtain ⟨n,hn⟩ := D.full a
    exact ⟨n,a,hn,rfl⟩
  obtain ⟨s,hs⟩ := bounded (D.residues J) h e (d:=degree k J) (fun n ↦ Submodule.finrank_le _)
  exact ⟨s,fun n hn ↦ eq_top_iff.mpr (hs ▸ h hn)⟩

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUCut
section


/-! # Multiplicity bounds and exact dimensions of principal cuts -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

abbrev times (a : A) (V : Submodule k A) := V.map (LinearMap.mulLeft k a)

theorem mem_times {a x : A} : x ∈ times a V ↔ ∃ b ∈ V, a*b = x := Iff.rfl

instance times_finite (a : A) [FiniteDimensional k V] : FiniteDimensional k (times a V) :=
  inferInstanceAs (FiniteDimensional k (V.map (LinearMap.mulLeft k a)))

theorem rank_times [IsDomain A] {a : A} (ha : a ≠ 0) (V : Submodule k A) :
    finrank k (times a V) = finrank k V :=
  rank_image (f:=LinearMap.mulLeft k a) (mul_right_injective₀ ha) V

namespace Series
variable (D : Series k A)

theorem t_ne [Nontrivial A] : D.t ≠ 0 := fun h ↦
  one_ne_zero (D.sep (a:=1) (by rw [h,zero_mul]; exact zero_mem _))

theorem t_proper [Nontrivial A] : principal D.t ≠ ⊤ := by
  intro h
  have a : (1:A) ∈ principal D.t := h.symm ▸ Submodule.mem_top
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp a
  have ne : b = 0 := D.sep (hb ▸ D.one)
  exact one_ne_zero (hb.trans (by rw [ne,mul_zero]))

theorem d_pos [Nontrivial A] : 0 < D.d := by
  haveI : Nontrivial (A ⧸ principal D.t) :=
    ⟨Ideal.Quotient.mk _ 1,0,fun e ↦ D.t_proper
      ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp e))⟩
  exact Module.finrank_pos

theorem size_pos [Nontrivial A] (n : ℕ) : 0 < D.size n := by
  apply Nat.pos_of_ne_zero
  intro z
  have h : (1:A) ∈ D.V n := D.mono (Nat.zero_le _) D.one
  rw [Submodule.finrank_eq_zero.mp z,Submodule.mem_bot] at h
  exact one_ne_zero h

theorem times_le {a : A} {n : ℕ} (ha : a ∈ D.V n) (m : ℕ) :
    times a (D.V m) ≤ D.cut (principal a) (n+m) := by
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨D.prod ha hb,Ideal.mem_span_singleton.mpr ⟨b,rfl⟩⟩

theorem dim_le [IsDomain A] {a : A} (ha : a ≠ 0) {n : ℕ} (h : a ∈ D.V n) (m : ℕ) :
    D.size m ≤ D.dim (principal a) (n+m) :=
  (rank_times ha _).symm.le.trans (Submodule.finrank_mono (D.times_le h m))

theorem cut_t (n : ℕ) : D.cut (principal D.t) (n+1) = times D.t (D.V n) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (D.cut_iff.mp hx).2
    exact mem_times.mpr ⟨b,D.sat hx.1,rfl⟩
  · rw [add_comm]
    exact D.times_le D.param n

theorem dim_t [IsDomain A] (n : ℕ) : D.dim (principal D.t) (n+1) = D.size n := by
  unfold dim
  rw [cut_t,rank_times D.t_ne]

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUGrowth
section


/-! # The Hilbert function has slope given by the parameter fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable (D : Series k A)

variable [IsDomain A]

def Regular (s : ℕ) := ∀ n ≥ s, D.balanced (principal D.t) n

theorem eventually_regular : ∃ s, D.Regular s := D.exists_balance _

variable {D} {s n : ℕ}

theorem Regular.mono (h : D.Regular s) (e : s ≤ n) : D.Regular n :=
  fun m hm ↦ h _ (e.trans hm)

theorem step (D : Series k A) (n : ℕ) : D.size (n+1) ≤ D.size n + D.d := by
  have h := D.residue_rank (principal D.t) (n+1)
  rw [D.dim_t] at h
  have b : finrank k (D.residues (principal D.t) (n+1)) ≤ D.d := Submodule.finrank_le _
  omega

theorem upper (D : Series k A) (n m : ℕ) : D.size (n+m) ≤ D.size m + n * D.d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_mul,← add_assoc]
    exact (D.step (n+m)).trans (Nat.add_le_add_right ih _)

theorem Regular.step (h : D.Regular s) (e : s ≤ n) : D.size (n+1) = D.size n + D.d := by
  have a := D.rank_exact (h (n+1) (le_trans e (Nat.le_succ n)))
  rw [D.dim_t,add_comm] at a
  exact a.symm

theorem Regular.growth (h : D.Regular s) (e : s ≤ n) (m : ℕ) :
    D.size (n+m) = D.size n + m * D.d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc,h.step (e.trans (Nat.le_add_right _ _)),ih,Nat.succ_mul,add_assoc]

theorem Regular.offset (h : D.Regular s) (e : s ≤ n) :
    D.size n + s * D.d = n * D.d + D.size s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [h.growth le_rfl,add_mul]
  omega

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUIndex
section


/-! # A filtered multiplication estimate bounds every nonzero principal index -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable (D : Series k A)

variable [IsDomain A] {a : A} {n : ℕ}

theorem quotient_bound (ha : a ≠ 0) (h : a ∈ D.V n) (e : a ∈ J) :
    FiniteDimensional k (A ⧸ J) ∧ degree k J ≤ n * D.d := by
  have hJ : principal a ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr e
  have mono : Monotone (D.residues J) := fun _ _ f ↦ Submodule.map_mono (D.mono f)
  have b (m : ℕ) : finrank k (D.residues J m) ≤ n * D.d := by
    have p : D.dim (principal a) (n+m) ≤ D.dim J (n+m) :=
      Submodule.finrank_mono (show D.cut (principal a) (n+m) ≤ D.cut J (n+m)
        from fun _ hx ↦ ⟨hx.1,hJ hx.2⟩)
    have q := D.dim_le ha h m
    have r := D.residue_rank J (n+m)
    have s := D.upper n m
    have t := Submodule.finrank_mono (mono (Nat.le_add_left m n))
    omega
  have full (x : A ⧸ J) : ∃ i, x ∈ D.residues J i := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
    obtain ⟨i,hi⟩ := D.full x
    exact ⟨i,x,hi,rfl⟩
  obtain ⟨i,hi⟩ := bounded _ mono full b
  refine ⟨finite_of_full hi,?_⟩
  have hi' := b i
  rw [hi,finrank_top] at hi'
  exact hi'

include D in
theorem quotient_finite (h : J ≠ ⊥) : FiniteDimensional k (A ⧸ J) := by
  obtain ⟨b,hb,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨m,hm⟩ := D.full b
  exact (D.quotient_bound ne hm hb).1

theorem principal_bound (ha : a ≠ 0) (h : a ∈ D.V n) : degree k (principal a) ≤ n * D.d :=
  (D.quotient_bound ha h (Ideal.mem_span_singleton.mpr dvd_rfl)).2

theorem dim_lower (h : J ≠ ⊥) (n : ℕ) : D.size n ≤ degree k J + D.dim J n := by
  haveI := D.quotient_finite h
  rw [← D.residue_rank J n]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

theorem exact_iff (h : J ≠ ⊥) (n : ℕ) :
    D.balanced J n ↔ degree k J + D.dim J n = D.size n := by
  haveI := D.quotient_finite h
  refine ⟨D.rank_exact,fun e ↦ ?_⟩
  rw [← D.residue_rank J n] at e
  exact Submodule.eq_top_of_finrank_eq (Nat.add_right_cancel e.symm)

theorem nonzero (h : J ≠ ⊥) (lt : degree k J < D.size n) :
    ∃ a ∈ D.cut J n, a ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro eq
  have z : D.dim J n = 0 := Submodule.finrank_eq_zero.mpr eq
  have := D.dim_lower h n
  omega

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUGap
section


/-! # Monotonicity of differences of dimensions under filtered injections -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k E F : Type u} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    {V W : Submodule k E}

theorem gap {U W : Submodule k E} {V Z : Submodule k F} {f : E →ₗ[k] F}
    [FiniteDimensional k U] [FiniteDimensional k W] [FiniteDimensional k V] [FiniteDimensional k Z]
    (hf : Injective f) (h : ∀ x ∈ U, f x ∈ V) (hz : Z ≤ V)
    (e : ∀ x ∈ U, f x ∈ Z → x ∈ W) :
    finrank k U + finrank k Z ≤ finrank k V + finrank k W := by
  have a : U.map f ⊔ Z ≤ V := sup_le (Submodule.map_le_iff_le_comap.mpr (fun x hx ↦ h _ hx)) hz
  have b : U.map f ⊓ Z ≤ W.map f := by
    rintro y ⟨⟨x,hx,rfl⟩,he⟩
    exact ⟨x,e x hx he,rfl⟩
  have r := (U.map f).finrank_sup_add_finrank_inf_eq Z
  rw [rank_image hf] at r
  rw [← r]
  exact Nat.add_le_add (Submodule.finrank_mono a)
    ((Submodule.finrank_mono b).trans (rank_image hf _).le)

end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUShift
section



/-! # A nonzero section in a smaller slice forces maximal growth of ideal sections -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable (D : Series k A)

variable [IsDomain A] {a : A} {s n m : ℕ}

theorem shift (h : a ∈ D.V n) (m : ℕ) : D.t ^ m * a ∈ D.V (n + m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',mul_assoc,mul_comm,← add_assoc]
    exact D.prod ih D.param

theorem deshift (h : D.t ^ m * a ∈ D.V (n + m)) : a ∈ D.V n := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',mul_assoc,← add_assoc] at h
    exact ih (D.sat h)

theorem gap_ideal (e : I ≤ J) (hn : n ≤ m) :
    D.dim J n + D.dim I m ≤ D.dim J m + D.dim I n := by
  refine gap (U:=D.cut J n) (V:=D.cut J m) (W:=D.cut I n) (Z:=D.cut I m)
    (f:=LinearMap.id) injective_id (fun x hx ↦ ⟨D.mono hn hx.1,hx.2⟩)
    (fun x hx ↦ ⟨hx.1,e hx.2⟩) (fun x hx he ↦ ⟨hx.1,he.2⟩)

theorem gap_principal (ha : a ≠ 0) (h : a ∈ D.V n) (s m : ℕ) :
    D.dim (principal a) (n+s) + D.size (s+m) ≤
      D.dim (principal a) (n+s+m) + D.size s := by
  have hc : times a (D.V (s+m)) ≤ D.cut (principal a) (n+s+m) := by
    rw [add_assoc]
    exact D.times_le h _
  rw [show D.size (s+m) = finrank k (times a (D.V (s+m))) from (rank_times ha _).symm,
    show D.size s = finrank k (times a (D.V s)) from (rank_times ha _).symm]
  refine gap (U:=D.cut (principal a) (n+s)) (W:=times a (D.V s))
    (V:=D.cut (principal a) (n+s+m)) (Z:=times a (D.V (s+m)))
    (f:=LinearMap.mulLeft k (D.t^m)) (mul_right_injective₀ (pow_ne_zero _ D.t_ne))
    (fun x hx ↦ ⟨D.shift hx.1 m,(principal a).mul_mem_left _ hx.2⟩) hc ?_
  intro x hx he
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (D.cut_iff.mp hx).2
  obtain ⟨c,hc,e⟩ := mem_times.mp he
  change a*c = D.t^m * (a*b) at e
  rw [mul_left_comm] at e
  have q := mul_left_cancel₀ ha e
  exact mem_times.mpr ⟨b,D.deshift (q ▸ hc),rfl⟩

theorem growing (ha : a ≠ 0) (h : a ∈ D.cut J n) (s m : ℕ) :
    D.dim J (n+s) + D.size (s+m) ≤ D.dim J (n+s+m) + D.size s := by
  have e : principal a ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr h.2
  have x := D.gap_ideal e (Nat.le_add_right (n+s) m)
  have y := D.gap_principal ha h.1 s m
  omega

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedURiemann
section


/-! # Uniform Riemann–Roch in elementary ideal form -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable (D : Series k A)

variable [IsDomain A] {a : A} {s n m : ℕ}

theorem balanced_of_section {D : Series k A} (r : D.Regular s)
    (ha : a ≠ 0) (h : a ∈ D.cut J n) : D.balanced J (n+s) := by
  have hJ : J ≠ ⊥ := fun e ↦ ha (Ideal.mem_bot.mp (e ▸ (D.cut_iff.mp h).2))
  haveI := D.quotient_finite hJ
  obtain ⟨m,hm⟩ := D.exists_balance J
  have e := D.rank_exact (hm (n+s+m) (Nat.le_add_left _ _))
  rw [r.growth (Nat.le_add_left s n)] at e
  have q := D.growing ha h s m
  rw [r.growth le_rfl] at q
  have b := D.dim_lower hJ (n+s)
  rw [D.exact_iff hJ]
  omega

theorem Regular.large {D : Series k A} (r : D.Regular s) (ne : J ≠ ⊥)
    (h : degree k J + 2*s*D.d ≤ n * D.d) : D.balanced J n := by
  have sn : 2*s ≤ n := (Nat.mul_le_mul_right_iff D.d_pos).mp
    ((Nat.le_add_left _ _).trans h)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show s ≤ n by omega)
  have sm : s ≤ m := by omega
  have dim : degree k J < D.size m := by
    have a := r.offset sm
    have b := D.size_pos s
    rw [add_mul,show 2*s = s+s by omega,add_mul] at h
    omega
  obtain ⟨a,ha,hne⟩ := D.nonzero ne dim
  exact balanced_of_section r hne ha

theorem riemann : ∃ c : ℕ, ∀ J : Ideal A, J ≠ ⊥ → ∀ n,
    degree k J + c ≤ n * D.d → degree k J + D.dim J n = D.size n := by
  obtain ⟨s,r⟩ := D.eventually_regular
  exact ⟨2*s*D.d,fun J ne n h ↦ D.rank_exact (r.large ne h)⟩

theorem Regular.lift {D : Series k A} (r : D.Regular s) (ne : J ≠ ⊥)
    (h : degree k J + 2*s*D.d ≤ n * D.d) (x : A) : ∃ y ∈ D.V n, x - y ∈ J := by
  have e := r.large ne h
  have hx : reduce k J x ∈ D.residues J n := by rw [e]; exact Submodule.mem_top
  obtain ⟨y,hy,eq⟩ := hx
  exact ⟨y,hy,Ideal.Quotient.eq.mp eq.symm⟩

#print axioms riemann

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUExact
section


/-! # Sections with full leading term and their principal colength -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

namespace Series
variable (D : Series k A)

variable [IsDomain A] {a : A} {s n m : ℕ}

structure Exact (a : A) (n : ℕ) : Prop where
  ne : a ≠ 0
  mem : a ∈ D.V n
  cancel : ∀ {b : A} {m : ℕ}, a*b ∈ D.V (n+m) → b ∈ D.V m

theorem power (n : ℕ) : D.t ^ n ∈ D.V n := by
  simpa using D.shift D.one n

theorem reverse {b : A} (h : b ∈ D.V m) {r : ℕ}
    (ha : a ∈ D.V n) (he : (D.t ^ (n+1) - a) * b ∈ D.V (n+1+r)) :
    b ∈ D.V r := by
  induction m with
  | zero => exact D.mono (Nat.zero_le _) h
  | succ m ih =>
    by_cases le : m+1 ≤ r
    · exact D.mono le h
    have q : D.t ^ (n+1) * b ∈ D.V (m + (n+1)) := by
      rw [sub_mul] at he
      have u := D.prod ha h
      exact sub_add_cancel (D.t ^ (n+1) * b) (a*b) ▸
        add_mem (D.mono (show n+1+r ≤ m+(n+1) by omega) he)
                (D.mono (show n+(m+1) ≤ m+(n+1) by omega) u)
    exact ih (D.deshift q)

theorem leading (ha : a ∈ D.V n) : D.Exact (D.t ^ (n+1) - a) (n+1) := by
  refine ⟨fun z ↦ ?_,sub_mem (D.power _) (D.mono (Nat.le_succ _) ha),?_⟩
  · rw [← sub_eq_zero.mp z,pow_succ] at ha
    have b : D.t ∈ D.V 0 := D.deshift (m:=n) (by simpa using ha)
    exact one_ne_zero (D.sep (a:=1) (by simpa using b))
  · intro b r e
    obtain ⟨m,hm⟩ := D.full b
    exact D.reverse hm ha e

variable {D}

theorem Exact.product {b : A} (ha : D.Exact a n) (hb : D.Exact b m) :
    D.Exact (a*b) (n+m) := by
  refine ⟨mul_ne_zero ha.ne hb.ne,D.prod ha.mem hb.mem,?_⟩
  intro c r h
  rw [mul_assoc,add_assoc] at h
  exact hb.cancel (ha.cancel h)

theorem Exact.cut (ha : D.Exact a n) (m : ℕ) :
    D.cut (principal a) (n+m) = times a (D.V m) := by
  apply le_antisymm _ (D.times_le ha.mem _)
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (D.cut_iff.mp hx).2
  exact mem_times.mpr ⟨b,ha.cancel hx.1,rfl⟩

theorem Exact.index (ha : D.Exact a n) : degree k (principal a) = n*D.d := by
  have ne : principal a ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha.ne
  haveI := D.quotient_finite ne
  obtain ⟨s,r⟩ := D.eventually_regular
  obtain ⟨m,hm⟩ := D.exists_balance (principal a)
  let u := s+m
  have h := D.rank_exact (hm (n+u) (by unfold u; omega))
  unfold dim at h
  rw [ha.cut,rank_times ha.ne,add_comm n u,r.growth (show s ≤ u by unfold u; omega)] at h
  change degree k (principal a) + D.size u = D.size u + n*D.d at h
  omega

end Series
end RR

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedUDivide
section



/-! # Cancellation and one-dimensional steps for ideals of a Dedekind domain -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W : Submodule k A} {I J : Ideal A}

variable [IsDedekindDomain A]

theorem cancel_le {I J H : Ideal A} (h : H ≠ ⊥) :
    H*I ≤ H*J ↔ I ≤ J := by
  rw [← Ideal.dvd_iff_le,← Ideal.dvd_iff_le,mul_dvd_mul_iff_left h]

theorem prime_step {P : Ideal A} (hp : Prime P) (hI : I ≠ ⊥) {x : A}
    (hx : x ∈ I) (e : x ∉ I*P) : principal x ⊔ I*P = I := by
  have sub : principal x ⊔ I*P ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx) Ideal.mul_le_right
  obtain ⟨B,hB⟩ := Ideal.dvd_iff_le.mpr sub
  have ule : I*P ≤ I*B := hB ▸ le_sup_right
  have v : P ≤ B := (cancel_le hI).mp ule
  have ne : B ≠ P := by
    rintro rfl
    apply e
    rw [← hB]
    exact (show principal x ≤ principal x ⊔ I*B from le_sup_left) (show x ∈ principal x from Ideal.mem_span_singleton.mpr dvd_rfl)
  obtain ⟨Q,hQ⟩ := Ideal.dvd_iff_le.mpr v
  rcases hp.irreducible.isUnit_or_isUnit hQ with hb|hq
  · rw [hB,Ideal.isUnit_iff.mp hb,Ideal.mul_top]
  · apply False.elim (ne ?_)
    rw [hQ,Ideal.isUnit_iff.mp hq,Ideal.mul_top]

theorem prime_choice {P : Ideal A} (hp : Prime P) (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ∉ I*P ∧ principal x ⊔ I*P = I := by
  have lt : I*P < I := Ideal.dvdNotUnit_iff_lt.mp ⟨hI,P,hp.not_unit,rfl⟩
  obtain ⟨x,hx,e⟩ := SetLike.exists_of_lt lt
  exact ⟨x,hx,e,prime_step hp hI hx e⟩

theorem generator_kernel {P : Ideal A} (hI : I ≠ ⊥) {x : A}
    (hx : x ∈ I) (e : principal x ⊔ I*P = I) (b : A) :
    x*b ∈ I*P ↔ b ∈ P := by
  refine ⟨fun h ↦ ?_,Ideal.mul_mem_mul hx⟩
  have sub : I * principal b ≤ I*P := by
    conv_lhs => rw [← e]
    rw [Ideal.sup_mul,principal,principal,Ideal.span_singleton_mul_span_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h) Ideal.mul_le_right
  exact (cancel_le hI).mp sub (Ideal.mem_span_singleton.mpr dvd_rfl)

end RR

end BUFM.PositiveBG.Specialization.Approx
end

end
