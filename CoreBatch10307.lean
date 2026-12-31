import CoreBatch00748
import CoreBatch10284
import CoreBatch00349
import BUFM.RealOrigin
import CoreBatch10296
import CoreBatch00154
import CoreBatch10288
import CoreBatch00288
import CoreBatch00338
import CoreBatch00270
import CoreBatch10277
import CoreBatch00282


-- Positive.RealCyclotomic
section



/-! # The trace of a primitive root in the maximal real cyclotomic field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Dwork.Binary Avoidance PadicInt
namespace SinglePlace

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {m p : ℕ} [Fact m.Prime] [Fact p.Prime]
    {C : AlgebraicField F} {B : ℕ}

def RootTrace (m : ℕ) (K : Type u) [Field K] : Prop :=
  ∃ z : AlgebraicClosure K, IsPrimitiveRoot z m ∧
    ∃ a : K, algebraMap K _ a = z + z⁻¹

open IntermediateField InfiniteGalois

theorem trace_root (h : ∀ g, epsBar K m g ^ 2 = 1) : RootTrace m K := by
  have hm : m.Prime := Fact.out
  haveI hh : Fact (m^1).Prime := ⟨by rwa [pow_one]⟩
  haveI hl : Fact (1 < m^1) := ⟨hh.out.one_lt⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (m^1)
  have hn : z ≠ 0 := hz.ne_zero hh.out.ne_zero
  refine ⟨z,by simpa only [pow_one] using hz,IntermediateField.mem_bot.mp ?_⟩
  rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
  intro g _
  let a := MulSemiringAction.toRingAut (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (AlgebraicClosure K) g
  let k := toZModPow 1 (epsilon K m g).val
  have e : g z = z^k.val :=
    CyclotomicCharacter.spec m a z (n := 1) hz.pow_eq_one
  have ht : k^2 = 1 := by
    change (epsBar K m g).val^2 = 1
    rw [← Units.val_pow_eq_pow_val,h,Units.val_one]
  rw [map_add,map_inv₀,e]
  rcases sq_eq_one_iff.mp ht with h₁|h₁
  · rw [h₁,ZMod.val_one,pow_one]
  have he : z^k.val = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [h₁,ZMod.val_neg_of_ne_zero,ZMod.val_one,← pow_succ,Nat.sub_add_cancel hh.out.pos,hz.pow_eq_one]
  rw [he,inv_inv,add_comm]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealResidueDegree
section



/-! # Residue fields of real cyclotomic coefficients and the factor two -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Dwork.Binary Avoidance PadicInt
namespace SinglePlace

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {m p : ℕ} [Fact m.Prime] [Fact p.Prime]
    {C : AlgebraicField F} {B : ℕ}

variable {k k' : Type u} [Field k] [Field k'] [Finite k] [Finite k'] [CharP k p] [CharP k' p]
    {e d : ℕ}

omit [Fact m.Prime] [Fact p.Prime] [CharP k p] [Finite k] in
theorem two_roots {x y : k} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y + y⁻¹ = x + x⁻¹) : y = x ∨ y = x⁻¹ := by
  have he : (y-x) * (y-x⁻¹) = 0 := by
    calc
      _ = y * ((y + y⁻¹) - (x + x⁻¹)) := by
        rw [mul_sub y,mul_add y,mul_inv_cancel₀ hy]
        have hh := mul_inv_cancel₀ hx
        linear_combination hh
      _ = 0 := by rw [h,sub_self,mul_zero]
  simpa only [mul_eq_zero,sub_eq_zero] using he

omit [Fact m.Prime] [Fact p.Prime] [CharP k p] [Finite k] in
theorem root_power {x : k} (hx : x ≠ 0) (n : ℕ) (h : x^n + (x^n)⁻¹ = x + x⁻¹) :
    x^(n*n) = x := by
  rw [pow_mul]
  rcases two_roots hx (pow_ne_zero n hx) h with he|he
  · rw [he,he]
  rw [he,inv_pow,he,inv_inv]

theorem residue_order (h : RootTrace m k) (he : Nat.card k = p^e) :
    orderOf (p : ZMod m) ∣ 2*e := by
  obtain ⟨z,hz,a,ha⟩ := h
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at he
  have hp : 1 ≤ p^(2*e) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hn := hz.ne_zero (Fact.out : m.Prime).ne_zero
  have hf : (z + z⁻¹) ^ (p^e) = z + z⁻¹ := by rw [← ha,← map_pow,← he,FiniteField.pow_card]
  rw [add_pow_char_pow,inv_pow] at hf
  have hh : z^(p^(2*e)) = z := by rw [two_mul,pow_add]; exact root_power hn _ hf
  have hu : z^(p^(2*e)-1) = 1 := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ,Nat.sub_add_cancel hp,hh,one_mul]
  rw [orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow,← Nat.cast_one (R := ZMod m),
    ZMod.natCast_eq_natCast_iff,Nat.ModEq.comm,Nat.modEq_iff_dvd' hp]
  exact (hz.pow_eq_one_iff_dvd _).mp hu

omit [Finite k] in
theorem coefficient_inclusion (hd : Nat.card k = p^d) (h : RootTrace m k')
    (hm : 2*d ∣ orderOf (p : ZMod m)) : Nonempty (k →+* k') := by
  letI := Fintype.ofFinite k'
  obtain ⟨e,_,he⟩ := FiniteField.card k' p
  have hh : Nat.card k' = p^e.val := (Nat.card_eq_fintype_card).trans he
  exact Dwork.field_inclusion hd hh e.property.ne'
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hm.trans (residue_order h hh)))

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealTraceAvoidance
section



/-! # Disjointness of the real cyclotomic base from a prescribed finite field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Dwork.Binary Avoidance PadicInt
namespace SinglePlace

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {m p : ℕ} [Fact m.Prime] [Fact p.Prime]
    {C : AlgebraicField F} {B : ℕ}

def traceSubgroup (F : Type u) [Field F] (m : ℕ) [Fact m.Prime] : Subgroup (GK F) :=
  ((powMonoidHom 2).comp (epsBar F m)).ker

omit [NumberField F] in
theorem contains_residual : (epsBar F m).ker ≤ traceSubgroup F m := by
  intro g hg
  change epsBar F m g ^ 2 = 1
  rw [MonoidHom.mem_ker.mp hg,one_pow]

theorem real_avoid (hF : finrank ℚ F = 1) (a : RationalInertia.{u})
    (h : (FieldView.identity F).Quiet C B) (hm : B < m) (hne : m ≠ 2) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (W : FieldView F K),
      RealBase K ∧ RootTrace m K ∧ W.subfield.fieldRange ⊓ C = ⊥ := by
  haveI := top_group (K := F)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ,c,hc⟩ := real_degree_one hF
  obtain ⟨Y⟩ := realization (Subgroup.isOpen_mono contains_residual
    (FieldView.open_residual F m))
  refine ⟨Y.E,Y.fieldE,Y.num,Y.alg,Y.view,Y.view.real_of_conjugates hF hc ?_,
    trace_root ?_,Y.view.field_intersection ?_⟩
  · intro g
    rw [Y.image]
    change epsBar F m (g⁻¹*c*g)^2 = 1
    rw [map_mul,map_mul,map_inv,mul_comm _ (epsBar F m c),mul_assoc,inv_mul_cancel,
      mul_one,← map_pow,pow_two,hc.square,map_one]
  · intro g
    have hy : Y.view.emb g ∈ traceSubgroup F m := Y.image.le ⟨g,rfl⟩
    change epsBar F m (Y.view.emb g)^2 = 1 at hy
    rwa [epsBar_view] at hy
  intro g
  obtain ⟨y,hy,he,_⟩ := (FieldView.identity F).away_inertia hF a
    (fun v hv ↦ h v (hv.symm ▸ hm)) hne g
  have hu : g*(show GK F from y)⁻¹ ∈ Y.view.emb.range := by
    rw [Y.image]
    exact contains_residual (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel]))
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,y,hy,by rw [hx,inv_mul_cancel_right]⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealPencilInputs
section





/-! # Independent arithmetic and geometric inputs for the odd-prime pencil -/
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

open Isometries
variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {A : Curves.Valuation.{u} p} {D : Curves.Valuation.{u} ℓ} [CharZero A.D] [CharZero D.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {F : Type u} [Field F] [NumberField F] [Algebra F K] [CharP k p]
    {W : FieldView F K} {s : GK F →* GL ι k} {P : GL ι k}
    {C : AlgebraicField F}


/-- Rank-one arithmetic data for the character construction of
BLGGT pp. 547--548. The field K and the required congruence are fixed
before the auxiliary prime is chosen. -/
def RankOneSupply.{a} : Prop :=
  ∀ {K ι : Type a} [Field K] [NumberField K] [Fintype ι], RealBase K →
    0 < Fintype.card ι → Even (Fintype.card ι) → ∀ (m B : ℕ), 0 < m →
      ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), B < ℓ ∧ m ∣ ℓ-1 ∧ Nonempty (Induction.Character ℓ K ι)

/-- The real Dwork sheaves with no auxiliary representation chosen. -/
inductive RealDwork (p ℓ m : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (R : RealParameters.{u}) (U : Parameters.{u}) : Prop
  | systems (A : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ)
    [CharZero A.D] [CharZero D.D] (hA : RootTrace m (ResidueField A.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies) (H : RealSystems π ι A D) (hc : H.Locus R U Z)

def RealSheaves (R : RealParameters.{u}) (U : Parameters.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → RealDwork p ℓ m K ι R U

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AlternatingSystems
section



/-! # Uniform real systems from symplectic monodromy and a common coefficient comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

inductive Actions (p ℓ m : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (R : RealParameters.{u}) (U : Parameters.{u}) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Sheaf π ι V) (S' : Sheaf π ι W)
    (full : Full π S.bar S.matrix S'.bar S'.matrix) (hc : S.OnLine S' Z R U)

def Families (R : RealParameters.{u}) (U : Parameters.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → Actions p ℓ m K ι R U

theorem Families.real (h : Families R U) : RealSheaves R U := by
  intro p ℓ m _ _ _ K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases h hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hc =>
    exact .systems V W hV π hπ Z hZ (S.systems S' full) (hc.locus full)

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.ProjectedRealSystems
section



/-! # Real pencil input using the geometric projector on each coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

inductive ProjectedActions (p ℓ m : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (R : RealParameters.{u}) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Sheaf π ι V) (S' : Sheaf π ι W)
    (full : Full π S.bar S.matrix S'.bar S'.matrix) (hc : S.ProjectedLine S' Z R)

def ProjectedFamilies (R : RealParameters.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → ProjectedActions p ℓ m K ι R

theorem ProjectedFamilies.real (h : ProjectedFamilies R) (B : Parameters.{u}) :
    Families R (Hodge.parameters (adicParameters B)) := by
  intro p ℓ m _ _ _ K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases h hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hc =>
    obtain ⟨hs⟩ := hc.onLine (by omega) B
    exact .sheaves V W hV π hπ Z hZ S S' full hs

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealGeometricFamilies
section




/-! # Real specializations from separate primewise formulas -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

inductive GeometricActions (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (R : RealParameters.{u}) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Sheaf π ι V) (S' : Sheaf π ι W)
    (full : Full π S.bar S.matrix S'.bar S'.matrix) {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (h₁ : S.Lefschetz Z hω a) (h₂ : S'.Lefschetz Z hω b) (hl : S'.Local Z R)

def GeometricFamilies (R : RealParameters.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → GeometricActions p ℓ m K ι R

theorem GeometricFamilies.projected (h : GeometricFamilies R) : ProjectedFamilies R := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  have h' : Fintype.card ι + 2 < m := by
    obtain ⟨d,hd⟩ := im.out.odd_of_ne_two (by omega)
    obtain ⟨c,hc⟩ := he
    omega
  cases h hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv h₁ h₂ ht =>
    exact .sheaves V W hV π hπ Z hZ S S' full (Sheaf.project h' hω hu hv h₁ h₂ ht)


end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.BuildRealPencil
section


/-! # A real base for the pencil with the specified residue embedding and avoidance -/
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

open Isometries
variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {A : Curves.Valuation.{u} p} {D : Curves.Valuation.{u} ℓ} [CharZero A.D] [CharZero D.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {F : Type u} [Field F] [NumberField F] [Algebra F K] [CharP k p]
    {W : FieldView F K} {s : GK F →* GL ι k} {P : GL ι k}
    {C : AlgebraicField F}


set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000

theorem even_pencils (a : RationalInertia.{u}) (h : RankOneSupply.{u})
    (r : Induction.Recognition R) (hv : R.invariant) (g : RealSheaves R U) :
    EvenPencils R U := by
  intro p hp hodd F _ _ hF ι k _ _ _ _ _ hn he C hc _
  letI := Fintype.ofFinite k
  obtain ⟨b,_,hb⟩ := FiniteField.card k p
  obtain ⟨B,hB⟩ := (FieldView.identity F).quiet_bound hc
  have hb' : 0 < 2*b.val := Nat.mul_pos (by decide) b.property
  obtain ⟨m,hm,h₀,h₁⟩ := Dwork.Primitive.multiple hp.out.one_lt hb'
    (B + Fintype.card ι + p + 2)
  haveI : Fact m.Prime := ⟨hm⟩
  obtain ⟨K,_,_,_,W,hK,hw,hW⟩ := real_avoid (m := m) hF a hB (by omega) (by omega)
  obtain ⟨ℓ,_,hl,hm',⟨t⟩⟩ := h (ι := ι) hK hn he m (p + 2*(Fintype.card ι+1)) hm.pos
  have hp' : 2 < p := lt_of_le_of_ne hp.out.two_le hodd.symm
  have hpm : ¬ p ∣ m := by
    intro hd
    rcases (Nat.dvd_prime hm).mp hd with h|h <;> omega
  have hℓ : p ≠ ℓ := by omega
  have h' := g hp' (ℓ := ℓ) (by omega) hℓ (by omega) (by omega) hpm hm' hn he hK hw
  cases h' with
  | systems A D hA π hπ Z hZ H hc' =>
    have hk : Nat.card k = p^b.val := Nat.card_eq_fintype_card.trans hb
    obtain ⟨f⟩ := coefficient_inclusion hk hA h₁
    exact H.assemble r hv hc' hπ hZ hK hW (by omega) hℓ hpm f he hn t

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DimensionOfTheCoefficientAlgebra
section


/-! # Multiplicity of the coefficient algebra in any positive rank -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {Φ : Matrix (Fin n) (Fin n) F} {P : Period B ν} {D : P.Compatible Φ}
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}
namespace CrystalBasis
variable (X : CrystalBasis P D)

theorem coefficient_dimension (hn : 0 < n) :
    finrank P.K X.R = Fintype.card (S × P.J) := by
  have h := Spectral.Ambient.multiplicity D ⊤ D.X.all
  rw [finrank_top,finrank_top,X.b.finrank_eq,finrank_pi_fintype,finrank_pi,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  apply Nat.eq_of_mul_eq_mul_right hn
  rwa [Nat.mul_comm]

omit [DecidableEq ι] in
theorem transfer_dimension (hι : Fintype.card ι = n)
    {C : Submodule P.K P.V} {U : Submodule F (Fin n → F)}
    {V : Submodule F (ι → F)} (hc : D.X.corresponds C U)
    (h : finrank P.K C = finrank P.K X.R * finrank F V) :
    finrank F V = finrank F U := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · have hv := V.finrank_le
    have hu := U.finrank_le
    rw [finrank_pi,hι,hn] at hv
    rw [finrank_pi,Fintype.card_fin] at hu
    exact (Nat.eq_zero_of_le_zero hv).trans (Nat.eq_zero_of_le_zero (hu.trans hn.le)).symm
  haveI := P.labels
  rw [X.coefficient_dimension hn] at h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos
    (h.symm.trans (Spectral.Ambient.multiplicity D _ hc))

end CrystalBasis

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AnInverseOnCrystallineSubobjects
section



/-! # Crystalline inverse functor on all coefficient subobjects -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {Φ : Matrix (Fin n) (Fin n) F} {P : Period B ν} {D : P.Compatible Φ}
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}
namespace CrystalBasis
variable (X : CrystalBasis P D)

/-- The inverse in the crystalline equivalence on the subobjects of the
given realization. Dimensions before and after restriction of scalars
are compared over the unramified base. -/
structure Inverse (X : CrystalBasis P D) (r : G →* Matrix ι ι F) where
  image : ∀ C : Submodule P.K P.V, X.closed C → P.forget.WeaklyAdmissible C →
    Submodule F (ι → F)
  rank : ∀ (C : Submodule P.K P.V) a b, finrank P.K C = finrank P.K X.R * finrank F (image C a b)
  mono : ∀ C a b C' a' b', C ≤ C' → image C a b ≤ image C' a' b'
  stable : ∀ C a b, Weil.Stable r (image C a b)

variable (hw : P.forget.WeaklyAdmissible ⊤)

def comparison (X : CrystalBasis P D) (hw : P.forget.WeaklyAdmissible ⊤) :
    UnderlyingComparison B ν Φ 0 (fun _ (_ : PUnit.{u+1}) ↦ 1) where
  P := P
  ambient := hw
  sub _ h := RationalFrame.part (K := P.K) (V := P.V) X.b h.selected.choose
  coord := D
  stable _ h := X.stable_part h.selected.choose
  descent _ h := by
    have e := X.split h.selected.choose
    rwa [h.selected.choose_spec] at e

def periods (Z : X.Inverse r) (hι : Fintype.card ι = n) :
    ExactPeriods (X.comparison hw) r (fun _ _ _ ↦ True) where
  image _ h a := Z.image _ (X.closed_part h.selected.choose) a
  rank U h a := X.transfer_dimension hι ((X.comparison hw).descent U h)
    (Z.rank _ (X.closed_part h.selected.choose) a)
  mono _ _ _ _ _ _ h := Z.mono _ _ _ _ _ _ h
  stable _ h a := Z.stable _ (X.closed_part h.selected.choose) a
  line _ _ _ _ _ _ _ _ _ _ _ _ := trivial

end CrystalBasis

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCoefficientActionAndOneComponent
section



/-! # A finite coefficient algebra and comparison on one unramified component -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates

/-- The algebra R is the tensor product of the maximal unramified
subfield with a finite coefficient field E containing its conjugates.
The comparison uses the given Frobenius eigenbasis at one embedding.
For the other embeddings it evaluates coordinates after iterating
absolute Frobenius to reach that component. -/
structure Component (P : Period B ν) (D : P.Compatible (diag n a)) where
  R : Type u
  [ring : CommRing R]
  [alg : Algebra P.K R]
  [finite : FiniteDimensional P.K R]
  [action : Module R P.V]
  E : Type u
  [field : Field E]
  θ : R ≃+* (Fin P.f → E)
  z : P.V → Fin n → E
  eval : S × P.J → R →+* F
  split : (F ⊗[P.K] R) ≃ₗ[F] (S × P.J) → F
  pure : ∀ y i, split (1 ⊗ₜ[P.K] y) i = eval i y
  coordinates : ∀ x i j, D.X.c (1 ⊗ₜ[P.K] x) i j = eval i (tuple θ P.φ z x j)
  scalars : ∀ (r : R) x i j, D.X.c (1 ⊗ₜ[P.K] (r • x)) i j =
    eval i r * D.X.c (1 ⊗ₜ[P.K] x) i j
  one : P.k = 1
  monodromy : P.monodromy = 0

attribute [instance] Component.ring Component.alg Component.finite Component.action Component.field

namespace Component
variable (X : Component P D)

omit [Fintype S] in
theorem detect {r s : X.R} (h : ∀ i, X.eval i r = X.eval i s) : r = s := by
  apply Components.detect (K:=P.K) (F:=F)
  apply X.split.injective
  funext i
  rw [X.pure,X.pure,h]

def basis : P.V ≃ₗ[P.K] Fin n → X.R :=
  Components.basis D.X.c X.split (tuple X.θ P.φ X.z)
    (fun x i j ↦ (X.coordinates x i j).trans (X.pure _ _).symm)

theorem evaluates (x : P.V) (i : S × P.J) (j : Fin n) :
    D.X.c (1 ⊗ₜ[P.K] x) i j = X.eval i (X.basis x j) :=
  X.coordinates x i j

theorem action_apply (r : X.R) (x : P.V) : X.basis (r • x) = r • X.basis x := by
  funext j
  apply X.detect
  intro i
  rw [← X.evaluates,X.scalars,Pi.smul_apply,smul_eq_mul,map_mul,X.evaluates]

end Component

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DiagonalizationBeforeCoefficientExtension
section



/-! # Diagonalizing the absolute Frobenius over the original coefficient algebra -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)

def coefficient (j : Fin n) : X.R :=
  X.basis (P.t (X.basis.symm (fun _ ↦ 1))) j

theorem after_extension (x : P.V) (j : Fin n) (i : S × P.J) :
    X.eval i (X.basis (P.t x) j) =
      Spectral.powered D.X a i j * X.eval i (X.basis x j) := by
  rw [← X.evaluates,← X.evaluates,← LinearMap.baseChange_tmul,Spectral.entry]

theorem eigenvalue (j : Fin n) (i : S × P.J) :
    X.eval i (X.coefficient j) = Spectral.powered D.X a i j := by
  rw [coefficient,X.after_extension,X.basis.apply_symm_apply,map_one,mul_one]

theorem residue_power (j : Fin n) (x : P.V) :
    X.basis (P.φ^[P.f] x) j = X.coefficient j * X.basis x j := by
  have ht := P.power x
  rw [X.one,mul_one] at ht
  apply X.detect
  intro i
  rw [← ht,X.after_extension,map_mul,X.eigenvalue]

def crystal : CrystalBasis P D := by
  letI : NeZero P.f := ⟨P.residue.ne'⟩
  exact {
    R := X.R
    b := X.basis
    σ := rotate X.θ
    d := fun j ↦ transition X.θ (X.coefficient j)
    frobenius := fun x j ↦ transport X.θ P.φ X.z j (X.coefficient j) (X.residue_power j) x
    monodromy := X.monodromy
    eval := X.eval
    coordinates := X.evaluates
  }

end Component

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.CrystallineSubobjectsWithCoefficients
section


/-! # Applying the inverse crystalline functor with the original scalar action -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}

def invariant (C : Submodule P.K P.V) : Prop := ∀ r : X.R, ∀ x ∈ C, r • x ∈ C

theorem invariant_of_closed {C : Submodule P.K P.V} (h : X.crystal.closed C) :
    X.invariant C := by
  intro u x hx
  have e : X.basis.symm (u • X.basis x) ∈ C := h u x hx
  rwa [← X.action_apply,X.basis.symm_apply_apply] at e

/-- The inverse functor for weakly admissible subobjects over the
coefficient field. No coordinate basis is used to specify invariance. -/
structure Inverse (X : Component P D) (r : G →* Matrix ι ι F) where
  image : ∀ C : Submodule P.K P.V, X.invariant C → P.forget.WeaklyAdmissible C →
    Submodule F (ι → F)
  rank : ∀ (C : Submodule P.K P.V) a b, finrank P.K C = finrank P.K X.R * finrank F (image C a b)
  mono : ∀ C a b C' a' b', C ≤ C' → image C a b ≤ image C' a' b'
  stable : ∀ C a b, Weil.Stable r (image C a b)

def Inverse.crystal {X : Component P D} (Y : X.Inverse r) : X.crystal.Inverse r where
  image C u h := Y.image C (X.invariant_of_closed u) h
  rank C u h := Y.rank C (X.invariant_of_closed u) h
  mono _ _ _ _ _ _ h := Y.mono _ _ _ _ _ _ h
  stable C u h := Y.stable C (X.invariant_of_closed u) h

end Component

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCrystallineEquivalenceOverFiniteCoefficients
section



/-! # Subobjects in the crystalline equivalence before extending coefficients -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}

abbrev admissible :=
  {C : Submodule P.K P.V // X.invariant C ∧ P.forget.WeaklyAdmissible C}

/-- The equivalence over the finite coefficient field, restricted to
the partially ordered sets of subobjects of the two realizations. -/
structure Correspondence (X : Component P D) (r : G →* Matrix ι ι F) where
  [inc : Algebra X.E F]
  s : G →* Matrix ι ι X.E
  realizes : ∀ g, (algebraMap X.E F).mapMatrix (s g) = r g
  objects : X.admissible ≃o {V : Submodule X.E (ι → X.E) // Weil.Stable s V}
  dimension : ∀ C : X.admissible, finrank P.K C.val =
    finrank P.K X.R * finrank X.E (objects C).val

def Correspondence.inverse {X : Component P D} (Y : X.Correspondence r) : X.Inverse r := by
  letI := Y.inc
  exact {
    image C a b := FiniteCoefficients.extend F (Y.objects ⟨C,a,b⟩).val
    rank C a b := by
      rw [FiniteCoefficients.rank]
      exact Y.dimension ⟨C,a,b⟩
    mono C a b C' a' b' h := FiniteCoefficients.mono F
      (show Y.objects ⟨C,a,b⟩ ≤ Y.objects ⟨C',a',b'⟩ from Y.objects.monotone h)
    stable C a b := FiniteCoefficients.stable Y.realizes (Y.objects ⟨C,a,b⟩).property
  }

end Component

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCrystallineSubobjectsBeforeNormalizingTheirDegrees
section



/-! # The crystalline equivalence on subobjects before normalizing the degrees -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}

abbrev gradedAdmissible (p : ℕ) :=
  {C : Submodule P.K P.V // X.invariant C ∧ P.weakAt p C}

/-- The equivalence over the finite coefficient field, restricted to
the partially ordered sets of subobjects of the two realizations. -/
structure Graded (X : Component P D) (p : ℕ) (r : G →* Matrix ι ι F) where
  [inc : Algebra X.E F]
  s : G →* Matrix ι ι X.E
  realizes : ∀ g, (algebraMap X.E F).mapMatrix (s g) = r g
  objects : X.gradedAdmissible p ≃o {V : Submodule X.E (ι → X.E) // Weil.Stable s V}
  dimension : ∀ C : X.gradedAdmissible p, finrank P.K C.val =
    finrank P.K X.R * finrank X.E (objects C).val

def Graded.comparison {X : Component P D} {p : ℕ} (Y : X.Graded p r) (h : q = p ^ P.f) : X.Correspondence r := by
  letI := Y.inc
  exact {
    s := Y.s
    realizes := Y.realizes
    objects := (P.objectsAt h X.invariant).trans Y.objects
    dimension C := Y.dimension (P.objectsAt h X.invariant C)
  }

end Component

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RealFrameFromCharacter
section



/-! # Coordinates for the real summand obtained from a single character space -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Middle
open Matrix Module Control.Adeles.Pieces Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {E V ι α : Type u} [Field E] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}

namespace Reversal
variable (R : Reversal ρ χ) (j : (ι → E) ≃ₗ[E] Diamond.weight (linear ρ) χ)

def column := LinearMap.toMatrix' ((Diamond.weight (linear ρ) χ).subtype.comp j.toLinearMap)

omit [Fintype α] in
theorem column_val (x : ι → E) : column j *ᵥ x = (j x).val := by
  rw [column,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rfl

def inclusion := (1 + R.J) * column j

omit [Fintype α] in
theorem inclusion_val (x : ι → E) :
    R.inclusion j *ᵥ x = (j x).val + R.J *ᵥ (j x).val := by
  rw [inclusion,← mulVec_mulVec,add_mulVec,one_mulVec,column_val]

def retract := LinearMap.toMatrix' (j.symm.toLinearMap.comp
  (((cut ρ χ).toLin'.codRestrict (Diamond.weight (linear ρ) χ) (cut_image ρ χ)).comp
    R.idempotent.toLin'))

omit [Fintype ι] [DecidableEq ι] in
theorem coord (x : V → E) :
    (j (R.retract j *ᵥ x)).val = cut ρ χ *ᵥ (R.idempotent *ᵥ x) := by
  rw [retract,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  change (j (j.symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable [CharZero E]

theorem first {x : V → E} (h : x ∈ Diamond.weight (linear ρ) χ) :
    cut ρ χ *ᵥ (x + R.J *ᵥ x) = x := by
  rw [mulVec_add,cut_fixed h,cut_applied,Diamond.vanishes R.distinct.symm (R.reverse_mem h),
    add_zero]

theorem both (x : V → E) : R.inclusion j *ᵥ (R.retract j *ᵥ x) = R.idempotent *ᵥ x := by
  rw [R.inclusion_val,R.coord]
  obtain ⟨y,hy,he⟩ := R.image x
  rw [he,R.first hy]

theorem inverse_on_image (x : ι → E) : R.retract j *ᵥ (R.inclusion j *ᵥ x) = x := by
  apply j.injective
  apply Subtype.ext
  rw [R.coord,R.fixed_point (show R.fixed (R.inclusion j *ᵥ x) from
    ⟨_,(j x).property,R.inclusion_val j x⟩),R.inclusion_val,R.first (j x).property]

def frame : Frame R.idempotent ι where
  U := R.inclusion j
  L := R.retract j
  ul := Matrix.ext_of_mulVec_single fun i ↦ by rw [← mulVec_mulVec,R.both j]
  lu := Matrix.ext_of_mulVec_single fun i ↦ by rw [← mulVec_mulVec,R.inverse_on_image j,one_mulVec]

end Reversal
end BUFM.PositiveBG.SinglePlace.Middle

end
end
