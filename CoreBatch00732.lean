import CoreBatch00726
import BUFM.FrobeniusOrder
import BUFM.SelectedUnits
import BUFM.FirstLayer
import CoreBatch00191
import CoreBatch00229
import BUFM.InertiaFiniteAway
import CoreBatch00128
import BUFM.AbsoluteCM
import CoreBatch00263
import BUFM.SignedExtension


-- Positive.SteinbergModel
section


/-! # One auxiliary Steinberg place before the final base change -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking SingleBlock Primes.Catalogue
open Matrix Primes.Catalogue.FullSpace
variable {ι M O : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Field M] [NumberField M] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {s : GK M →* GL ι O} {p : ℕ} [Fact p.Prime]

/-- The semisimple Galois realization is compared with the given
lattice only by its character. The parameter is at a place away from p. -/
structure SteinbergModel (p : ℕ) [Fact p.Prime] (s : GK M →* GL ι O) : Prop where
  reductions : ∀ n, IsLocallyConstant (modLevel s n)
  realize : ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k)
      (j : O →+* k) (r : GK M →* GL ι k), Semisimple r.range ∧
      Nonempty (Parameter r (epsilon M p).ker) ∧
      ∀ x, ((GeneralLinearGroup.map j (s x)).val).trace = (r x).val.trace

variable [Fintype (Cells (fun _ _ : ι ↦ True))]

abbrev Reservation (p : ℕ) [Fact p.Prime] (s : GK M →* GL ι O) :=
  SingleBlock.Control p (fun _ _ : ι ↦ True) s

theorem SteinbergModel.reserve (a : SteinbergModel p s) (E : Arithmetic.{u}) :
    Nonempty (Reservation p s) := by
  obtain ⟨k,_,_,_,j,r,hs,⟨Z⟩,ht⟩ := a.realize
  let T := (GeneralLinearGroup.map j).comp s
  obtain ⟨hT,⟨B⟩⟩ := Z.same E.fields.endDensity hs (s := T) ht
  exact SingleBlock.control E.fields.endDensity hT B (f := j) (fun _ ↦ rfl)
    (fun _ _ ↦ trivial) a.reductions

end BUFM.PositiveBG

end
end


-- Positive.CyclotomicReserve
section





/-! # Choosing the cyclotomic precision before the old residue degrees -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking SingleBlock Primes.Catalogue
open Matrix Primes.Catalogue.FullSpace
variable {ι M O : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Field M] [NumberField M] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {s : GK M →* GL ι O} {p : ℕ} [Fact p.Prime]

omit [NumberField M] in
theorem reserve_character [CharZero M] (p : ℕ) [Fact p.Prime] (h : Chebotarev M) :
    ∃ b, ∃ x, ¬ (p : ℤ_[p])^(b+1) ∣ cyclotomic M p x - 1 := by
  obtain ⟨z,_,hz,_⟩ := h.at_element (1 : GK M →* ULift.{u} Unit)
    (IsLocallyConstant.const _) 1 Set.finite_empty (Set.finite_singleton p)
  have hn : cyclotomic M p z.φ ≠ 1 := by
    intro he
    have hu : (norm z.v : ℤ_[p]) = 1 := (frobenius_law M p z hz).symm.trans he
    exact norm_ne_one z.v (by exact_mod_cast hu)
  refine ⟨(cyclotomic M p z.φ - 1).valuation,z.φ,?_⟩
  rw [Induction.dvd_valuation (sub_ne_zero.mpr hn)]
  omega

variable [Fintype (Cells (fun _ _ : ι ↦ True))]
    {K : Type u} [Field K] [NumberField K] [Algebra M K]
    {Y : FieldView M K} (C : Reservation p s)

omit [Nonempty ι] [NumberField M] in
theorem preserves_character (hd : Y.subfield.fieldRange ⊓ C.avoid = ⊥) (x : GK M) :
    ∃ y, cyclotomic K p y = cyclotomic M p x := by
  obtain ⟨y,_,_,_,he⟩ := C.kept K Y hd x
  exact ⟨y,congrArg Units.val he⟩

end BUFM.PositiveBG

end
end


-- Positive.SteinbergTransfer
section


/-! # Minor and Zariski regularity after disjoint specialization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking SingleBlock Primes.Catalogue
open Matrix Primes.Catalogue.FullSpace
variable {ι M O : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Field M] [NumberField M] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {s : GK M →* GL ι O} {p : ℕ} [Fact p.Prime]

variable [Fintype (Cells (fun _ _ : ι ↦ True))]
    {F K Z T R : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra M K] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry (fun _ _ : ι ↦ True) Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {V : FieldView F K} {Y : FieldView M K}

/-- Only a finite avoided field, congruences and restriction of the
integral matrices are required from the final field choice. -/
structure Restriction (V : FieldView F K) (Y : FieldView M K)
    (ρ : GK F →* Point d ν) (C : Reservation p s)
    (U : Catalogue S T) (t : GK F →* Point e χ) (r : Reps U ι O) : Prop where
  disjoint : Y.subfield.fieldRange ⊓ C.avoid = ⊥
  positive : Positive V ρ
  restrict : ∀ y, (t (V.emb y)).mat = s (Y.emb y)
  deep : ∀ (i : T) (x : U.oldGroup i) a b,
    ((r i x).val - 1) a b ∈ maximalIdeal O ^ C.n

variable {C : Reservation p s} {r : Reps U ι O}

theorem Restriction.transfer (a : Restriction V Y ρ C U t r) (h : SteinbergModel p s)
    (E : Arithmetic.{u}) (G : Primes.Ground U p ρ) (L : ExactLift ρ S t f) :
    MinorBound p U t r ∧
      Dense {x : (paired p (tag ρ)).ker | Discriminant.value (t x.val).mat.val ≠ 0} := by
  obtain ⟨k,_,_,_,j,w,hs,⟨Z⟩,ht⟩ := h.realize
  exact ⟨C.ground_minor G a.positive L a.restrict a.disjoint a.deep,
    dense_ground G a.positive a.restrict (groups_of_borel (E.charts p).borel)
      E.fields.endDensity Z hs (j := j) ht⟩

end BUFM.PositiveBG

end
end


-- Positive.InitialCharacters
section



/-! # Two cyclotomic witnesses on the totally real Galois group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking SingleBlock Primes.Catalogue
open Matrix Primes.Catalogue.FullSpace
variable {ι M O : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Field M] [NumberField M] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {s : GK M →* GL ι O} {p : ℕ} [Fact p.Prime]

variable [Fintype (Cells (fun _ _ : ι ↦ True))]
    {F K Z T R : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra M K] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry (fun _ _ : ι ↦ True) Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {V : FieldView F K} {Y : FieldView M K}

variable {C : Reservation p s} {r : Reps U ι O}
    (a : Restriction V Y ρ C U t r)

omit [Nonempty ι] [NumberField M] in
include a in
theorem Restriction.same_character (x : GK M) :
    ∃ g : GK F, cyclotomic F p g = cyclotomic M p x ∧ d.δ (tag ρ g) = 1 := by
  obtain ⟨y,hy⟩ := preserves_character C a.disjoint x
  exact ⟨V.emb y,(congrArg Units.val (V.cyclotomic p y)).trans hy,
    (a.positive _).mpr ⟨y,rfl⟩⟩

omit [Nonempty ι] [NumberField M] in
include a in
theorem Restriction.witness {b : ℕ}
    (hc : ∃ x, ¬ (p : ℤ_[p])^(b+1) ∣ cyclotomic M p x - 1) :
    CyclotomicWitness ρ p b := by
  obtain ⟨x,hx⟩ := hc
  obtain ⟨g,hg,hs⟩ := a.same_character x
  exact ⟨g,hs,hg.symm ▸ hx⟩

end BUFM.PositiveBG

end
end


-- Positive.FieldBounds
section


/-! # Keeping a prescribed cyclotomic level and the negative unit -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking SingleBlock Primes.Catalogue
open Matrix Primes.Catalogue.FullSpace
variable {ι M O : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Field M] [NumberField M] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {s : GK M →* GL ι O} {p : ℕ} [Fact p.Prime]

variable [Fintype (Cells (fun _ _ : ι ↦ True))]
    {F K Z T R : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra M K] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry (fun _ _ : ι ↦ True) Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {V : FieldView F K} {Y : FieldView M K}

/-- Both tests on cyclotomy are made before specifying the final local fields. -/
def CharacterBounds (M : Type u) [Field M] (p b : ℕ) [Fact p.Prime] :=
  (∃ x, ¬ (p : ℤ_[p])^(b+1) ∣ cyclotomic M p x - 1) ∧
  (p ≠ 2 → ∃ x, cyclotomic M p x = -1)

variable {C : Reservation p s} {r : Reps U ι O} {b : ℕ}

theorem choose_bounds (a : SteinbergModel p s) (E : Arithmetic.{u})
    (h : p ≠ 2 → ∃ x, cyclotomic M p x = -1) :
    ∃ (_ : Reservation p s) (b₀ : ℕ), ∀ b ≥ b₀, CharacterBounds M p b := by
  obtain ⟨C⟩ := a.reserve E
  obtain ⟨n,x,hx⟩ := reserve_character p (E.fields.split M)
  exact ⟨C,n,fun b hb ↦ ⟨⟨x,fun hd ↦ hx ((pow_dvd_pow _ (Nat.succ_le_succ hb)).trans hd)⟩,h⟩⟩

omit [Nonempty ι] [NumberField M] in
theorem Restriction.characters (a : Restriction V Y ρ C U t r) (hc : CharacterBounds M p b) :
    CyclotomicWitness ρ p b ∧ (p ≠ 2 → ∃ g, cyclotomic F p g = -1 ∧ d.δ (tag ρ g) = 1) := by
  refine ⟨a.witness hc.1,fun hp ↦ ?_⟩
  obtain ⟨x,hx⟩ := hc.2 hp
  obtain ⟨g,hg,hs⟩ := a.same_character x
  exact ⟨g,hg.trans hx,hs⟩

end BUFM.PositiveBG

end
end


-- Positive.ScaledFrobenius
section



/-! # The Frobenius polynomial of a scalar twist -/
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

open Polynomial

omit [CharZero k] in
theorem evaluation (A : Matrix ι ι k) (x : k) :
    A.charpoly.eval x = (x • (1 : Matrix ι ι k) - A).det := by
  rw [charpoly,eval_det,matPolyEquiv_charmatrix]
  simp
  congr 2
  ext i j
  by_cases e : i = j <;> simp [e,diagonal_apply,Matrix.one_apply]

omit [CharZero k] in
theorem eval_scale (c : kˣ) (A : Matrix ι ι k) (x : k) :
    (c.val • A).charpoly.eval x =
      c.val ^ Fintype.card ι * A.charpoly.eval (c.inv*x) := by
  rw [evaluation,evaluation,← det_smul,smul_sub,smul_smul,← mul_assoc,c.val_inv,one_mul]

theorem charpoly_scale (c : kˣ) (h : A.charpoly = B.charpoly) :
    (c.val • A).charpoly = (c.val • B).charpoly := by
  apply Polynomial.funext
  intro x
  rw [eval_scale,eval_scale,h]

theorem scaled_roots (c : kˣ) {a : k} {q : ℕ} {b : ι → ℕ}
    (h : A.charpoly = (diagonal fun i ↦ a * (q : k)^b i).charpoly) :
    (c.val • A).charpoly = (diagonal fun i ↦ (c.val * a) * (q : k)^b i).charpoly := by
  rw [charpoly_scale c h,← diagonal_smul]
  simp only [Pi.smul_def,smul_eq_mul,mul_assoc]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TwistInertiaBlock
section


/-! # A positive inertia power gives the same long block after a twist -/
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

omit [CharZero k] in
theorem twist_at {g : G} (h : χ g = 1) : twist r χ g = r g := by
  apply Units.ext
  change (χ g).val • (r g).val = (r g).val
  rw [h,Units.val_one,one_smul]

omit [CharZero k] in
theorem scale_conj (c : kˣ) (U V : GL ι k) :
    (scale c U)⁻¹ * V * scale c U = U⁻¹ * V * U := by
  apply Units.ext
  change (c.inv • U.inv) * V.val * (c.val • U.val) = U.inv * V.val * U.val
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,c.val_inv,one_smul]

omit [CharZero k] in
theorem tame_power (Z : Parameter r D) (m : ℕ) :
    (r Z.φ)⁻¹ * r (Z.u^m) * r Z.φ = r (Z.u^m)^Z.q := by
  have he := map_pow (MulAut.conj ((r Z.φ)⁻¹)) (r Z.u) m
  simp only [MulAut.conj_apply,inv_inv] at he
  rw [map_pow,he,Z.tame,pow_right_comm]

theorem twisted_parameter (Z : Parameter r D) {m : ℕ} (hm : 0 < m)
    (h : χ (Z.u^m) = 1) : Nonempty (Parameter (twist r χ) D) := by
  refine ⟨⟨Z.u^m,Z.φ,Z.q,Z.large,D.pow_mem Z.kernel m,?_,
    action ((twist r χ) (Z.u^m)) - 1,?_,?_,?_⟩⟩
  · rw [twist_at h]
    exact (scale_conj (χ Z.φ) _ _).trans (tame_power Z m)
  · rw [twist_at h,map_pow]
    exact Z.inertia_block.power hm
  · exact ⟨1,one_ne_zero,0,0,by simp⟩
  obtain ⟨a,ha,b,hb,he⟩ := Z.roots
  exact ⟨_,mul_ne_zero (χ Z.φ).ne_zero ha,b,hb,scaled_roots _ he⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TwistSemisimple
section


/-! # Preservation of semisimplicity under a scalar twist -/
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

omit [CharZero k] in
theorem keeps_scale (c : kˣ) (A : GL ι k) (W : Submodule k (ι → k)) :
    Keeps (scale c A) W ↔ Keeps A W := by
  constructor
  · intro h x hx
    have he := W.smul_mem c.inv (h x hx)
    change c.inv • ((c.val • A.val) *ᵥ x) ∈ W at he
    rw [smul_mulVec_assoc,smul_smul,c.inv_val,one_smul] at he
    exact he
  intro h x hx
  change (c.val • A.val) *ᵥ x ∈ W
  rw [smul_mulVec_assoc]
  exact W.smul_mem _ (h x hx)

omit [CharZero k] in
theorem twisted_invariant (χ : G →* kˣ) (W : Submodule k (ι → k)) :
    Invariant (twist r χ).range W ↔ Invariant r.range W := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact (keeps_scale _ _ _).mp (h _ ⟨x,rfl⟩)
  rintro h _ ⟨x,rfl⟩
  exact (keeps_scale _ _ _).mpr (h _ ⟨x,rfl⟩)

omit [CharZero k] in
theorem twisted_semisimple (h : Semisimple r.range) (χ : G →* kˣ) :
    Semisimple (twist r χ).range := by
  intro W hw
  obtain ⟨T,ht,he⟩ := h _ ((twisted_invariant χ W).mp hw)
  exact ⟨T,(twisted_invariant χ T).mpr ht,he⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TameMonodromy
section




/-! # From the logarithm of inertia to the auxiliary Steinberg parameter -/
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

/-- On a sufficiently small inertia subgroup the representation factors
through the tame coordinate. We only use its linear term and the order
of nilpotence of the monodromy operator. The Frobenius in z is arithmetic. -/
structure InertiaExpansion (T : GK K →* GL ι k) (z : Frobenius K) where
  U : Subgroup (GK K)
  inside : U ≤ inertia z.w
  t : U → k
  add : ∀ x y, t (x*y) = t x + t y
  moves : ∃ u : U, t u ≠ 0
  stable : ∀ u : U, ∃ v : U, v.val = z.φ * u.val * z.φ⁻¹ ∧ t v = (Primes.norm z.v : k) * t u
  factors : ∀ u v, t u = t v → T u.val = T v.val
  M : Module.End k (ι → k)
  expansion : ∀ u : U, ∃ m : ℕ, ∃ b : ℕ → k,
    action (T u.val) - 1 = t u • M + ∑ i ∈ Finset.range m, b i • M^(i+2)

structure TameLog (T : GK K →* GL ι k) (z : Frobenius K) extends InertiaExpansion T z where
  single : Long M

omit [NumberField K] [CharZero k] in
theorem TameLog.pow (L : TameLog T z) (u : L.U) (n : ℕ) : L.t (u^n) = (n:k) * L.t u := by
  induction n with
  | zero =>
    have h := L.add 1 1
    rw [one_mul] at h
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact (add_eq_left.mp h.symm)
  | succ n ih => rw [pow_succ,L.add,ih,Nat.cast_succ,add_mul,one_mul]

omit [NumberField K] [CharZero k] in
theorem TameLog.conjugation (L : TameLog T z) (u : L.U) :
    (T z.φ⁻¹)⁻¹ * T u.val * T z.φ⁻¹ = (T u.val)^(Primes.norm z.v) := by
  obtain ⟨v,hv,ht⟩ := L.stable u
  have hh := L.factors v (u^(Primes.norm z.v)) (by rw [ht,L.pow])
  rw [hv,Subgroup.coe_pow,map_mul,map_mul,map_pow] at hh
  rw [map_inv,inv_inv,← map_inv]
  exact hh

theorem TameLog.parameter [Nonempty ι] (L : TameLog T z) (hp : Primes.below z.v ≠ p) :
    Nonempty (Parameter T (epsilon K p).ker) := by
  obtain ⟨u,hu⟩ := L.moves
  obtain ⟨m,b,he⟩ := L.expansion u
  have hn := norm_gt_one z hp
  have hf := L.conjugation u
  have hb : SingleBlock.Block (T u.val) := by
    rw [SingleBlock.Block,he]
    exact L.single.polynomial hu m b
  exact ⟨⟨u.val,z.φ⁻¹,_,hn,inertia_law z.frob.1 (below_ne.mp hp) (L.inside u.prop),
    hf,L.M,L.single,⟨_,hu,m,b,he⟩,tame_root_list hb hn hf⟩⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.MonodromyComparison
section


/-! # Transporting the nilpotency index through local compatibility -/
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

/-- Comparison of the monodromy operators, including a possible
change of generator of tame inertia. -/
def MonodromyAt (i : k →+* Ω) (M : Module.End k (ι → k)) (N : Matrix ι ι Ω) : Prop :=
  ∃ (a : Ωˣ) (B : GL ι Ω),
    B.val * i.mapMatrix (Matrix.toLinAlgEquiv'.symm M) = (a.val • N) * B.val

omit [CharZero k] in
theorem MonodromyAt.powers (h : MonodromyAt i M N) (d : ℕ) :
    M ^ d = 0 ↔ N ^ d = 0 := by
  obtain ⟨a,P,hP⟩ := h
  let f := i.mapMatrix.comp (Matrix.toLinAlgEquiv'.symm.toRingEquiv :
    Module.End k (ι → k) ≃+* Matrix ι ι k).toRingHom
  have hf : Function.Injective f :=
    (Matrix.map_injective i.injective).comp Matrix.toLinAlgEquiv'.symm.injective
  have he (m : ℕ) : P.val * f (M ^ m) = (a.val • N) ^ m * P.val := by
    change P.val * f M = (a.val • N) * P.val at hP
    rw [map_pow]
    exact (show SemiconjBy P.val (f M) (a.val • N) from hP).pow_right _
  have hz := he d
  rw [smul_pow] at hz
  constructor
  · intro h
    rw [h,map_zero,mul_zero] at hz
    have hw := congrArg (fun x ↦ x * P.inv) hz.symm
    simp only [Matrix.mul_assoc,P.val_inv,mul_one,zero_mul] at hw
    exact (smul_eq_zero.mp hw).resolve_left (pow_ne_zero _ a.ne_zero)
  intro ht
  rw [ht,smul_zero,zero_mul] at hz
  have hw := congrArg (fun x ↦ P.inv * x) hz
  simp only [← Matrix.mul_assoc,P.inv_val,one_mul,mul_zero] at hw
  exact (map_eq_zero_iff f hf).mp hw

omit [CharZero k] in
theorem MonodromyAt.transfer (h : MonodromyAt i M N) (h' : MonodromyAt j M' N)
    (hM : Long M) : Long M' := by
  have hz := hM.zero
  have hn := hM.lower
  rw [finrank_pi] at hz hn
  constructor
  · rw [finrank_pi]
    exact (h'.powers _).mpr ((h.powers _).mp hz)
  rw [finrank_pi]
  exact fun d hd he ↦ hn d hd ((h.powers _).mpr ((h'.powers _).mp he))

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.WeilDeligneComparison
section



/-! # Single-block transfer using full local compatibility away from the coefficient prime -/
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

structure LocalComparison (i : k →+* Ω) (T : GK K →* GL ι k)
    (z : Frobenius K) (N : Matrix ι ι Ω) extends InertiaExpansion T z where
  index : (U.subgroupOf (inertia z.w)).index ≠ 0
  nil : M ^ Fintype.card ι = 0
  related : MonodromyAt i M N

def InertiaBlock (T : GK K →* GL ι k) (z : Frobenius K) : Prop :=
  ∃ g : inertia z.w, SingleBlock.Block (T g.val)

omit [NumberField K] in
theorem LocalComparison.single (h : LocalComparison i T z N)
    (he : InertiaBlock T z) : Long h.M := by
  obtain ⟨g,hg⟩ := he
  obtain ⟨m,hm,_,hh⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h.index g
  let u : h.U := ⟨g.val ^ m, hh⟩
  obtain ⟨d,b,hb⟩ := h.expansion u
  have hc := hg.power hm
  rw [← map_pow] at hc
  change Long (action (T u.val) - 1) at hc
  rw [hb] at hc
  exact Long.of_polynomial (by rw [finrank_pi]; exact h.nil) _ _ _ hc

variable {R : GK K →* GL ι E} [CharZero E]

theorem LocalComparison.transfer [Nonempty ι] (h : LocalComparison i T z N)
    (he : InertiaBlock T z) (h' : LocalComparison j R z N)
    (hp : Primes.below z.v ≠ p) : Nonempty (Parameter R (epsilon K p).ker) := by
  have hl := h.related.transfer h'.related (h.single he)
  exact (TameLog.mk h'.toInertiaExpansion hl).parameter hp

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealizationCoordinates
section


/-! # Transport of endomorphisms along an arbitrary semilinear conjugacy -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace ChangeOfRealization
variable {ι k E Ω K : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field E] [Field Ω] [Field K]
    {i : k →+* Ω} {j : E →+* Ω} {T : GK K →* GL ι k} {R : GK K →* GL ι E}
    {z : Frobenius K} {N : Matrix ι ι Ω} {M : Module.End k (ι → k)}
    (e : k ≃+* E) (P : GL ι E)
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 3800000

def conjugation (b : GL ι E) : Matrix ι ι E ≃+* Matrix ι ι E where
  toFun A := b.val * A * b⁻¹.val
  invFun A := b⁻¹.val * A * b.val
  left_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,one_mul,Units.inv_mul_cancel_right]
  right_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.mul_inv,one_mul,Units.mul_inv_cancel_right]
  map_add' A C := by rw [Matrix.mul_add,Matrix.add_mul]
  map_mul' A C := by
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]


def operators : Module.End k (ι → k) ≃+* Module.End E (ι → E) :=
  ((Matrix.toLinAlgEquiv'.symm.toRingEquiv.trans e.mapMatrix).trans
    (conjugation P)).trans Matrix.toLinAlgEquiv'.toRingEquiv

theorem smul (a : k) (A : Module.End k (ι → k)) :
    operators e P (a • A) = e a • operators e P A := by
  have he : ∀ B : Matrix ι ι k, e.mapMatrix (a • B) = e a • e.mapMatrix B := by
    intro B
    ext i j
    exact map_mul e _ _
  change Matrix.toLinAlgEquiv' (P.val * e.mapMatrix (Matrix.toLinAlgEquiv'.symm (a • A)) *
    P⁻¹.val) = _
  rw [map_smul,he,Matrix.mul_smul,Matrix.smul_mul,map_smul]
  rfl

theorem raw (A : Module.End k (ι → k)) :
    Matrix.toLinAlgEquiv'.symm (operators e P A) =
      P.val * e.mapMatrix (Matrix.toLinAlgEquiv'.symm A) * P⁻¹.val :=
  AlgEquiv.symm_apply_apply _ _

def Intertwines (T : GK K →* GL ι k) (R : GK K →* GL ι E) : Prop :=
  ∀ g, P * GeneralLinearGroup.map e.toRingHom (T g) * P⁻¹ = R g

theorem on_action (a : Intertwines e P T R) (g : GK K) :
    operators e P (action (T g)) = action (R g) := by
  apply Matrix.toLinAlgEquiv'.symm.injective
  rw [raw]
  change P.val * e.mapMatrix (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' (T g).val)) *
    P⁻¹.val = Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' (R g).val)
  rw [AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,← a g]
  rfl

end ChangeOfRealization
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TransportInertiaExpansion
section


/-! # Semilinear transport preserves the inertia subgroup, tame coefficients and expansion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace ChangeOfRealization
variable {ι k E Ω K : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field E] [Field Ω] [Field K]
    {i : k →+* Ω} {j : E →+* Ω} {T : GK K →* GL ι k} {R : GK K →* GL ι E}
    {z : Frobenius K} {N : Matrix ι ι Ω} {M : Module.End k (ι → k)}
    (e : k ≃+* E) (P : GL ι E)
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 3800000


def expansion (a : Intertwines e P T R) (h : InertiaExpansion T z) : InertiaExpansion R z where
  U := h.U
  inside := h.inside
  t u := e (h.t u)
  add x y := by rw [h.add,map_add]
  moves := by
    obtain ⟨u,hu⟩ := h.moves
    exact ⟨u,(map_ne_zero e).mpr hu⟩
  stable u := by
    obtain ⟨v,hv,he⟩ := h.stable u
    exact ⟨v,hv,by rw [he,map_mul,map_natCast]⟩
  factors u v hv := by rw [← a,← a v.val,h.factors u v (e.injective hv)]
  M := operators e P h.M
  expansion u := by
    obtain ⟨m,b,hb⟩ := h.expansion u
    refine ⟨m,fun j ↦ e (b j),?_⟩
    have he := congrArg (operators e P) hb
    simp only [map_sub,map_one,on_action e P a,map_add,smul,map_sum,map_pow] at he
    exact he

end ChangeOfRealization
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TransportLocalComparison
section


/-! # Local monodromy comparison in a new basis and over a new field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace ChangeOfRealization
variable {ι k E Ω K : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field E] [Field Ω] [Field K]
    {i : k →+* Ω} {j : E →+* Ω} {T : GK K →* GL ι k} {R : GK K →* GL ι E}
    {z : Frobenius K} {N : Matrix ι ι Ω} {M : Module.End k (ι → k)}
    (e : k ≃+* E) (P : GL ι E)
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 3800000


theorem monodromy (he : ∀ x, j (e x) = i x) (h : MonodromyAt i M N) :
    MonodromyAt j (operators e P M) N := by
  obtain ⟨a,B,hB⟩ := h
  have hm (X : Matrix ι ι k) : j.mapMatrix (e.mapMatrix X) = i.mapMatrix X := by
    ext r s
    exact he _
  refine ⟨a,B * GeneralLinearGroup.map j P⁻¹,?_⟩
  rw [raw,map_mul,map_mul,hm,Units.val_mul]
  change B.val * j.mapMatrix P⁻¹.val * (j.mapMatrix P.val *
      i.mapMatrix (Matrix.toLinAlgEquiv'.symm M) * j.mapMatrix P⁻¹.val) =
    (a.val • N) * (B.val * j.mapMatrix P⁻¹.val)
  rw [Matrix.mul_assoc B.val,← Matrix.mul_assoc (j.mapMatrix P⁻¹.val),
    ← Matrix.mul_assoc (j.mapMatrix P⁻¹.val),← map_mul,Units.inv_mul,map_one,one_mul,
    ← Matrix.mul_assoc B.val,hB,Matrix.mul_assoc]

def localData (a : Intertwines e P T R) (he : ∀ x, j (e x) = i x)
    (h : LocalComparison i T z N) : LocalComparison j R z N where
  toInertiaExpansion := expansion e P a h.toInertiaExpansion
  index := h.index
  nil := by
    change (operators e P h.M) ^ Fintype.card ι = 0
    rw [← map_pow,h.nil,map_zero]
  related := monodromy e P he h.related

end ChangeOfRealization
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CMCompatibility
section






/-! # Polarization equations for the initial integral lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

abbrev multiplierAt (ρ : GK F →* Point d ν) (χ : Z →* Oˣ) :=
  (χ.comp (tag ρ)).comp (cmGroup ρ).subtype

abbrev overConjugation (ρ : GK F →* Point d ν) (U : Catalogue S T) :=
  Patch.across (d.δ.comp (tag ρ)) (arch U)

structure CMCompatible (U : Catalogue S T) (ρ : GK F →* Point d ν)
    (χ : Z →* Oˣ) (r : cmGroup ρ →* GL ι O) (B : GL ι O) : Prop where
  symmetric : B.valᵀ = B.val
  real : χ (tag ρ (arch U)) = 1
  pairing : Dwork.Correction.Equation (overConjugation ρ U) r B (multiplierAt ρ χ)

structure CMExtension (U : Catalogue S T) (ρ : GK F →* Point d ν)
    (r : cmGroup ρ →* GL ι O) (B : GL ι O) (s : GK F →* Point (Pairing.entire d) χ) :
    Prop where
  tags : ∀ g, (s g).tag = tag ρ g
  pos : ∀ g : cmGroup ρ, (s g.val).mat = r g
  neg : (s (arch U)).mat = B

omit [IsLocalRing O] [IsNoetherianRing O] in
theorem CMCompatible.cross (h : CMCompatible U ρ χ r B) (g : cmGroup ρ) :
    B * Polar.twist (χ (tag ρ g.val)) (r g) = r (overConjugation ρ U g) * B := by
  apply Units.ext
  change B.val * ((multiplierAt ρ χ g).val • (r g).invᵀ) =
    (r (overConjugation ρ U g)).val * B.val
  rw [Matrix.mul_smul,← Matrix.smul_mul,← h.pairing g,Matrix.mul_assoc,
    ← Matrix.transpose_mul,Units.inv_val,transpose_one,Matrix.mul_one]

omit [IsLocalRing O] [IsNoetherianRing O] in
theorem transpose_twist (h : B.valᵀ = B.val) : Polar.twist 1 B = B⁻¹ := by
  apply Units.ext
  change (1 : O) • (B⁻¹).valᵀ = (B⁻¹).val
  rw [one_smul,Matrix.coe_units_inv,transpose_nonsing_inv,h]

end BUFM.PositiveBG

end
end


-- Positive.CMParity
section


/-! # Extension of the integral representation from the CM subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

def positivePoint (ρ : GK F →* Point d ν) (χ : Z →* Oˣ) (r : cmGroup ρ →* GL ι O) :
    cmGroup ρ →* Point (Pairing.entire d) χ where
  toFun g := ⟨tag ρ g.val,r g,fun _ _ _ ↦ trivial⟩
  map_one' := Point.ext (map_one _) (map_one _)
  map_mul' g k := by
    refine Point.ext (map_mul (tag ρ) g.val k.val) ?_
    rw [Point.positive _ _ (by exact g.property)]
    exact map_mul r g k

omit [IsLocalRing O] in
theorem CMCompatible.extend (h : CMCompatible U ρ χ r B)
    (hneg : d.δ (tag ρ (arch U)) = -1) :
    ∃ s : GK F →* Point (Pairing.entire d) χ, CMExtension U ρ r B s := by
  let c := arch U
  let D := d.δ.comp (tag ρ)
  have hc : D c = -1 := hneg
  have hc2 : c*c = 1 := (U.real.lift U.real.arch).square
  let H := positivePoint ρ χ r
  let X : Point (Pairing.entire d) χ := ⟨tag ρ c,B,fun _ _ _ ↦ trivial⟩
  have cross (g : D.ker) : X * H g = H (Patch.across D c g) * X := by
    apply Point.ext
    · exact (map_mul (tag ρ) c g.val).symm.trans
        ((congrArg (tag ρ) (across_mul D c g).symm).trans (map_mul _ _ _))
    rw [Point.negative X (H g) hneg,Point.positive (H (Patch.across D c g)) X (Patch.across D c g).property]
    exact h.cross g
  have sq : X * X = H (twice hc) := by
    rw [show twice hc = 1 by exact Subtype.ext hc2,map_one]
    apply Point.ext
    · change tag ρ c * tag ρ c = 1
      rw [← map_mul,hc2,map_one]
    rw [Point.negative X X hneg,Point.mat_one]
    change B * Polar.twist (χ (tag ρ (arch U))) B = 1
    rw [h.real,transpose_twist h.symmetric,mul_inv_cancel]
  obtain ⟨s,hs,hc'⟩ := parity_extend hc H X cross sq
  have tags : Point.tags.comp s = tag ρ :=
    parity_ext hc (fun g ↦ congrArg Point.tag (hs g)) (congrArg Point.tag hc')
  exact ⟨s,fun g ↦ DFunLike.congr_fun tags g,fun g ↦ congrArg Point.mat (hs g),
    congrArg Point.mat hc'⟩

end BUFM.PositiveBG

end
end
