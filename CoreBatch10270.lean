import CoreBatch10261
import CoreBatch00732
import CoreBatch00741
import CoreBatch00295
import BUFM.LocalPrimes
import CoreBatch00753
import CoreBatch00296
import CoreBatch00743


-- Positive.ProjectedRealization
section


/-! # Trace of a projected and Tate-twisted Frobenius -/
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

variable {E Ω α : Type u} [Field E] [Field Ω] [Fintype α]
    {i : E →+* Ω} {j : k →+* Ω} {S : Matrix ι ι E} {T : Matrix ι ι k}

/-- A splitting of the character idempotent in the middle cohomology.
The index set of the ambient cohomology can depend on the realization. -/
structure ProjectionAt (α : Type u) [Fintype α] (S : Matrix ι ι E) where
  V : Type u
  [fin : Fintype V]
  a : Matrix V ι E
  b : Matrix ι V E
  left : b * a = 1
  Φ : Matrix V V E
  σ : α → Matrix V V E
  weight : α → E
  idempotent : a * b = ∑ g, weight g • σ g
  tate : E
  restrict : a * S = tate • (Φ * a)

attribute [instance] ProjectionAt.fin

omit [LinearOrder ι] in
def ProjectionAt.value (P : ProjectionAt α S) (g : α) := (P.σ g * P.Φ).trace

theorem ProjectionAt.trace_eq (P : ProjectionAt α S) :
    S.trace = P.tate * ∑ g, P.weight g * P.value g := by
  have h : S = P.tate • (P.b * (P.Φ * P.a)) := by
    calc
      S = P.b * (P.a * S) := by rw [← Matrix.mul_assoc,P.left,one_mul]
      _ = _ := by rw [P.restrict, Matrix.mul_smul]
  refine (congrArg Matrix.trace h).trans ?_
  rw [Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, P.idempotent, Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, value]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ProjectedLefschetz
section


/-! # Common fixed point counts and comparison across primes -/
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

variable {E Ω α : Type u} [Field E] [Field Ω] [Fintype α]
    {i : E →+* Ω} {j : k →+* Ω} {S : Matrix ι ι E} {T : Matrix ι ι k}

/-- For odd-dimensional hypersurfaces, the Lefschetz number is
the trace on the hyperplane classes minus the middle trace. -/
def countAt (d q : ℕ) (count : α → ℕ) (P : ProjectionAt α S) : Prop :=
  ∀ g, (count g : E) = ∑ i ∈ Finset.range (d+1), (q : E)^i - P.value g

theorem countAt.eval {d q : ℕ} {count : α → ℕ} {P : ProjectionAt α S}
    (h : countAt d q count P) (i : E →+* Ω) (g : α) :
    i (P.value g) = ∑ r ∈ Finset.range (d+1), (q : Ω)^r - count g := by
  have ht := congrArg i (h g)
  simp only [map_natCast,map_sub,map_sum,map_pow] at ht
  rw [ht,sub_sub_cancel]

inductive CommonCounts (i : E →+* Ω) (j : k →+* Ω) (q : ℕ)
    (S : Matrix ι ι E) (T : Matrix ι ι k) : Prop
  | atPlace {α : Type u} [Fintype α] {d : ℕ} (count : α → ℕ)
      (P : ProjectionAt α S) (Q : ProjectionAt α T)
      (hs : countAt d q count P) (ht : countAt d q count Q)
      (hw : ∀ g, i (P.weight g) = j (Q.weight g))
      (he : i P.tate = j Q.tate)

omit [CharZero k] in
theorem CommonCounts.compare {q : ℕ} (h : CommonCounts i j q S T) :
    i S.trace = j T.trace := by
  cases h with
  | atPlace count P Q hs ht hw he =>
    rw [P.trace_eq,Q.trace_eq,map_mul,map_mul,he,map_sum,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [map_mul,map_mul,hw,hs.eval,ht.eval]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AutomorphicParameters
section



/-! # The part of an automorphic parameter used for change of prime -/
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

/-- We record the traces of the normalized unramified parameters
and the monodromy operator at each finite place. -/
structure ParameterData (K ι Ω : Type u) [Field K] [Field Ω] where
  value : Place K → Ω
  N : Place K → Matrix ι ι Ω

def ParameterData.twisted (π : ParameterData K ι Ω) (χ : Place K → Ω) :
    ParameterData K ι Ω := ⟨fun v ↦ χ v * π.value v,π.N⟩

def AtGood (P : Frobenius K → Prop) : Prop :=
  ∃ S : Set (Place K), S.Finite ∧ ∀ z : Frobenius K, z.v ∉ S → P z

omit [NumberField K] in
theorem AtGood.pair {A B : Frobenius K → Prop} (h : AtGood A) (h' : AtGood B) :
    AtGood (fun z ↦ A z ∧ B z) := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := h'
  exact ⟨S ∪ T,hS.union hT,fun z hz ↦ ⟨hs z (fun h ↦ hz (.inl h)),ht z (fun h ↦ hz (.inr h))⟩⟩

structure CompatibleAt (π : ParameterData K ι Ω) (p : ℕ) (i : k →+* Ω)
    (T : GK K →* GL ι k) : Prop where
  good : AtGood (fun z : Frobenius K ↦ i (T z.φ⁻¹).val.trace = π.value z.v)
  away : ∀ z : Frobenius K, Primes.below z.v ≠ p →
    Nonempty (LocalComparison i T z (π.N z.v))

variable {π : ParameterData K ι Ω} {χ : Place K → Ω}

theorem CompatibleAt.auxiliary [CharZero E] [Nonempty ι]
    (h : CompatibleAt π ℓ i T) (h' : CompatibleAt (π.twisted χ) p j R)
    (hl : Primes.below z.v ≠ ℓ) (hp : Primes.below z.v ≠ p) (he : InertiaBlock T z) :
    Nonempty (Parameter R (epsilon K p).ker) := by
  obtain ⟨a⟩ := h.away z hl
  obtain ⟨b⟩ := h'.away z hp
  exact a.transfer he b hp

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RegularMonodromy
section



/-! # A regular monodromy operator at every place over the specified prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} {i : k →+* Ω} {π : ParameterData K ι Ω}

def RegularAt (π : ParameterData K ι Ω) (q : ℕ) :=
  ∀ v : Place K, Primes.below v = q →
    (π.N v)^Fintype.card ι = 0 ∧ ∀ n < Fintype.card ι, (π.N v)^n ≠ 0

theorem regular_at [NumberField K] [CharZero k] (A : Arithmetic.{u}) (h : BlocksOver q T)
    (he : q ≠ ℓ) (a : CompatibleAt π ℓ i T) : RegularAt π q := by
  intro v hv
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg⟩ := A.fields.frobenius K v w hw
  let z : Frobenius K := ⟨v,w,g,hg⟩
  obtain ⟨Z⟩ := a.away z (hv ▸ he)
  have hl := Z.single (h.at_frobenius hv)
  have h₀ := hl.zero
  have h₁ := hl.lower
  rw [Module.finrank_pi] at h₀ h₁
  exact ⟨(Z.related.powers _).mp h₀,fun n hn e ↦ h₁ n hn ((Z.related.powers _).mpr e)⟩

theorem RegularAt.twist (h : RegularAt π q) (χ : Place K → Ω) : RegularAt (π.twisted χ) q := h

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.RetractionOfProjector
section


/-! # Canonical projection from a chosen basis of its image -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

/-- The image of an idempotent with a prescribed basis admits
a retraction inducing that exact idempotent. -/
theorem splitting [DecidableEq ι] (a : Matrix V ι E) (P : Matrix V V E)
    (ha : Function.Injective a.mulVec) (hp : P * P = P)
    (he : ∀ x, P *ᵥ x = x ↔ ∃ v, a *ᵥ v = x) :
    ∃ b : Matrix ι V E, b * a = 1 ∧ a * b = P := by
  classical
  have H (j : V) : ∃ v, a *ᵥ v = P *ᵥ Pi.single j 1 :=
    (he _).mp (by rw [mulVec_mulVec,hp])
  choose v hv using H
  let b : Matrix ι V E := Matrix.of (fun i j ↦ v j i)
  have hb : a * b = P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,mulVec_single_one]
    exact hv i
  refine ⟨b,?_,hb⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  apply ha
  rw [mulVec_mulVec,← Matrix.mul_assoc,hb,← mulVec_mulVec,one_mulVec]
  exact (he _).mpr ⟨_,rfl⟩

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LefschetzInTwoFields
section


/-! # Comparing two projected realizations by the Lefschetz formula -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

variable [Fintype α] [LinearOrder ι] {S : Matrix ι ι E} {T : Matrix ι ι F}
    {d q : ℕ} {n : α → ℕ} {w : α → E} {c : E}

/-- Middle cohomology and the Lefschetz formula for individual
automorphisms composed with a positive Frobenius power. -/
structure Fibre (S : Matrix ι ι E) (n : α → ℕ) (w : α → E) (c : E) (d q : ℕ) where
  V : Type u
  [fin : Fintype V]
  Φ : Matrix V V E
  σ : α → Matrix V V E
  lefschetz : ∀ g, (n g : E) =
    ∑ i ∈ Finset.range (d+1), (q:E)^i - Matrix.trace (σ g * Φ)
  a : Matrix V ι E
  faithful : Function.Injective a.mulVec
  idempotent : let P := ∑ g, w g • σ g
               P * P = P
  image : ∀ x, (∑ g, w g • σ g) *ᵥ x = x ↔ ∃ v, a *ᵥ v = x
  action : a * S = c • (Φ * a)

attribute [instance] Fibre.fin

variable {i : E →+* Ω} {j : F →+* Ω} {w' : α → F} {c' : F}

theorem Fibre.common [CharZero F] (P : Fibre S n w c d q) (Q : Fibre T n w' c' d q)
    (hw : ∀ g, i (w g) = j (w' g)) (hc : i c = j c') :
    CommonCounts i j q S T := by
  obtain ⟨b,hb,he⟩ := splitting P.a _ P.faithful P.idempotent P.image
  obtain ⟨b',hb',he'⟩ := splitting Q.a _ Q.faithful Q.idempotent Q.image
  exact .atPlace (d:=d) n ⟨P.V,P.a,b,hb,P.Φ,P.σ,w,he,c,P.action⟩
    ⟨Q.V,Q.a,b',hb',Q.Φ,Q.σ,w',he',c',Q.action⟩ P.lefschetz Q.lefschetz hw hc

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CountRestriction
section



/-! # A single good set for all residue degrees in a finite extension -/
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

open SinglePlace
variable {G G' : Type u} [Group G] [Group G'] {r : GK K →* G} {s : GK K →* G'}
    {P : ℕ → G → G' → Prop}

def AllPowers (r : GK K →* G) (s : GK K →* G') (P : ℕ → G → G' → Prop) :=
  AtGood fun z : Frobenius K ↦ Primes.Unramified r z.v ∧ Primes.Unramified s z.v ∧
    ∀ d : ℕ, 0 < d → P ((Primes.norm z.v)^d) (r (z.φ⁻¹ ^ d)) (s (z.φ⁻¹ ^ d))

theorem AllPowers.over (h : AllPowers r s P) (Y : FieldView K B) :
    AtGood fun z : Frobenius B ↦
      P (Primes.norm z.v) ((r.comp Y.emb) z.φ⁻¹) ((s.comp Y.emb) z.φ⁻¹) := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨_,above_finite hS,fun z hz ↦ ?_⟩
  obtain ⟨f,d,hd,he,hn,hr⟩ := downstairs Y z
  obtain ⟨ha,hb,hc⟩ := hs f (by rw [he]; exact hz)
  rw [hn,hr r ha,hr s hb]
  exact hc d hd

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.RealProjectorWeights
section


/-! # Powers of the two conjugate characters under compatible real embeddings -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

variable {x y : E}

/-- Fixing the real cyclotomic subfield leaves the choice between
a root and its inverse. -/
theorem root_or_inverse (hx : x ≠ 0) (hy : y ≠ 0) (h : x + x⁻¹ = y + y⁻¹) :
    x = y ∨ x = y⁻¹ := by
  have e : (x-y)*(x-y⁻¹) = 0 := by
    calc
      _ = x^2 - x*(y+y⁻¹) + y*y⁻¹ := by ring
      _ = 0 := by rw [← h,mul_add,mul_inv_cancel₀ hx,mul_inv_cancel₀ hy];ring
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

variable {i : E →+* Ω} {j : F →+* Ω} {u : Eˣ} {v : Fˣ}

def symmetric (u : Eˣ) (a : ℕ) : E := (u^a).val + ((u^a)⁻¹).val

theorem symmetric_power (he : i (u.val + u.inv) = j (v.val + v.inv)) (a : ℕ) :
    i (symmetric u a) = j (symmetric v a) := by
  have h : i u.val + (i u.val)⁻¹ = j v.val + (j v.val)⁻¹ := by
    simpa only [Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,map_add,map_inv₀] using he
  simp only [symmetric,map_add,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,map_inv₀,map_pow]
  rcases root_or_inverse ((map_ne_zero i).mpr u.ne_zero) ((map_ne_zero j).mpr v.ne_zero) h with h'|h'
  · rw [h']
  rw [h',inv_pow,inv_inv,add_comm]

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReversalAndTateTwist
section


/-! # The projector with coordinate reversal and the common Tate twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

variable [Fintype α] [LinearOrder ι]
    {S : Matrix ι ι E} {T : Matrix ι ι F} {q m : ℕ} {i : E →+* Ω} {j : F →+* Ω}

def realWeight (u : Eˣ) (a : α → ℕ) (g : Bool × α) : E :=
  symmetric u (a g.2) / (2 * Fintype.card α : E)

def realTwist (E : Type u) [Field E] (m n q : ℕ) : E :=
  ((q:E)^((m-1-n)/2))⁻¹

/-- The projector of BLGHT, §4. The Boolean index records composition
with reversal of the homogeneous coordinates. The Lefschetz counts
are indexed by the same geometric automorphisms in both realizations. -/
inductive RealCount (m : ℕ) (i : E →+* Ω) (j : F →+* Ω)
    (q : ℕ) (S : Matrix ι ι E) (T : Matrix ι ι F) : Prop
  | atPlace {α : Type u} [Fintype α] [Nonempty α] (a : α → ℕ) (n : Bool × α → ℕ)
    (u : Eˣ) (v : Fˣ) (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v m)
    (he : i (u.val + u.inv) = j (v.val + v.inv))
    (P : Fibre S n (realWeight u a) (realTwist E m (Fintype.card ι) q) (m-2) q)
    (Q : Fibre T n (realWeight v a) (realTwist F m (Fintype.card ι) q) (m-2) q)

theorem RealCount.common [CharZero F] (h : RealCount m i j q S T) :
    CommonCounts i j q S T := by
  cases h with
  | atPlace a n u v hu hv he P Q =>
    refine P.common Q (fun g ↦ ?_) ?_
    · rw [realWeight,realWeight,map_div₀,map_div₀,map_mul,map_mul,
        map_ofNat,map_ofNat,map_natCast,map_natCast,symmetric_power he]
    simp only [realTwist,map_inv₀,map_pow,map_natCast]

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SingleCharacterFormula
section


/-! # The single character projector over the cyclotomic field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

variable [Fintype α] [LinearOrder ι]
    {S : Matrix ι ι E} {T : Matrix ι ι F} {q m : ℕ} {i : E →+* Ω} {j : F →+* Ω}

def singleWeight (u : Eˣ) (a : α → ℕ) (g : α) : E :=
  (u.val ^ a g) / Fintype.card α

/-- The projector for one character on the CM line. With the pullback
convention the projector uses the inverse tuple character. -/
inductive SingleCount (m : ℕ) (i : E →+* Ω) (j : F →+* Ω)
    (q : ℕ) (S : Matrix ι ι E) (T : Matrix ι ι F) : Prop
  | atPlace {α : Type u} [Fintype α] [Nonempty α] (a : α → ℕ) (n : α → ℕ)
    (u : Eˣ) (v : Fˣ) (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v m)
    (he : i u.val = j v.val)
    (P : Fibre S n (singleWeight u a) 1 (m-2) q)
    (Q : Fibre T n (singleWeight v a) 1 (m-2) q)

theorem SingleCount.common [CharZero F] (h : SingleCount m i j q S T) :
    CommonCounts i j q S T := by
  cases h with
  | atPlace a n u v hu hv he P Q =>
    refine P.common Q (fun g ↦ ?_) ?_
    · simp only [singleWeight,map_div₀,map_pow,map_natCast,he]
    rw [map_one,map_one]

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SmoothPencilReductions
section




/-! # Smooth integral reductions of a parameter outside finitely many places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes SinglePlace Dwork Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
open NumberField
namespace GoodPencil
variable {K B : Type u} [Field K] [NumberField K] [Field B] {m q : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m} {v : Place K}
set_option maxHeartbeats 2250000

theorem divisors (a : 𝓞 K) (ha : a ≠ 0) :
    {v : Place K | a ∈ v.val}.Finite := by
  let I : Ideal (𝓞 K) := Ideal.span {a}
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).preimage
    (f := fun x : Place K ↦ (show Ideal (𝓞 K) from x.val))
    (Set.injOn_of_injective Subtype.val_injective)).subset ?_
  intro x hx
  refine ⟨⟨x.property.1,(Ideal.span_singleton_le_iff_mem _).mpr hx⟩,?_⟩
  intro Q hQ hle
  have hp : a ∈ Q := hQ.2 (Ideal.subset_span (Set.mem_singleton _))
  have hn : Q ≠ ⊥ := by
    rintro rfl
    exact ha (Ideal.mem_bot.mp hp)
  exact (hQ.1.isMaximal hn).eq_of_le x.property.1.ne_top hle |>.ge

structure ReductionAt (v : Place K) (t : K) (m : ℕ) where
  good : v ∉ atPrime K m
  a : 𝓞 K
  b : 𝓞 K
  integral : b ∉ v.val
  represents : t * b.val = a.val
  smooth : a ^ m - b ^ m ∉ v.val

theorem outside_finite (t : K) (ht : t ^ m ≠ 1) :
    AtGood fun z : Frobenius K ↦ Nonempty (ReductionAt z.v t m) := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A := 𝓞 K) t
  have hb₀ := nonZeroDivisors.ne_zero hb
  have h₀ : b.val ≠ 0 := fun h ↦ hb₀ (Subtype.ext h)
  change a.val / b.val = t at he
  have hu : a^m-b^m ≠ 0 := by
    intro h
    apply ht
    rw [← he,div_pow,div_eq_one_iff_eq (pow_ne_zero _ h₀)]
    exact congrArg Subtype.val (sub_eq_zero.mp h)
  have h₁ := divisors (m : 𝓞 K) (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have h₂ := divisors b hb₀
  have h₃ := divisors _ hu
  refine ⟨_,h₁.union (h₂.union h₃),?_⟩
  intro z hz
  exact ⟨⟨fun e ↦ hz (.inl e),a,b,fun e ↦ hz (.inr (.inl e)),
    ((div_eq_iff h₀).mp he).symm,fun e ↦ hz (.inr (.inr e))⟩⟩

end GoodPencil
end BUFM.PositiveBG

end
end


-- Positive.GoodMatrixTraces
section



/-! # Trace coordinates for a collection of normalized local parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace
namespace GoodMatrices
variable {ι : Type w} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
    {C : Type v} [Field C] {F : Place K → ℕ → C} {U : Place K → GL ι C}

def Presents (F : Place K → ℕ → C) (U : Place K → GL ι C) : Prop :=
  ∃ S : Set (Place K), S.Finite ∧ ∀ v, v ∉ S → ∀ m : ℕ, 0 < m →
    F v m = ((U v).val ^ m).trace

def Duality (U : Place K → GL ι C) (d : Place K → Place K) : Prop :=
  AtGood fun z : Frobenius K ↦ (U (d z.v)).val.charpoly =
    ((Primes.norm z.v : C) ^ (Fintype.card ι - 1) • (U z.v)⁻¹.val).charpoly

variable [CharZero C] [IsAlgClosed C] [Nonempty ι]

theorem duality {d : Place K → Place K} (h : Presents F U) (hd : Function.Injective d)
    (he : AtGood fun z : Frobenius K ↦ ∃ X : GL ι C, ∀ m : ℕ, 0 < m →
      F z.v m = (X.val ^ m).trace ∧
      F (d z.v) m = (Primes.norm z.v : C)^((Fintype.card ι-1)*m) * (X⁻¹.val ^ m).trace) :
    Duality U d := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := he
  refine ⟨_,(hS.union (hS.preimage hd.injOn)).union hT,fun z hz ↦ ?_⟩
  obtain ⟨X,hX⟩ := ht z (fun e ↦ hz (.inr e))
  apply TracePairing.dual_test (A := X)
  intro m hm
  rw [← hs _ (fun e ↦ hz (.inl (.inl e))) m hm,
      ← hs _ (fun e ↦ hz (.inl (.inr e))) m hm,← pow_mul]
  exact hX m hm

end GoodMatrices
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RealizationCompatibility
section



/-! # Invariance of the full away-from-coefficient comparison under semilinear equivalence -/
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


theorem on_trace (a : Intertwines e P T R) (g : GK K) :
    (R g).val.trace = e (T g).val.trace := by
  rw [← a g,Units.val_mul,Units.val_mul,Matrix.trace_units_conj]
  simp only [Matrix.trace,map_sum]
  rfl

theorem transfer {p : ℕ} {π : ParameterData K ι Ω}
    (a : Intertwines e P T R) (he : ∀ x, j (e x) = i x)
    (h : CompatibleAt π p i T) : CompatibleAt π p j R where
  good := by
    obtain ⟨D,hD,hd⟩ := h.good
    refine ⟨D,hD,fun z hz ↦ ?_⟩
    exact (congrArg j (on_trace e P a _)).trans ((he _).trans (hd z hz))
  away z hz := (h.away z hz).map (localData e P a he)

end ChangeOfRealization
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RegularMonodromyOverEveryProlongationGivesThePointedParameter
section


/-! # The single block at a given prolongation with the specified Frobenius and norm -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} {i : k →+* Ω} {π : ParameterData K ι Ω}

variable [NumberField K]

omit [NumberField K] in
theorem RegularAt.long_at (h : RegularAt π q) {z : Frobenius K} (hz : Primes.below z.v = q)
    (a : LocalComparison i T z (π.N z.v)) : Long a.M := by
  obtain ⟨h₀,h₁⟩ := h z.v hz
  constructor
  · rw [finrank_pi]
    exact (a.related.powers _).mpr h₀
  intro n hn he
  rw [finrank_pi] at hn
  exact h₁ n hn ((a.related.powers _).mp he)
end Specialization
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} {i : k →+* Ω} {π : ParameterData K ι Ω}

variable [NumberField K]

theorem RegularAt.precise [CharZero k] [Nonempty ι] [Fact ℓ.Prime]
    (h : RegularAt π q) (he : q ≠ ℓ) (a : CompatibleAt π ℓ i T)
    {z : Frobenius K} (hz : Primes.below z.v = q) :
    ∃ P : Parameter T (epsilon K ℓ).ker,
      InertiaAt z.w P.u ∧ P.φ = z.φ⁻¹ ∧ P.q = Primes.norm z.v := by
  obtain ⟨Z⟩ := a.away z (hz ▸ he)
  let L : TameLog T z := ⟨Z.toInertiaExpansion,h.long_at hz Z⟩
  have hp : Primes.below z.v ≠ ℓ := hz ▸ he
  obtain ⟨u,hu⟩ := L.moves
  obtain ⟨m,b,he⟩ := L.expansion u
  have hn := norm_gt_one z hp
  have hf := L.conjugation u
  have hb : SingleBlock.Block (T u.val) := by
    rw [SingleBlock.Block,he]
    exact L.single.polynomial hu m b
  exact ⟨⟨u.val,z.φ⁻¹,_,hn,inertia_law z.frob.1 (below_ne.mp hp) (L.inside u.prop),
    hf,L.M,L.single,⟨_,hu,m,b,he⟩,tame_root_list hb hn hf⟩,L.inside u.prop,rfl,rfl⟩
end Specialization
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} {i : k →+* Ω} {π : ParameterData K ι Ω}

variable [NumberField K]

theorem RegularAt.blocks [CharZero k] [Nonempty ι] [Fact ℓ.Prime]
    (h : RegularAt π q) (A : Arithmetic.{u})
    (he : q ≠ ℓ) (a : CompatibleAt π ℓ i T) : BlocksOver q T := by
  intro v hv w hw
  obtain ⟨g,hg⟩ := A.fields.frobenius K v w hw
  let z : Frobenius K := ⟨v,w,g,hg⟩
  obtain ⟨P,hP,_,_⟩ := h.precise he a (z := z) hv
  exact ⟨P.u,hP,P.inertia_block⟩
end Specialization
end BUFM.PositiveBG

end
end


-- Positive.AllThePlacesWithNegativeValuationAtTheFurtherPrime
section



/-! # The entire set of prolongations at the further prime in the symplectic construction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} {i : k →+* Ω} {π : ParameterData K ι Ω}

variable [NumberField K]

variable {p m r : ℕ} {bad : Set ℕ} {t : K}

theorem AtInfinity.blocks (h : AtInfinity m ℓ t T) (A : Arithmetic.{u})
    (hr : Further p ℓ m bad r) (ht : Signs p ℓ r t) : BlocksOver r T := by
  intro v hv w hw
  obtain ⟨g,hg⟩ := A.fields.frobenius K v w hw
  let z : Frobenius K := ⟨v,w,g,hg⟩
  obtain ⟨u,hu⟩ := h.block hr ht (z := z) hv
  exact ⟨u.val,u.property,hu⟩
end Specialization
end BUFM.PositiveBG

end
end


-- Positive.AdicTraceContinuity
section



/-! # Continuity of traces from the integral reductions -/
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

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {Q : FieldView L K} {ρ : GK K →* GL ι E}

open Ordinary OrderedFlag

variable [TopologicalSpace E]

def AdicMap (j : FractionRing V.D →+* E) : Prop :=
  ∀ U : Set E, IsOpen U → ∀ x : V.D, j (inc V x) ∈ U →
    ∃ n, ∀ y : V.D, truncate V.D n y = truncate V.D n x → j (inc V y) ∈ U

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem trace_mapped {D : Type u} [CommRing D] (f : R →+* D) (x : Matrix ι ι R) :
    (f.mapMatrix x).trace = f x.trace := by
  simp only [Matrix.trace, map_sum]
  rfl

omit [NumberField K] [Fact p.Prime] in
theorem AdicMap.continuous (h : AdicMap j) (hr : ∀ n, IsLocallyConstant (modLevel r₁ n)) :
    Continuous fun g ↦ (scalarExtension j r₁ g).val.trace := by
  have ht (g : GK K) :
      (scalarExtension j r₁ g).val.trace = j (inc V (r₁ g).val.trace) :=
    trace_mapped (j.comp (inc V)) _
  simp_rw [ht]
  rw [continuous_def]
  intro U hu
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n,hn⟩ := h U hu _ hx
  refine ⟨_,?_,(hr n).isOpen_fiber (modLevel r₁ n x),rfl⟩
  intro y hy
  apply hn
  rw [← trace_mapped,← trace_mapped]
  exact congrArg Matrix.trace hy

end SinglePlace

end BUFM.PositiveBG

end
end
