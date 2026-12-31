import CoreBatch10277
import CoreBatch10285


-- Positive.ProjectorsBeforeComparison
section



/-! # The fixed-point data are specified before choosing an embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000
variable [CharZero E] [CharZero F]

/-- Projected traces with the roots fixed on each side separately. -/
inductive RealFibre (m : ℕ) (u : Eˣ) (v : Fˣ)
    (q : ℕ) (S : Matrix ι ι E) (T : Matrix ι ι F) : Prop
  | geometric {α : Type u} [Fintype α] [CommGroup α] (a : α → ℕ) (n : Bool × α → ℕ)
    (P : RealAction S u a n m q)
    (Q : RealAction T v a n m q)

theorem RealFibre.transported {m q : ℕ} {u : Eˣ} {v : Fˣ}
    {S : Matrix ι ι E} {T : Matrix ι ι F} (h : RealFibre m u v q S T)
    (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v m)
    {j : E →+* Ω} {i : F →+* Ω} (hj : j u.val = i v.val) :
    RealCount m j i q S T := by
  cases h with
  | geometric a n P Q =>
    refine .atPlace a n u v hu hv ?_ P.fibre Q.fibre
    change j (u.val + ↑u⁻¹) = i (v.val + ↑v⁻¹)
    rw [Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val,
      map_add,map_add,map_inv₀,map_inv₀,hj]

/-- Projected traces with the roots fixed on each side separately. -/
inductive SingleFibre (m : ℕ) (u : Eˣ) (v : Fˣ)
    (q : ℕ) (S : Matrix ι ι E) (T : Matrix ι ι F) : Prop
  | geometric {α : Type u} [Fintype α] [CommGroup α] (a : α → ℕ) (n : α → ℕ)
    (P : SingleAction S u a n m q)
    (Q : SingleAction T v a n m q)

theorem SingleFibre.transported {m q : ℕ} {u : Eˣ} {v : Fˣ}
    {S : Matrix ι ι E} {T : Matrix ι ι F} (h : SingleFibre m u v q S T)
    (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v m)
    {j : E →+* Ω} {i : F →+* Ω} (hj : j u.val = i v.val) :
    SingleCount m j i q S T := by
  cases h with
  | geometric a n P Q => exact .atPlace a n u v hu hv hj P.fibre Q.fibre

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FixedProjectorRoots
section


/-! # Fixed projectors for all residue degrees -/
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
    [CharZero E] [CharZero E'] {m p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} {V' : Curves.Valuation.{u} ℓ}
    {c : FractionRing V.D →+* E} {c' : FractionRing V'.D →+* E'}
    {j : E →+* Ω} {i : E' →+* Ω} {r : GK K →* GL ι V.D} {s : GK K →* GL ι V'.D}


open SinglePlace.Middle

def FixedReal (m : ℕ) (u : Eˣ) (v : E'ˣ) (c : FractionRing V.D →+* E)
    (c' : FractionRing V'.D →+* E')
    (r : GK K →* GL ι V.D) (s : GK K →* GL ι V'.D) :=
  AllPowers r s (fun q g h ↦ RealFibre m u v q
    ((c.comp (inc V)).mapMatrix g.val) ((c'.comp (inc V')).mapMatrix h.val))

omit [Fact p.Prime] [Fact ℓ.Prime] [NumberField K] in
theorem FixedReal.compare {u : Eˣ} {v : E'ˣ}
    (h : FixedReal m u v c c' r s)
    (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v m)
    (hj : j u.val = i v.val) : RealPlaces m c j c' i r s := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  obtain ⟨hr,hs,hq⟩ := he z hz
  exact ⟨hr,hs,fun n hn ↦ (hq n hn).transported hu hv hj⟩

def FixedSingle (m : ℕ) (u : Eˣ) (v : E'ˣ) (c : FractionRing V.D →+* E)
    (c' : FractionRing V'.D →+* E')
    (r : GK K →* GL ι V.D) (s : GK K →* GL ι V'.D) :=
  AllPowers r s (fun q g h ↦ SingleFibre m u v q
    ((c.comp (inc V)).mapMatrix g.val) ((c'.comp (inc V')).mapMatrix h.val))

omit [Fact p.Prime] [Fact ℓ.Prime] [NumberField K] in
theorem FixedSingle.compare {u : Eˣ} {v : E'ˣ}
    (h : FixedSingle m u v c c' r s)
    (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v m)
    (hj : j u.val = i v.val) : SinglePlaces m c j c' i r s := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  obtain ⟨hr,hs,hq⟩ := he z hz
  exact ⟨hr,hs,fun n hn ↦ (hq n hn).transported hu hv hj⟩

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.RealLefschetzDatum
section



/-! # The full middle cohomology of a real pencil at a good place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

open SinglePlace.Middle
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [CharZero E]
    {t : F} {S : Matrix ι ι E}
set_option maxHeartbeats 4400000

/-- The fixed point formula and the definition of the real sheaf
    as a Tate twist of the image of a correspondence at one prime. -/
structure Realization (t : F) (hz : IsPrimitiveRoot ζ m) (u : Eˣ)
    (q : ℕ) (S : Matrix ι ι E) where
  V : Type u
  [fin : Fintype V]
  [dec : DecidableEq V]
  ρ : diagonals m F →* Matrix V V E
  J : Matrix V V E
  flip : ∀ g, ρ g * J = J * ρ (rev g)
  involution : J * J = 1
  Φ : Matrix V V E
  trace : ∀ g : Bool × diagonals m F, (count t q g : E) =
    ∑ i ∈ Finset.range (m-2+1), (q:E)^i -
      Matrix.trace ((if g.1 then ρ g.2 else J * ρ g.2) * Φ)
  j : Matrix V ι E
  injective : Function.Injective j.mulVec
  image : ∀ x, (∑ g : Bool × diagonals m F, realWeight u (power (Fintype.card ι) hz) g •
    (if g.1 then ρ g.2 else J * ρ g.2)) *ᵥ x = x ↔ ∃ v, j *ᵥ v = x
  twist : j * S = realTwist E m (Fintype.card ι) q • (Φ * j)

attribute [instance] Realization.fin Realization.dec

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.RealLefschetzImage
section


/-! # Identification with the sum of the two weight spaces fixed by reversal -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

open SinglePlace.Middle
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [CharZero E]
    {t : F} {S : Matrix ι ι E}
set_option maxHeartbeats 4400000

variable {hz : IsPrimitiveRoot ζ m}
namespace Realization
variable (C : Realization t hz u q S) (hm : Fintype.card ι + 2 < m) (hu : IsPrimitiveRoot u m)

def reversal (hm : Fintype.card ι + 2 < m) (hu : IsPrimitiveRoot u m) :
    Reversal C.ρ (character (Fintype.card ι) hz hu) :=
  ⟨C.J,C.involution,fun g ↦ ⟨_,C.flip g,character_rev hz hu g⟩,distinct hm hz hu⟩

def action (hm : Fintype.card ι + 2 < m) (hu : IsPrimitiveRoot u m) :
    RealAction S u (power (Fintype.card ι) hz) (count t q) m q := by
  let R := C.reversal hm hu
  refine ⟨C.V,C.ρ,_,evaluation hz hu,R,C.Φ,C.trace,C.j,C.injective,?_,C.twist⟩
  intro x
  rw [← C.image]
  change R.fixed x ↔ (∑ g, realWeight u (power (Fintype.card ι) hz) g •
    R.automorphism g) *ᵥ x = x
  rw [R.real_sum (evaluation hz hu)]
  exact ⟨R.fixed_point,fun h ↦ h ▸ R.image x⟩

end Realization

end Mirror
end BUFM.PositiveBG

end
end
