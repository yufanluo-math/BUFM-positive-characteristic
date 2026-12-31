import CoreBatch00340
import CoreBatch00331
import CoreBatch00332


-- Positive.WeightedConjugates
section


/-! # The twisted conjugate sum is independent of the choice of coset representatives -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport CompactSupport.Segment Reduction IntermediateField
variable {D K : Type u} [Group D] [TopologicalSpace D] [Field K] [CharZero K]
    {l : D →* GK K} {z : D → Scalars K}
set_option synthInstance.maxHeartbeats 100000

omit [CharZero K] in
theorem term_of_lift (hz : Z₁ (algebraic l) z) (g : D) (x : constants l (stabilizer hz)) :
    valSc (z (Quotient.out (g : D ⧸ stabilizer hz))) *
      embedding l (stabilizer hz) g x = valSc (z g) * actOn (l g) x.val := by
  obtain ⟨d,hd⟩ := QuotientGroup.mk_out_eq_mul (stabilizer hz) g
  change _ * actOn (l (Quotient.out (g : D ⧸ stabilizer hz))) x.val = _
  rw [hd,hz.rule,show z d.val = 0 from d.property,map_zero,add_zero,map_mul]
  change _ * actOn (l g) (actOn (l d.val) x.val) = _
  rw [fixed]

omit [CharZero K] in
theorem term_translation (hz : Z₁ (algebraic l) z) (g : D)
    (x : constants l (stabilizer hz)) (q : D ⧸ stabilizer hz) :
    valSc (z g) * actOn (l g) (valSc (z q.out) * embedding l (stabilizer hz) q x) =
      valSc (z (g • q).out) * embedding l (stabilizer hz) (g • q) x := by
  have e : g • q = ((g*q.out : D) : D ⧸ stabilizer hz) := by
    change g • q = g • ((q.out : D) : D ⧸ stabilizer hz)
    rw [QuotientGroup.out_eq']
  rw [e,term_of_lift,hz.rule,valSc_add,scalar_action,map_mul,map_mul,mul_assoc]
  rfl

end BUFM.Primes.NormSymbol

end
end


-- Positive.AbsoluteHilbertNinety
section


/-! # Continuous Hilbert 90 for compact subgroups of the absolute Galois group -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport CompactSupport.Segment Reduction IntermediateField
variable {D K : Type u} [Group D] [TopologicalSpace D] [Field K] [CharZero K]
    {l : D →* GK K} {z : D → Scalars K}
set_option synthInstance.maxHeartbeats 100000

variable [CompactSpace D] [IsTopologicalGroup D]

theorem twisted_sum (hl : Continuous l) (hi : Function.Injective l) (hz : Z₁ (algebraic l) z) :
    ∃ x : AlgebraicClosure K, x ≠ 0 ∧ ∀ g, valSc (z g) * actOn (l g) x = x := by
  classical
  let U := stabilizer hz
  have hU : IsOpen (U : Set D) := hz.1.isOpen_fiber 0
  haveI := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (D ⧸ U)
  obtain ⟨x,hx⟩ := nonzero_average hl hi (U.isClosed_of_isOpen hU) (fun q ↦ z q.out)
  refine ⟨_,hx,fun g ↦ ?_⟩
  rw [map_sum,Finset.mul_sum]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (term_translation hz g x)

theorem absolute_hilbert_ninety (hl : Continuous l) (hi : Function.Injective l)
    (hz : Z₁ (algebraic l) z) : ∃ x, z = d₀ (algebraic l) x := by
  obtain ⟨a,ha,he⟩ := twisted_sum hl hi hz
  let x : Scalars K := Additive.ofMul (Units.mk0 a ha)⁻¹
  refine ⟨x,funext fun g ↦ sc_injective ?_⟩
  have hx : valSc x = a⁻¹ := rfl
  rw [d₀,valSc_sub,scalar_action,hx,map_inv₀,inv_div_inv]
  exact (eq_div_iff ((map_ne_zero _).mpr ha)).mpr (he g)

end BUFM.Primes.NormSymbol

end
end


-- Positive.ComparisonOnRoots
section


/-! # The map on two-cocycles induced by the inclusion of roots of unity -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {D : Type u} [Group D] [TopologicalSpace D] {n : ℕ} [NeZero n]
    {l : D →* GK K} {χ : D → ZMod n} {β ξ : AlgebraicClosure K}
open CompactSupport.Segment
variable [CharZero K] {E : Action D (Mu K p b)}

def Compatible (E : Action D (Mu K p b)) (l : D →* GK K) : Prop :=
  ∀ g x, valMu (E g x) = actOn (l g) (valMu x)

omit [TopologicalSpace D] [Fact p.Prime] [CharZero K] in
theorem Compatible.equiv (h : Compatible E l) :
    Equivariant E (algebraic l) (Mu K p b).subtype :=
  fun g x ↦ sc_injective (h g x)

omit [TopologicalSpace D] [Fact p.Prime] [CharZero K] in
theorem Compatible.acts (h : Compatible E l) (g : D) (x : Mu K p b) :
    (E g x).val = algebraic l g x.val := h.equiv g x

def intoBrauer (h : Compatible E l) (z : ZTwo E) : ZTwo (algebraic l) := by
  refine ⟨fun g k ↦ (z.val g k).val,z.property.1.comp Subtype.val,?_⟩
  intro a b c
  simpa only [d₂,AddSubgroup.coe_sub,AddSubgroup.coe_add,AddSubgroup.coe_zero,h.acts] using
    congrArg Subtype.val (z.property.2 a b c)

variable {G : Type u} [Group G] {ε : G →* ℤ_[p]} {i : D →* G}

omit [TopologicalSpace D] in
theorem on_roots (h : ∀ g, ε (i g) = cyclotomic K p (l g)) :
    Compatible ((Tate K ε b).comp i) l := by
  intro g x
  change valMu (PadicInt.toZModPow b (ε (i g)) • x) = _
  rw [scalar_valMu,h,action_root _ (val_power x)]

end BUFM.Primes.NormSymbol

end
end


-- Positive.AdjustBrauerBoundary
section



/-! # Adjustment of a continuous Brauer trivialization to have bounded exponent -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport CompactSupport.Segment Reduction IntermediateField
variable {D K : Type u} [Group D] [TopologicalSpace D] [Field K] [CharZero K]
    {l : D →* GK K} {z : D → Scalars K}
set_option synthInstance.maxHeartbeats 100000
variable {p b : ℕ} {E : Action D (Mu K p b)}

omit [CharZero K] in
theorem divide_scalars (x : Scalars K) {m : ℕ} (hm : 0 < m) :
    ∃ y : Scalars K, m • y = x := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (valSc x) hm
  have hn : t ≠ 0 := fun e ↦ (Additive.toMul x).ne_zero
    (ht.symm.trans (by rw [e,zero_pow hm.ne']))
  refine ⟨Additive.ofMul (Units.mk0 t hn),Additive.toMul.injective ?_⟩
  rw [toMul_nsmul]
  exact Units.ext ((Units.val_pow_eq_pow_val _ _).trans ht)

omit [CharZero K] in
theorem scalar_boundary_lc (hl : Continuous l) (x : Scalars K) :
    IsLocallyConstant (d₀ (algebraic l) x) := by
  have e : IsLocallyConstant (fun g ↦ algebraic l g x) := by
    apply sc_lc
    exact (radical_lc (valSc x)).comp_continuous hl
  exact e.sub (IsLocallyConstant.const x)

variable [CompactSpace D] [IsTopologicalGroup D]

theorem adjust_boundary (hl : Continuous l) (hi : Function.Injective l)
    {f : D → Scalars K} (hf : IsLocallyConstant f) {m : ℕ} (hm : 0 < m)
    (hd : ∀ g h, m • d₁ (algebraic l) f g h = 0) :
    ∃ y : Scalars K, ∀ g, m • (f g - d₀ (algebraic l) y g) = 0 := by
  have hn : Z₁ (algebraic l) (fun g ↦ m • f g) := by
    refine ⟨hf.comp (fun x ↦ m • x),fun g h ↦ ?_⟩
    simpa only [d₁,nsmul_sub,nsmul_add,map_nsmul] using hd g h
  obtain ⟨x,hx⟩ := absolute_hilbert_ninety hl hi hn
  obtain ⟨y,rfl⟩ := divide_scalars x hm
  exact ⟨y,fun g ↦ by
    have e := congrFun hx g
    simpa only [nsmul_sub,sub_eq_zero,d₀,map_nsmul] using e⟩

end BUFM.Primes.NormSymbol

end
end


-- Positive.RootsInjectIntoBrauer
section


/-! # Injection of local second cohomology with roots of unity into the Brauer group -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport CompactSupport.Segment Reduction IntermediateField
variable {D K : Type u} [Group D] [TopologicalSpace D] [Field K] [CharZero K]
    {l : D →* GK K} {z : D → Scalars K}
set_option synthInstance.maxHeartbeats 100000
variable {p b : ℕ} {E : Action D (Mu K p b)}
variable [CompactSpace D] [IsTopologicalGroup D] [Fact p.Prime]

theorem roots_inject (hl : Continuous l) (hi : Function.Injective l)
    (h : Compatible E l) (c : ZTwo E)
    (hc : qTwo (algebraic l) (intoBrauer h c) = 0) : qTwo E c = 0 := by
  obtain ⟨f,hf,he⟩ := (zero_iff _).mp hc
  have hv (g k) : (c.val g k).val = d₁ (algebraic l) f g k :=
    congrFun (congrFun he g) k
  obtain ⟨y,hy⟩ := adjust_boundary hl hi hf (NeZero.pos (p^b))
    (fun g k ↦ by rw [← hv]; exact (c.val g k).property)
  let F : D → Mu K p b := fun g ↦ ⟨_,hy g⟩
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    obtain ⟨U,hu,hg,eq⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp (hf.sub (scalar_boundary_lc hl y)) g
    exact ⟨U,hu,hg,fun d hd ↦ Subtype.ext (eq d hd)⟩
  rw [qTwo,zero_iff]
  refine ⟨F,hF,?_⟩
  funext g k
  apply Subtype.ext
  rw [hv]
  conv_rhs => unfold d₁
  rw [AddSubgroup.coe_sub,AddSubgroup.coe_add,h.acts]
  change _ = d₁ (algebraic l) (f - d₀ (algebraic l) y) g k
  refine Eq.trans (sub_zero _).symm ?_
  rw [← d₁_d₀ (algebraic l) y g k]
  simp only [d₁,Pi.sub_apply,map_sub]
  abel

end BUFM.Primes.NormSymbol

end
end


-- Positive.BocksteinClass
section


/-! # The carry of the lifted character defines the integral Bockstein cocycle -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {D : Type u} [Group D] [TopologicalSpace D] {n : ℕ} [NeZero n]
    {l : D →* GK K} {χ : D → ZMod n} {β ξ : AlgebraicClosure K}
open CompactSupport.Segment

omit [TopologicalSpace D] in
theorem carry_assoc (e : ∀ g h, χ (g*h) = χ g + χ h) (g h k : D) :
    carry χ h k + carry χ g (h*k) = carry χ (g*h) k + carry χ g h := by
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos n)
  have a := carry_identity e h k
  have b := carry_identity e g (h*k)
  have c := carry_identity e (g*h) k
  have d := carry_identity e g h
  rw [mul_assoc] at c
  rw [Nat.mul_add,Nat.mul_add]
  omega

def bock (χ : D → ZMod n) (u : (AlgebraicClosure K)ˣ) (g h : D) :=
  Additive.ofMul (u ^ carry χ g h)

omit [Group D] [NeZero n] in
theorem bock_lc (u : (AlgebraicClosure K)ˣ) (hc : IsLocallyConstant χ) : LC₂ (bock χ u) :=
  (hc.comp_continuous continuous_fst).comp₂ (hc.comp_continuous continuous_snd)
    (fun a b ↦ Additive.ofMul (u^((a.val+b.val)/n)))

def cyclic (l : D →* GK K) (u : (AlgebraicClosure K)ˣ) (hu : ∀ g, actOn (l g) u.val = u.val)
    (χ : D → ZMod n) (hc : IsLocallyConstant χ) (e : ∀ g h, χ (g*h) = χ g + χ h) :
    ZTwo (algebraic l) := by
  refine ⟨bock χ u,bock_lc u hc,?_⟩
  intro g h k
  have eu : algebraic l g (Additive.ofMul u) = Additive.ofMul u := sc_injective (hu g)
  have eb (x y) : bock χ u x y = carry χ x y • Additive.ofMul u := by
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    rfl
  rw [d₂,eb,eb,eb,eb,map_nsmul,eu]
  have hh := congrArg (fun j : ℕ ↦ j • Additive.ofMul u) (carry_assoc e g h k)
  simp only [add_smul] at hh
  rw [sub_eq_zero,sub_add_eq_add_sub,hh,add_sub_cancel_left]

end BUFM.Primes.NormSymbol

end
end


-- Positive.BocksteinComparison
section


/-! # Equality of the Kummer and Bockstein Brauer classes -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {D : Type u} [Group D] [TopologicalSpace D] {n : ℕ} [NeZero n]
    {l : D →* GK K} {χ : D → ZMod n} {β ξ : AlgebraicClosure K}
open CompactSupport.Segment

theorem brauer_cup (hl : Continuous l) {u : (AlgebraicClosure K)ˣ}
    (hu : ∀ g, actOn (l g) u.val = u.val) (hc : IsLocallyConstant χ)
    (e : ∀ g h, χ (g*h) = χ g + χ h)
    (he : β^n = u.val) {r : D → AlgebraicClosure K} (hr : ∀ g, actOn (l g) β = r g * β)
    {z : ZTwo (algebraic l)}
    (hz : ∀ g h, valSc (z.val g h) = actOn (l g) (r h) ^ (χ g).val) :
    qTwo (algebraic l) (cyclic l u hu χ hc e) = qTwo (algebraic l) z := by
  have hb : β ≠ 0 := fun b ↦ u.ne_zero (he.symm.trans (by rw [b,zero_pow (NeZero.ne _)]))
  let f (g : D) : Scalars K :=
    Additive.ofMul (Units.mk0 (adjustment l χ β g) (correction_ne hb g))
  rw [qTwo,same_iff]
  refine ⟨f,sc_lc (adjustment_lc hl hc),?_⟩
  funext g h
  apply sc_injective
  have hv : valSc ((cyclic l u hu χ hc e).val g h) = u.val ^ carry χ g h :=
    Units.val_pow_eq_pow_val u _
  have hn (x : Scalars K) : valSc x ≠ 0 := (Additive.toMul x).ne_zero
  rw [Pi.sub_apply,Pi.sub_apply,valSc_sub,hv,d₁,valSc_sub,valSc_add,
    scalar_action,div_eq_div_iff (hn _) (hn _),hz]
  rw [mul_comm _ (actOn (l g) (r h) ^ _),← mul_assoc]
  exact (correction_eq he hu e hr g h).symm

end BUFM.Primes.NormSymbol

end
end


-- Positive.LocalBrauerTrace
section




/-! # The restriction of the global trace to the ordinary local Brauer group -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable [CharZero K]
variable {G V : Type u} [Group G] [TopologicalSpace G] {S : Places G V}
  {v : V} {ε : G →* ℤ_[p]} {l : S.D v →* GK K}
  {t : ClassTrace (Tate K ε b) S} {ξ : AlgebraicClosure K} {x : S.D v}
open CompactSupport.Segment

abbrev Invariant {D : Type u} [Group D] [TopologicalSpace D] (l : D →* GK K) :=
  HTwo (algebraic l) →+ Circle

def Induced (t : ClassTrace (Tate K ε b) S) (v : V) (l : S.D v →* GK K)
    (φ : Invariant l) : Prop :=
  ∀ h : Compatible ((Tate K ε b).comp (S.i v)) l,
    ∀ y, ∀ hy : LocalTwo (Tate K ε b) S v y,
      t.atPlace v y hy = φ (qTwo (algebraic l) (intoBrauer h ⟨y,hy⟩))

theorem faithful [CompactSpace (S.D v)] {φ : Invariant l}
    (hφ : Function.Injective φ) (hl : Continuous l) (hi : Function.Injective l)
    (h : ∀ g, ε (S.i v g) = cyclotomic K p (l g)) (he : Induced t v l φ) :
    FaithfulInvariant t v := by
  intro y hy hv
  have hc := on_roots (b := b) h
  rw [he hc] at hv
  have e := roots_inject hl hi hc ⟨y,hy⟩ (hφ (hv.trans (map_zero φ).symm))
  exact (zero_iff _).mp e

def Normalized {w : RootIdeal K} (φ : Invariant (decomp w).subtype) (R : Reciprocity w) :
    Prop :=
  ∀ u : fixedRoots w, ∀ x : decomp w, projection _ x = R.art u →
    ∀ (n : ℕ) [NeZero n] (χ : decomp w → ZMod n) (hc : IsLocallyConstant χ)
      (e : ∀ g h, χ (g*h) = χ g + χ h),
      φ (qTwo _ (cyclic (decomp w).subtype u.val u.property.2 χ hc e)) = fraction n (χ x)

end BUFM.Primes.NormSymbol

end
end


-- Positive.BrauerGivesSymbol
section


/-! # Evaluation of a Kummer cup by the ordinary class-formation identity -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable [CharZero K]
variable {G V : Type u} [Group G] [TopologicalSpace G] {S : Places G V}
  {v : V} {ε : G →* ℤ_[p]} {l : S.D v →* GK K}
  {t : ClassTrace (Tate K ε b) S} {ξ : AlgebraicClosure K} {x : S.D v}
open CompactSupport.Segment

theorem norm_formula {φ : Invariant l} (hl : Continuous l)
    (h : ∀ g, ε (S.i v g) = cyclotomic K p (l g)) (he : Induced t v l φ)
    {u : (AlgebraicClosure K)ˣ} (hu : ∀ g, actOn (l g) u.val = u.val)
    (ev : ∀ (χ : S.D v → ZMod (p^b)) (hc : IsLocallyConstant χ)
      (e : ∀ g h, χ (g*h) = χ g + χ h),
      φ (qTwo _ (cyclic l u hu χ hc e)) = fraction (p^b) (χ x)) :
    Formula t v l u.val x := by
  intro β hβ r hr χ hc e hz
  have hμ := on_roots (b := b) h
  rw [he hμ,← ev χ hc e]
  apply congrArg φ
  symm
  refine brauer_cup hl hu hc e hβ (r := fun g ↦ valMu (r g)) hr (fun g j ↦ ?_)
  change valMu (χ g • Tate K ε b (S.i v g) (r j)) = _
  rw [scalar_valMu]
  exact congrArg (fun z ↦ z ^ (χ g).val) (hμ g (r j))

end BUFM.Primes.NormSymbol

end
end


-- Positive.BrauerSumOnClasses
section


/-! # The sum of local invariants on second cohomology with roots of unity -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type u} [Field K] {p b : ℕ}
    {D : Type u} [Group D] [TopologicalSpace D] {l : D →* GK K} {E : Action D (Mu K p b)}

def intoCycles (h : Compatible E l) : ZTwo E →+ ZTwo (algebraic l) where
  toFun := intoBrauer h
  map_zero' := rfl
  map_add' _ _ := rfl

theorem into_boundary (h : Compatible E l) (z : ZTwo E) (hz : qTwo E z = 0) :
    qTwo _ (intoCycles h z) = 0 := by
  obtain ⟨y,hy,he⟩ := (zero_iff z).mp hz
  rw [qTwo,zero_iff]
  refine ⟨fun g ↦ (y g).val,hy.comp Subtype.val,?_⟩
  funext g k
  change (z.val g k).val = _
  rw [he,d₁,d₁,AddSubgroup.coe_sub,AddSubgroup.coe_add,h.acts]

def brauer (h : Compatible E l) : HTwo E →+ HTwo (algebraic l) :=
  descent (Z:=HTwo (algebraic l)) (qTwo E) (onto _ _)
    ((qTwo (algebraic l)).comp (intoCycles h)) (fun z hz ↦ into_boundary h z hz)

theorem brauer_value (h : Compatible E l) (z : ZTwo E) :
    brauer h (qTwo E z) = qTwo _ (intoBrauer h z) := by
  rw [brauer,descent_apply]
  rfl

variable {G V : Type u} [Group G] [TopologicalSpace G] [Fintype V] {S : Places G V}
    {T : Action G (Mu K p b)} {i : ∀ v, S.D v →* GK K}

def localSum (h : ∀ v, Compatible (T.comp (S.i v)) (i v)) (φ : ∀ v, Invariant (i v)) :
    LTwo T S →+ CompactSupport.Circle where
  toFun x := ∑ v, φ v (brauer (h v) (x v))
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem localSum_value (h : ∀ v, Compatible (T.comp (S.i v)) (i v)) (φ : ∀ v, Invariant (i v))
    (z : LZTwo T S) :
    localSum (S:=S) (T:=T) (i:=i) h φ (localTwo T S z) = ∑ v, φ v (qTwo _ (intoBrauer (h v) (z v))) := by
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (φ v) (brauer_value (h v) (z v))

end BUFM.Primes.NormSymbol

end
end


-- Positive.AnInvariantHalfAtARealPlace
section



/-! # A real degree-two class vanishes if its normalized coordinate has a fixed half -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes Primes.NormSymbol Segment
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 290000
open scoped Classical

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {c : G}

def entry (c : G) (z : ZTwo A) := z.val c c - A c (z.val 1 1)

theorem entry_add (c : G) (z t : ZTwo A) : entry c (z + t) = entry c z + entry c t := by
  simp only [entry,AddSubgroup.coe_add,Pi.add_apply,map_add]
  abel

theorem entry_fixed (hc : Involution c) (z : ZTwo A) :
    A c (entry c z) = entry c z := (mem_invariants _).mp (difference hc z.property.2) c

theorem fixed_half [DiscreteTopology G] (hc : Involution c) (z : ZTwo A) (y : M)
    (hy : (2:ℕ) • y = entry c z) (hf : A c y = y) : qTwo A z = 0 := by
  rw [two_smul,entry] at hy
  apply (zero_iff _).mpr
  let b : G → M := fun g ↦ z.val 1 1 + if g = 1 then 0 else y
  refine ⟨b,IsLocallyConstant.of_discrete _,?_⟩
  funext g k
  rcases hc.split g with rfl|rfl
  · simp [left_unit z.property.2,d₁,b]
  rcases hc.split k with rfl|rfl
  · rw [right_unit z.property.2]
    simp [d₁,b,hc.ne]
  simp only [d₁,b,hc.square,if_pos,if_neg hc.ne,add_zero,map_add,hf]
  rw [sub_eq_iff_eq_add.mp hy.symm]
  abel

end BUFM.CompactSupport.AtReal

end
end


-- Positive.TheTwoSquareRootsOfANormalizedRealCocycle
section


/-! # The square roots of a representative of a nonzero real Brauer class -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes Primes.NormSymbol Segment
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 290000
open scoped Classical

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {c : G}
variable {K : Type u} [Field K] {l : G →* GK K}

variable [DiscreteTopology G]

theorem negative_root (hc : Involution c) (z : ZTwo (algebraic l))
    (hz : qTwo _ z ≠ 0) (y : Scalars K) (hy : (2:ℕ) • y = entry c z) :
    valSc (algebraic l c y) = -valSc y := by
  have h : (2:ℕ) • algebraic l c y = (2:ℕ) • y := by
    rw [← map_nsmul,hy,entry_fixed hc]
  rw [two_smul,two_smul] at h
  have hs := congrArg valSc h
  rw [valSc_add,valSc_add,← sq,← sq] at hs
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left
    (fun e ↦ hz (fixed_half hc z y hy (sc_injective e)))

theorem two_nonzero (hc : Involution c) (x y : HTwo (algebraic l))
    (hx : x ≠ 0) (hy : y ≠ 0) : x + y = 0 := by
  obtain ⟨a,rfl⟩ := onto _ _ x
  obtain ⟨b,rfl⟩ := onto _ _ y
  obtain ⟨u,hu⟩ := divide_scalars (entry c a) (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := divide_scalars (entry c b) (by decide : 0 < 2)
  rw [← map_add]
  refine fixed_half hc (a+b) (u+v) ?_ (sc_injective ?_)
  · rw [entry_add,nsmul_add,hu,hv]
  rw [map_add,valSc_add,valSc_add,negative_root hc a hx u hu,negative_root hc b hy v hv,
    neg_mul_neg]

end BUFM.CompactSupport.AtReal

end
end


-- Positive.TheUniqueNonzeroElementOfOrderTwoInTheRationalCircle
section


/-! # The unique nonzero element killed by two in the rational circle -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes Primes.NormSymbol Segment
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 290000
open scoped Classical

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {c : G}
variable {K : Type u} [Field K] {l : G →* GK K}

def midpoint : Circle := ((1 / ((2:ℕ) : ℚ) : ℚ) : Circle)

theorem order_midpoint : addOrderOf midpoint = 2 := by
  haveI : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  exact AddCircle.addOrderOf_period_div (p := (1:ℚ)) (by decide : 0 < 2)

theorem midpoint_ne : midpoint ≠ 0 := by
  intro e
  have h := order_midpoint
  rw [e,addOrderOf_zero] at h
  exact (by decide : (1:ℕ) ≠ 2) h

theorem double_midpoint : midpoint + midpoint = 0 := by
  have h := addOrderOf_nsmul_eq_zero midpoint
  rwa [order_midpoint,two_smul] at h

theorem only_half {x : Circle} (h : x+x = 0) (hn : x ≠ 0) : x = midpoint := by
  have hm : x ∈ AddSubgroup.zmultiples midpoint :=
    cyclic_range (by decide : 0 < 2) (by rwa [two_smul])
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have he (n : ℤ) : (2*n) • midpoint = 0 := by
    rw [mul_comm,mul_smul,two_smul,double_midpoint,smul_zero]
  rcases Int.even_or_odd z with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · exact False.elim (hn (by rw [← two_mul,he]))
  rw [add_smul,he,one_smul,zero_add]

end BUFM.CompactSupport.AtReal

end
end


-- Positive.AnIntrinsicRealInvariantWithNoNormalizationChoice
section


/-! # The real invariant and its uniqueness on the absolute scalar module -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes Primes.NormSymbol Segment
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 290000
open scoped Classical

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {c : G}
variable {K : Type u} [Field K] {l : G →* GK K}

section
variable [DiscreteTopology G] (hc : Involution c)

def valueAtTwo (x : HTwo (algebraic l)) : Circle :=
  if x = 0 then 0 else midpoint

def traceAtTwo (hc : Involution c) (l : G →* GK K) : Invariant l where
  toFun := valueAtTwo
  map_zero' := by rw [valueAtTwo,if_pos rfl]
  map_add' x y := by
    by_cases hx : x = 0
    · simp [valueAtTwo,hx]
    by_cases hy : y = 0
    · simp [valueAtTwo,hy]
    rw [two_nonzero hc x y hx hy,valueAtTwo,if_pos rfl,valueAtTwo,if_neg hx,
      valueAtTwo,if_neg hy,double_midpoint]

theorem traceAtTwo_injective : Function.Injective (traceAtTwo hc l) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  change valueAtTwo x = 0 at hx
  by_contra hn
  rw [valueAtTwo,if_neg hn] at hx
  exact midpoint_ne hx

theorem traceAtTwo_unique (f : Invariant l) (hf : Function.Injective f) :
    f = traceAtTwo hc l := by
  ext x
  by_cases h : x = 0
  · rw [h,map_zero,map_zero]
  change f x = valueAtTwo x
  rw [valueAtTwo,if_neg h]
  exact only_half (by rw [← map_add,two_nonzero hc x x h h,map_zero]) (fun e ↦
    h (hf (e.trans (map_zero f).symm)))

end

end BUFM.CompactSupport.AtReal

end
end


-- Positive.TheIntegralBoundaryOfAFiniteCharacter
section



/-! # The integral connecting class calculated using rational lifts -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 280000
namespace IntegralBoundary
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {n : ℕ} [NeZero n] {χ : G → ZMod n} {l : G →* GK K}

def rationalLift (χ : G → ZMod n) (g : G) : ℚ := (χ g).val / (n:ℚ)

omit [TopologicalSpace G] in
theorem carry_lift (h : ∀ g t, χ (g*t) = χ g + χ t) (g t : G) :
    rationalLift χ g + rationalLift χ t - rationalLift χ (g*t) = (carry χ g t : ℚ) := by
  have he := congrArg (fun k : ℕ ↦ (k:ℚ)) (carry_identity h g t)
  simp only [Nat.cast_add,Nat.cast_mul] at he
  rw [rationalLift,rationalLift,rationalLift,← add_div,← sub_div,div_eq_iff
    (Nat.cast_ne_zero.mpr (NeZero.ne n)),← he,add_sub_cancel_left,mul_comm]

theorem cup (u : (AlgebraicClosure K)ˣ) (hu : ∀ g, actOn (l g) u.val = u.val)
    (hc : IsLocallyConstant χ) (h : ∀ g t, χ (g*t) = χ g + χ t) (g t : G) :
    ∃ m : ℤ, rationalLift χ g + rationalLift χ t - rationalLift χ (g*t) = m ∧
      (cyclic l u hu χ hc h).val g t = m • (Additive.ofMul u : Scalars K) := by
  refine ⟨carry χ g t,?_,?_⟩
  · rw [Int.cast_natCast,carry_lift h]
  rw [natCast_zsmul]
  apply Additive.toMul.injective
  rw [toMul_nsmul]
  rfl

end IntegralBoundary
end BUFM.Primes.NormSymbol

end
end


-- Positive.TheClassFormationPairingOverTheLocalField
section



/-! # The invariant and the integral connecting map in the arithmetic convention -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 280000
namespace IntegralBoundary
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {n : ℕ} [NeZero n] {χ : G → ZMod n} {l : G →* GK K}

def scalar (a : Kˣ) : (AlgebraicClosure K)ˣ :=
  Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom a

/-- Milne I, Remark 1.5(a) and Example 1.6(b). For a class formation on
the multiplicative group the right hand side uses arithmetic reciprocity. -/
structure ClassPair (R : Kˣ →* TopologicalAbelianization (GK K)) where
  inv : Invariant (MonoidHom.id (GK K))
  inj : Function.Injective inv
  evaluation : ∀ (a : Kˣ) (ψ : TopologicalAbelianization (GK K) → CompactSupport.Circle),
    (∀ g t, ψ (g*t) = ψ g + ψ t) → IsLocallyConstant ψ →
    ∀ b : GK K → ℚ, IsLocallyConstant b →
    (∀ g, (b g : CompactSupport.Circle) = ψ (projection _ g)) →
    ∀ z : ZTwo (algebraic (MonoidHom.id (GK K))),
      (∀ g t, ∃ m : ℤ, b g + b t - b (g*t) = m ∧
        z.val g t = m • (Additive.ofMul (scalar a) : Scalars K)) →
      inv (qTwo _ z) = ψ (R a)

variable [IsTopologicalGroup G]
theorem lc_character {f : TopologicalAbelianization G → CompactSupport.Circle}
    (h : IsLocallyConstant (f ∘ projection G)) : IsLocallyConstant f := by
  intro s
  exact (QuotientGroup.isQuotientMap_mk (commutator G).topologicalClosure).isOpen_preimage.mp (h s)

end IntegralBoundary
end BUFM.Primes.NormSymbol

end
end
