import KummerCharacterTheory

/-! # Uniform triangularity on a family of nonarchimedean discs

A character of the geometric group additive modulo a prime power is
represented by a Kummer class. Splitting in formal fibres and the
arithmetic action at zero give its local conditions. The Galois estimate
for this class implies triangularity with the same diagonal characters.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

theorem char_transfer {M : Type v} [Field M] (f : K →+* M) : CharZero M := by
  constructor
  intro i j h
  apply Nat.cast_injective (R:=K)
  apply f.injective
  rwa [map_natCast,map_natCast]

scoped instance charF : CharZero (F K) := char_transfer (base K)
scoped instance charW : CharZero (W K) := char_transfer ((series K).comp (PowerSeries.C K))

abbrev A (K : Type u) [NormedField K] [IsUltrametricDist K] := AlgebraicClosure (F K)
abbrev T (K : Type u) [NormedField K] := AlgebraicClosure (W K)
abbrev G (K : Type u) [NormedField K] [IsUltrametricDist K] := A K ≃ₐ[F K] A K
abbrev H (K : Type u) [NormedField K] := T K ≃ₐ[W K] T K

abbrev ofF (K : Type u) [NormedField K] [IsUltrametricDist K] := algebraMap (F K) (A K)
abbrev ofW (K : Type u) [NormedField K] := algebraMap (W K) (T K)

scoped instance galF : IsGalois (F K) (A K) := IsAlgClosure.isGalois _ _
scoped instance galW : IsGalois (W K) (T K) := IsAlgClosure.isGalois _ _

/-- At each interior point the section of the geometric Galois group
from the formal Laurent series field acts trivially on the cover tower. -/
def Unbranched (θ : G K →* Γ) : Prop :=
  ∀ b : K, ∀ hb : ‖b‖ < 1, ∃ j : A K →+* T K,
    (∀ z, j (ofF K z) = ofW K (chart hb z)) ∧
    ∀ g : H K, ∃ t : G K, (∀ y, g (j y) = j (t y)) ∧ θ t = 1

/-- The chosen action at the centre normalizes the geometric action
and induces the coefficient action with the prescribed scale. -/
def Conjugates (θ : G K →* Γ) (L : BUFM.Sen.Action S K) (σ : S → Γ)
    {c : K} (hc : c ≠ 0) : Prop :=
  ∀ s, ∃ j : A K →+* A K, (∀ z, j (ofF K z) = ofF K (twistF (isom L s) hc z)) ∧
    ∀ g : G K, ∃ t : G K, (∀ y, g (j y) = j (t y)) ∧
      θ g = σ s * θ t * (σ s)⁻¹

def Restricts (θ θ' : G K →* Γ) {a : K} (ha : ‖a‖ < 1) (hn : a ≠ 0) : Prop :=
  ∃ j : A K →+* A K, (∀ z, j (ofF K z) = ofF K (stepMap ha hn z)) ∧
    ∀ g : G K, ∃ t : G K, (∀ y, g (j y) = j (t y)) ∧ θ' g = θ t

end BUFM.Motion.Local
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

variable {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ} {c a : K}
    {hc : c ≠ 0} {ha : ‖a‖ < 1} {hn : a ≠ 0}
    {δ : G K →* (F K)ˣ} {x : F K} {y : A K}

theorem Restricts.le (h : Restricts θ θ' ha hn) : θ'.range ≤ θ.range := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨j,hj,H⟩ := h
  obtain ⟨t,_,he⟩ := H g
  exact ⟨t,he.symm⟩

theorem Unbranched.powers {q : ℕ} (h : Unbranched θ)
    (hr : Radical δ q x y)
    (hk : ∀ t, θ t = 1 → δ t = 1) : LocallyPower q x := by
  intro b hb
  obtain ⟨j,hj,H⟩ := h b hb
  apply hr.at_fibre _ j hj
  intro g
  obtain ⟨t,ht,he⟩ := H g
  exact ⟨t,ht,hk t he⟩

theorem Restricts.trivial (h : Restricts θ θ' ha hn)
    (hr : Radical δ (p^d) x y) {e : ℕ} (he : e ≤ d)
    (power : ∃ z, stepMap ha hn x = z ^ (p^e)) (g : G K) :
    ∃ t, θ' g = θ t ∧ (δ t:F K) ^ (p^(d-e)) = 1 := by
  obtain ⟨j,hj,H⟩ := h
  obtain ⟨t,ht,hg⟩ := H g
  obtain ⟨z,hz⟩ := power
  exact ⟨t,hg,hr.restrict (base K) (stepMap ha hn) j hj (pow_pos hp.out.pos e)
    (by rw [← pow_add,Nat.sub_add_cancel he]) hz g t ht⟩

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

variable {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ} {c a : K}
    {hc : c ≠ 0} {ha : ‖a‖ < 1} {hn : a ≠ 0}
    {δ : G K →* (F K)ˣ} {x : F K} {y : A K}

variable {ε : S → ℤ_[p]} {ζ : K}
def Cyclo (L : BUFM.Sen.Action S K) (ε : S → ℤ_[p]) : Prop :=
  ∀ d : ℕ, ∃ ζ, IsPrimitiveRoot ζ (p^d) ∧ ∀ s : S, L.act s ζ = ζ ^ exponent d (ε s)

theorem twist_base (s : S) (hc : c ≠ 0) (u : K) :
    twistF (isom L s) hc (base K u) = base K (L.act s u) := by
  unfold base
  rw [RingHom.comp_apply,RingHom.comp_apply,twistF_inc]
  apply congrArg (inc K)
  apply Subtype.ext
  rw [twistB_val]
  change act (law L s) _ (PowerSeries.C K u) = PowerSeries.C K (L.act s u)
  rw [act,RingHom.comp_apply,PowerSeries.map_C,rescale_constant]
  rfl

theorem Conjugates.eigen (h : Conjugates θ L σ hc)
    (j : BUFM.Sen.Rational.Scalars L p)
    (hz : IsPrimitiveRoot (base K ζ) (p^d))
    (hs : ∀ s : S, L.act s ζ = ζ ^ exponent d (ε s))
    {f : Γ → ℚ_[p]} (hint : ∀ g, ‖(f ∘ θ) g‖ ≤ 1) (hd : Defect d (f ∘ θ))
    (he : ∀ s, ∀ g ∈ θ.range, (ε s:ℚ_[p])^k * f (σ s*g*(σ s)⁻¹) = f g)
    (hr : Radical (symbol hz hint hd) (p^d) x y) :
    Eigen (isom L) (fun s ↦ j.val (ε s : ℚ_[p])^(k+1)) hc (p^d) x := by
  intro s
  obtain ⟨J,HJ,hJ⟩ := h s
  have ht : twistF (isom L s) hc (base K ζ) = (base K ζ) ^ exponent d (ε s) := by
    rw [twist_base,hs,map_pow]
  let m := (ε s)^(k+1)
  obtain ⟨z,hz'⟩ := hr.conjugate _ J HJ (e:=exponent d m) (by
    intro g
    obtain ⟨t,hh,heq⟩ := hJ g
    refine ⟨t,hh,symbol_conjugate hz hint hd _ ht (k:=k) ?_⟩
    rw [Function.comp_apply,heq,he s (θ t) ⟨t,rfl⟩]
    rfl)
  refine ⟨_,z,?_,hz'⟩
  simpa only [m,PadicInt.coe_pow,map_pow] using Kummer.approx (d:=d) j.val j.norm m

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

variable {θ θ' : G K →* Γ} {L : BUFM.Sen.Action S K} {σ : S → Γ} {c a : K}
    {hc : c ≠ 0} {ha : ‖a‖ < 1} {hn : a ≠ 0}
    {δ : G K →* (F K)ˣ} {x : F K} {y : A K}

variable {ε : S → ℤ_[p]} {N r : ℕ}

/-- On an unbranched cover the scalar estimate follows from the spectral gap.
The twist on the Kummer class has exponent k+1. -/
theorem gain (j : BUFM.Sen.Rational.Scalars L p) (cyc : Cyclo L ε)
    (gap : Gap (law L) (fun s ↦ j.val (ε s:ℚ_[p])^(k+1)) ((p:ℝ)^N))
    (hθ : Continuous θ) (hu : Unbranched θ)
    (hσ : Conjugates θ L σ hc) (hdn : Restricts θ θ' ha hn)
    (hz : ‖a‖^(p^r) ≤ (p:ℝ)⁻¹)
    (f : Γ → ℚ_[p]) (hf : Continuous f)
    (hi : ∀ g ∈ θ.range, ‖f g‖ ≤ 1)
    (he : ∀ s, ∀ g ∈ θ.range, (ε s:ℚ_[p])^k * f (σ s*g*(σ s)⁻¹) = f g)
    (hd : ∀ g ∈ θ.range, ∀ h ∈ θ.range, Small d (f (g*h)-f g-f h)) :
    ∀ g ∈ θ'.range, Small (d-(N+1+r)) (f g) := by
  have hint : ∀ g, ‖(f ∘ θ) g‖ ≤ 1 := fun g ↦ hi _ ⟨g,rfl⟩
  have hadd : Defect d (f ∘ θ) := by
    intro g h
    rw [Function.comp_apply,map_mul]
    exact hd _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
  obtain ⟨ζ,hζ,hs⟩ := cyc d
  have h0 := hζ.map_of_injective (base K).injective
  obtain ⟨x,y,hxy⟩ := radical (symbol_range h0 hint hadd)
    (symbol_open h0 hint hadd (hf.comp hθ)) (symbol_power h0 hint hadd)
  have hpw := hu.powers hxy (by
    intro t ht
    apply (symbol_one h0 hint hadd _).mpr
    rw [Function.comp_apply,ht,← θ.map_one]
    exact (symbol_one h0 hint hadd 1).mp (map_one _))
  have comp : Compatible p K := fun l ↦ by rw [← j.norm (l:ℚ_[p]),map_natCast]
  have hpow := smaller comp gap hxy.nonzero hpw
    (hσ.eigen j h0 hs hint hadd he hxy) ha hn hz
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,ht,hk⟩ := hdn.trivial hxy (Nat.sub_le d (N+1+r)) hpow g
  rw [ht]
  exact decay h0 hint hadd (Nat.sub_le d (N+1+r)) (g:=t) hk

end BUFM.Motion.Local
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Local
open scoped Classical
open Disc Kummer
universe u v w
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S] {p d k : ℕ} [hp : Fact p.Prime]

open BUFM.Sen BUFM.Sen.Rational
def Family (p : ℕ) (θ : ℕ → G K →* Γ) (L : BUFM.Sen.Action S K) (σ : S → Γ) : Prop :=
  ∀ r, Continuous (θ r) ∧ Unbranched (θ r) ∧
    (∃ (c : K) (hc : c ≠ 0), Conjugates (θ r) L σ hc) ∧
    ∃ (a : K) (ha : ‖a‖ < 1) (hn : a ≠ 0),
      ‖a‖^(p^r) ≤ (p:ℝ)⁻¹ ∧ Restricts (θ r) (θ (r+1)) ha hn

variable {σ : S → Γ} {L : Action S K} {M : ℕ} {χ : S →* ℚ_[p]} {ε : S → ℤ_[p]}
    {V : OpenSubgroup S} {d₀ : ℝ}
universe w'
variable {ι : Type w'} [Fintype ι] [DecidableEq ι]

/-- Uniform triangularity near a split centre. The required initial congruence
is independent of the system of discs and the representation. -/
theorem triangular (j : Scalars L p) (cyc : Cyclo L ε)
    (R : Roots K p) (hz : R.z ∈ L.K V) (hd : 0 ≤ d₀) (hA : L.Approx d₀)
    (hχ : Continuous χ) (hinf : (Set.range χ).Infinite) (hc : ∀ s, χ s = ↑(ε s))
    (M : ℕ) (σ : S → Γ) :
    ∃ N : ℕ, ∀ θ : ℕ → G K →* Γ, Family p θ L σ →
      ∀ (ρ : Γ →* Matrix ι ι ℚ_[p]) (n : ι → ℕ), (∀ i, n i ≤ M) →
      (∀ i j, Continuous (fun g ↦ delta ρ g i j)) →
      (∀ s i j, χ s ^ n i * ρ (σ s) i j = (1 : Matrix ι ι ℚ_[p]) i j) →
      (∀ g ∈ (θ 0).range, ∀ i j, Small N (delta ρ g i j)) →
      ∀ x y, (∀ i j, i ≠ j → ρ y i j = 0) →
        (∀ r, x*y⁻¹ ∈ (θ r).range) → ∀ i j, n j ≤ n i → ρ x i j = ρ y i j := by
  obtain ⟨b,hb⟩ := Spectral.simultaneous R hz hd hA j hχ hinf M
  refine ⟨Motion.depth (b+1) M 0,?_⟩
  intro θ hθ ρ n hn hρ he h₀
  have anti : Antitone (fun i ↦ (θ i).range) := by
    apply antitone_nat_of_succ_le
    intro i
    obtain ⟨_,_,_,_,ht⟩ := (hθ i).2.2.2
    exact ht.le
  have est : TwistEstimate (fun i ↦ (θ i).range) σ χ Continuous (b+1) M := by
    intro r d k hk f hf hi hs
    obtain ⟨ht,hu,⟨c,hc',hσ⟩,a,ha,han,hz',hrest⟩ := hθ r
    have h := hb k hk
    simp only [hc] at h hs
    exact gain j cyc h ht hu hσ hrest hz' f hf hi hs
  exact transported anti est hn he hρ h₀

end BUFM.Motion.Local
end



#print axioms BUFM.Motion.Local.gain
#print axioms BUFM.Motion.Local.triangular

