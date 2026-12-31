import CoreBatch00325
import CoreBatch00116


-- BUFM.InitialSpread
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000
variable {f : R →+* ResidueField Λ} {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {g : Λ →+* B} {μ : Z →* Bˣ}
variable [Fintype (Cells Q)] {r : Reps L ι Λ}


def Spread (N : Marking L p ρ C hS A) (t₀ : N.words.B.U →* Point e ω)
    (r : Reps L ι Λ) : Prop :=
  ∃ ys : Cells Q → N.words.B.U, (∀ a, N.base.q (N.run.v (ys a)) = 1) ∧
    basisDet Q (fun a ↦ (t₀ (ys a)).mat.val) ≠ 0 ∧
    ∀ (i : T) (x : L.oldGroup i) (j b : ι), ∃ a ∈ maximalIdeal Λ,
      ((r i x).val - 1) j b = basisDet Q (fun z ↦ (t₀ (ys z)).mat.val) ^ 8 * a

theorem pull_spread (h : IntegralLift ρ S t) (hv : v.comp N.M.π = t)
    (hb : MinorBound p L t r) : N.Spread (N.pullWords v) r := by
  obtain ⟨y,hy,hn,hm⟩ := hb
  choose u hu using fun z ↦ N.words_onto (N.M.π (y z))
  have hu' (z) : N.pullWords v (u z) = t (y z) :=
    (congrArg v (hu z)).trans (DFunLike.congr_fun hv (y z))
  have he : Point.tags.comp t = tag ρ := MonoidHom.ext h.tags
  refine ⟨u,fun z ↦ ?_,?_,?_⟩
  · rw [hu]
    rw [he,N.kernel_pair] at hy
    exact hy z
  · simp only [hu']
    exact hn
  simp only [hu']
  exact hm

omit [Fintype (Cells Q)] [IsLocalRing Λ] in
theorem pull_regular (hv : v.comp N.M.π = t)
    (hy : ∀ i : N.J, ∃ x : (paired p (tag ρ)).ker,
      Discriminant.value (t x.val).mat.val ≠ 0 ∧ N.M.π x.val = N.y i) :
    ∀ i : N.J, Discriminant.value (N.pullWords v (N.words.m.frob i)).mat.val ≠ 0 := by
  intro i
  obtain ⟨x,hx,he⟩ := hy i
  have hh : N.pullWords v (N.words.m.frob i) = t x.val := by
    change v (N.run.v ((N.G.α N.J).m.frob i)) = _
    rw [N.run.words.at_frob]
    exact (congrArg v he.symm).trans (DFunLike.congr_fun hv _)
  rw [hh]
  exact hx

end Marking
end BUFM.Primes

end
end


-- BUFM.InitialWitness
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000
variable {f : R →+* ResidueField Λ} {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {g : Λ →+* B} {μ : Z →* Bˣ}
variable [Fintype (Cells Q)] {r : Reps L ι Λ}


variable [CharP (ResidueField Λ) p] [Finite (ResidueField Λ)]
    [IsHausdorff (maximalIdeal Λ) Λ] {j : ResidueField R →+* ResidueField Λ}
    {u₀ : N.coords → Λ}

/-- A single global word representation works for all local factors. -/
theorem initial_witness (i : T) (hc : N.Centers j u₀)
    (h : ExactLift ρ S t f) (hj : ∀ x, j (residue R x) = f x)
    (hr : ∀ i (x : L.oldGroup i), r i x = (t x.val).mat)
    (hb : MinorBound p L t r)
    (hy : ∀ i : N.J, ∃ x : (paired p (tag ρ)).ker,
      Discriminant.value (t x.val).mat.val ≠ 0 ∧ N.M.π x.val = N.y i) :
    ∃ v : N.M.G →* Point e ω, AdicPoints v ∧ v.comp N.M.π = t ∧
      Global N.words.m N.run.seq.kernels i (N.pullWords v) 1 0 ∧
      N.Near ω u₀ (RingHom.id Λ) (N.pullWords v) 1 0 ∧
      N.fitted (N.pullWords v) 1 r ∧
      (∀ k : N.J, Discriminant.value (N.pullWords v (N.words.m.frob k)).mat.val ≠ 0) ∧
      N.Spread (N.pullWords v) r := by
  obtain ⟨v,ha,hv⟩ := N.to_source h.integral
  refine ⟨v,ha,hv,N.pull_global h.integral ha hv i,?_,N.pull_fitted hv hr,
    N.pull_regular hv hy,N.pull_spread h.integral hv hb⟩
  apply N.pull_near h.integral hv hc (fun _ ↦ rfl)
  intro x a b
  rw [identity_residue,hj,h.entries]

end Marking
end BUFM.Primes

end
end
