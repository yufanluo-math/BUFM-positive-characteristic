import CoreBatch00456
import CoreBatch00726
import CoreBatch00544
import CoreBatch00127


-- Positive.AnInvariantFlagForMonodromyAndFrobeniusTogether
section




/-! # A common flag for deep inertia and geometric Frobenius -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 2100000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

variable {G : Type w} [Group G] {r : G →* GL ι k} {D N : Subgroup G} {g x y : G}

variable {s : G →* GL ι k}

omit [CharZero k] [IsAlgClosed k] [Nonempty ι] in
theorem keeps_monodromy {Y : Module.End k (ι → k)} {q : k}
    (hY : Long Y) (he : ∀ z, Y (action M z) = q • action M (Y z))
    (hA : Block A) (hc : Commute Y (action A)) (hw : Keeps A W) :
    Keeps M W := by
  have hy (v) (hv : v ∈ W) : Y v ∈ W := by
    rw [hA.unique hw,LinearMap.mem_ker] at hv ⊢
    rw [← Module.End.mul_apply,← ((hc.sub_right (Commute.one_right _)).pow_right _).eq,
      Module.End.mul_apply,hv,map_zero]
  have hs (a : ℕ) (v) : (Y ^ a) (action M v) = q^a • action M ((Y^a) v) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,he,smul_smul,pow_succ,
        Module.End.mul_apply]
  intro v hv
  rw [hY.unique W hy,LinearMap.mem_ker] at hv ⊢
  rw [hs,hv,map_zero,smul_zero]

omit [CharZero k] [IsAlgClosed k] [Nonempty ι] in
theorem monodromy_unipotent {Y : Module.End k (ι → k)} {t : k}
    (hY : Long Y) (ht : t ≠ 0) (m : ℕ) (b : ℕ → k)
    (hA : action A - 1 = t • Y + ∑ i ∈ Finset.range m, b i • Y^(i+2)) :
    Block A ∧ Commute Y (action A) := by
  constructor
  · rw [Block,hA]
    exact hY.polynomial ht m b
  rw [← sub_add_cancel (action A) 1,hA]
  exact ((Commute.refl Y).smul_right t |>.add_right (Commute.sum_right _ _ _
    (fun _ _ ↦ ((Commute.refl Y).pow_right _).smul_right _))).add_right
      (Commute.one_right _)

end BUFM.SingleBlock

end

noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 2100000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

variable {G : Type w} [Group G] {r : G →* GL ι k} {D N : Subgroup G} {g x y : G}

variable {s : G →* GL ι k}

omit [IsAlgClosed k] [CharZero k] [Nonempty ι] in
theorem IdentityPart.some_power (h : IdentityPart r H) (x : G) :
    ∃ m : ℕ, 0 < m ∧ (r x)^m ∈ H := by
  obtain ⟨V,_,hf,ht⟩ := minimal_hull r
  obtain ⟨m,hm,_,he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hf.index_ne_zero x
  refine ⟨m,hm,h.largest (hull (V.map r)) (hull_mono ?_) (hull_closed _)
    (connected_hull ht) (le_hull _ ⟨_,he,map_pow r _ _⟩)⟩
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

theorem common_block_flag (L : BorelLaws.{u}) (h : IdentityPart r H)
    {Y : Module.End k (ι → k)} {q : k}
    (hY : Long Y) (he : ∀ z, Y (action (r y) z) = q • action (r y) (Y z))
    (hA : Block (r x)) (hc : Commute Y (action (r x))) (hf : AllPowers (r y)) :
    ∃ (A M P : GL ι k), A ∈ H ∧ Block A ∧ M ∈ H ∧ AllPowers M ∧
      (∀ i, Keeps A (flag P i)) ∧ ∀ i, Keeps M (flag P i) := by
  obtain ⟨a,ha,h₁⟩ := h.some_power x
  obtain ⟨m,hm,h₂⟩ := h.some_power y
  have hL := PositiveBG.groups_of_borel L
  obtain ⟨B,hB,hb⟩ := hL.cover H h.closed h.connected _ h₁
  obtain ⟨P,hP⟩ := hL.triangular B hB.toSoluble
  refine ⟨_,_,P,h₁,hA.power ha,h₂,?_,fun i ↦ hP i _ hb,?_⟩
  · intro i hi
    rw [← pow_mul]
    exact hf _ (Nat.mul_pos hm hi)
  · intro i
    have h' : Commute Y (action ((r x)^a)) := by rw [map_pow];exact hc.pow_right a
    exact (keeps_monodromy hY he (hA.power ha) h' (hP i _ hb)).power m

end BUFM.SingleBlock

end
end


-- Positive.EveryCyclotomicRestrictionFromOneLocalMonodromyBlock
section



/-! # All finite extensions and all open cosets from one block -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 2100000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

variable {G : Type w} [Group G] {r : G →* GL ι k} {D N : Subgroup G} {g x y : G}

variable {s : G →* GL ι k}

/-- A single nilpotent block at one place suffices. The deep inertia
operator occurs only through the linear term of its polynomial in
monodromy. The second local datum is the covariance under a geometric
Frobenius. No Frobenius spectrum or invariant flag is assumed. -/
theorem single_monodromy_cosets [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (L : BorelLaws.{u}) (hr : Simple r.range)
    {Y : Module.End k (ι → k)} (hY : Long Y) {q : ℕ} (hq : 1 < q)
    (he : ∀ z, Y (action (r y) z) = (q : k) • action (r y) (Y z))
    {t : k} (ht : t ≠ 0) (m : ℕ) (b : ℕ → k)
    (hA : action (r x) - 1 = t • Y + ∑ i ∈ Finset.range m, b i • Y^(i+2))
    {Q : Type v} [CommGroup Q] (χ : G →* Q) :
    (∀ (V : Subgroup G) [V.FiniteIndex], Simple ((χ.ker ⊓ V).map r)) ∧
    ∀ (U : Subgroup χ.ker), IsOpen (U : Set χ.ker) →
      Simple (U.map (r.comp χ.ker.subtype)) ∧
      ∀ g : G, (∃ t ∈ U, (r (t.val * g)).val.charpoly.Separable) ∧
        ∃ t ∈ U, (r (g * t.val)).val.charpoly.Separable := by
  obtain ⟨H,h⟩ := identity_part r
  obtain ⟨h₁,h₂⟩ := monodromy_unipotent hY ht m b hA
  obtain ⟨A,M,P,ha,hu,hM,hf,hp,hm⟩ :=
    common_block_flag L h hY he h₁ h₂ (all_powers_of_covariance hY hq he)
  refine ⟨?_,open_kernel_cosets L hr h ha hu hM hf hp hm χ⟩
  intro V _
  rw [inf_comm]
  exact h.simple_on_kernel L Reduction.Density.image_spanning hr ha hu χ V

end BUFM.SingleBlock

end

noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 2100000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

open Primes Reduction
variable {F : Type u} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {r : GK F →* GL ι k} {x y : GK F}

/-- Restriction to the cyclotomic kernel of every finite extension,
for every choice of the embedding of the absolute groups. -/
theorem single_block_extension
    (L : BorelLaws.{u}) (hr : Simple r.range)
    {Y : Module.End k (ι → k)} (hY : Long Y) {q : ℕ} (hq : 1 < q)
    (he : ∀ z, Y (action (r y) z) = (q : k) • action (r y) (Y z))
    {t : k} (ht : t ≠ 0) (m : ℕ) (b : ℕ → k)
    (hA : action (r x) - 1 = t • Y + ∑ i ∈ Finset.range m, b i • Y^(i+2)) :
    (∀ (K : Type u) [Field K] [NumberField K] [Algebra F K] (V : FieldView F K),
      Simple ((epsilon K p).ker.map (r.comp V.emb))) ∧
    ∀ (U : Subgroup (epsilon F p).ker), IsOpen (U : Set (epsilon F p).ker) →
      ∀ g : GK F, (∃ h ∈ U, (r (h.val*g)).val.charpoly.Separable) ∧
        ∃ h ∈ U, (r (g*h.val)).val.charpoly.Separable := by
  haveI := top_group (K := F)
  haveI := compact_galois (K := F)
  haveI : TotallyDisconnectedSpace (GK F) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  obtain ⟨h,hu⟩ := single_monodromy_cosets L hr hY hq he ht m b hA (epsilon F p)
  refine ⟨?_,fun U hU ↦ (hu U hU).2⟩
  intro K _ _ _ V
  haveI := V.finite
  haveI : V.emb.range.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  have heq : (epsilon K p).ker.map V.emb = (epsilon F p).ker ⊓ V.emb.range := by
    ext g
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(V.cyclotomic p z).trans hz,⟨z,rfl⟩⟩
    rintro ⟨hg,z,rfl⟩
    exact ⟨z,(V.cyclotomic p z).symm.trans hg,rfl⟩
  rw [← Subgroup.map_map,heq]
  exact h V.emb.range

end BUFM.SingleBlock

end
end
