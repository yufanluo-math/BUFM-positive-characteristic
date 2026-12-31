import BUFM.CyclicLevels



/-! # Cofinality on the quotient by the torsion units -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.InverseBases
universe u v
open Set
variable {G : Type u} [TopologicalSpace G] [CompactSpace G]

theorem cofinal_neighbourhoods (K : ℕ → Set G) (cl : ∀ i, IsClosed (K i))
    (hd : Antitone K) {s : Set G} (ho : IsOpen s)
    (h : (⋂ i, K i) ⊆ s) : ∃ n, K n ⊆ s := by
  let U (i : ℕ) := (K i)ᶜ
  have op (i : ℕ) : IsOpen (U i) := (cl i).isOpen_compl
  have up : Monotone U := fun _ _ hij ↦ compl_subset_compl.mpr (hd hij)
  have hc : sᶜ ⊆ ⋃ i, U i := by
    intro x hx
    rw [mem_iUnion]
    by_contra! hn
    exact hx (h (mem_iInter.mpr fun i ↦ by_contra (hn i)))
  obtain ⟨n,hn⟩ := ho.isClosed_compl.isCompact.elim_directed_cover U op hc up.directed_le
  exact ⟨n,compl_subset_compl.mp hn⟩

variable {T : Type v} [Finite T]

theorem same_root (P : ℕ → T → Prop) (hd : ∀ i j, i ≤ j → ∀ t, P j t → P i t)
    (h : ∀ i, ∃ t, P i t) : ∃ t, ∀ i, P i t := by
  by_contra! hn
  choose n hn using hn
  obtain ⟨m,hm⟩ := (finite_range n).bddAbove
  obtain ⟨t,ht⟩ := h m
  exact hn t (hd _ _ (hm (mem_range_self t)) t ht)

universe w
variable {X : Type w} {R : X → Type u} [∀ i, CommRing (R i)]
    [∀ i, IsLocalRing (R i)] [∀ i, IsNoetherianRing (R i)]
    {Z : X → Type v} [∀ i, Finite (Z i)]
open IsLocalRing

/-- Allow different finite groups of roots of unity at different
places, with one depth for the entire product. -/
def congruence (a : ∀ i, G → R i) (ζ : ∀ i, Z i → R i) (c : ℕ) : Set G :=
  {x | ∀ i, ∃ t, a i x - ζ i t ∈ (maximalIdeal (R i))^c}

omit [∀ (i : X), IsNoetherianRing (R i)] [∀ (i : X), Finite (Z i)]
    [TopologicalSpace G] [CompactSpace G] in
theorem congruence_anti (a : ∀ i, G → R i) (ζ : ∀ i, Z i → R i) :
    Antitone (congruence a ζ) := by
  intro i j hij x h k
  obtain ⟨t,ht⟩ := h k
  exact ⟨t,Ideal.pow_le_pow_right hij ht⟩

omit [TopologicalSpace G] [CompactSpace G] in
theorem all_congruences (a : ∀ i, G → R i) (ζ : ∀ i, Z i → R i) :
    (⋂ c, congruence a ζ c) = {x | ∀ i, ∃ t, a i x = ζ i t} := by
  ext x
  rw [mem_iInter]
  constructor
  · intro hx i
    obtain ⟨t,ht⟩ := same_root (fun c t ↦ a i x - ζ i t ∈ (maximalIdeal (R i))^c)
      (fun _ _ hij _ hz ↦ Ideal.pow_le_pow_right hij hz) (fun c ↦ hx c i)
    have hm := Ideal.mem_iInf.mpr ht
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (R i)).ne_top,
      Ideal.mem_bot,sub_eq_zero] at hm
    exact ⟨t,hm⟩
  · intro hx c i
    obtain ⟨t,ht⟩ := hx i
    exact ⟨t,by simp [ht]⟩

theorem cofinal_congruences (a : ∀ i, G → R i) (ζ : ∀ i, Z i → R i)
    (cl : ∀ i c, IsLocallyConstant ((Ideal.Quotient.mk ((maximalIdeal (R i))^c)) ∘ a i))
    {s : Set G} (ho : IsOpen s) (h : ∀ x, (∀ i, ∃ t, a i x = ζ i t) → x ∈ s) :
    ∃ n : ℕ, 0 < n ∧ congruence a ζ n ⊆ s := by
  have H (c : ℕ) : IsClosed (congruence a ζ c) := by
    let F (i : X) := Ideal.Quotient.mk ((maximalIdeal (R i))^c)
    have e : congruence a ζ c = ⋂ i, ⋃ t, {x | (F i ∘ a i) x = F i (ζ i t)} := by
      ext x
      simp only [congruence,mem_setOf_eq,mem_iInter,mem_iUnion,Function.comp_apply,F,Ideal.Quotient.eq]
    rw [e]
    exact isClosed_iInter fun i ↦ isClosed_iUnion_of_finite fun t ↦
      (cl i c).isClosed_fiber (F i (ζ i t))
  obtain ⟨n,hn⟩ := cofinal_neighbourhoods _ H (congruence_anti a ζ) ho
    (by rw [all_congruences]; exact fun x hx ↦ h x hx)
  exact ⟨n+1,Nat.succ_pos n,(congruence_anti a ζ (Nat.le_succ n)).trans hn⟩

end BUFM.InverseBases
end
#print axioms BUFM.InverseBases.cofinal_congruences


