import InertiaRadicals



/-! # The valuation of a conjugate and the product of an orbit -/
noncomputable section
namespace BUFM.PositiveBG.TameTower
open IsLocalRing Primes Tame Topology
open PlaceRing.DirectArtin.AlgebraicUnits TameGeometry.MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
open scoped Classical
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]

open Coefficient
variable {x : Closure R}

/-- Every algebraic element has a finite orbit under each individual element. -/
theorem cyclic_orbit (g : LocalGroup R) (x : Closure R) :
    ∃ n : ℕ, (g^(n+1)) x = x := by
  have hl : IsLocallyConstant (fun s : LocalGroup R ↦ s x) := NormSymbol.radical_lc x
  have hf : (Set.range (fun s : LocalGroup R ↦ s x)).Finite :=
    hl.range_finite
  haveI := hf.to_subtype
  let f : ℕ → Set.range (fun s : LocalGroup R ↦ s x) := fun n ↦ ⟨(g^n) x,g^n,rfl⟩
  have step {i j : ℕ} (h : i < j) (he : f i = f j) :
      ∃ n : ℕ, (g^(n+1)) x = x := by
    refine ⟨j-i-1, (g^i).injective ?_⟩
    rw [← AlgEquiv.mul_apply,← pow_add,show i+(j-i-1+1) = j by omega]
    exact congrArg Subtype.val he.symm
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with h|h
  · exact step h he
  exact step h he.symm

/-- On a finite orbit, divisibility in a valuation ring can only be equality up to a unit. -/
theorem integral_ratio (g : LocalGroup R) (hx : x ≠ 0) : IsIntegral R (g x / x) := by
  rcases closure_total R (g x / x) with h|h
  · exact h
  rw [inv_div] at h
  have hi (k : ℕ) : IsIntegral R (x / (g^k) x) := by
    induction k with
    | zero => rw [pow_zero,AlgEquiv.one_apply,div_self hx];exact isIntegral_one
    | succ k ih =>
      have hm := ih.mul (IsIntegral.map ((g^k).restrictScalars R).toAlgHom h)
      change IsIntegral R (x/(g^k) x * (g^k) (x / g x)) at hm
      rw [map_div₀,div_mul_div_cancel₀ ((map_ne_zero_iff _ (g^k).injective).mpr hx),
        ← AlgEquiv.mul_apply,← pow_succ] at hm
      exact hm
  obtain ⟨k,hk⟩ := cyclic_orbit g x
  have hm := IsIntegral.map (g.restrictScalars R).toAlgHom (hi k)
  change IsIntegral R (g (x / (g^k) x)) at hm
  rw [map_div₀,← AlgEquiv.mul_apply,← pow_succ',hk] at hm
  exact hm

theorem unit_ratio (g : LocalGroup R) (hx : x ≠ 0) :
    ∃ t : (ValRing R)ˣ, t.val.val = g x / x := by
  have hg := (map_ne_zero_iff g g.injective).mpr hx
  have he := integral_ratio g⁻¹ hg
  rw [show g⁻¹ (g x) = x from g.symm_apply_apply x] at he
  exact ⟨⟨⟨_,integral_ratio g hx⟩,⟨_,he⟩,
    Subtype.ext (div_mul_div_cancel₀ hx |>.trans (div_self hg)),
    Subtype.ext (div_mul_div_cancel₀ hg |>.trans (div_self hx))⟩,rfl⟩

/-- The integral orbit product is a base element and differs from a power by a unit. -/
theorem integral_orbit {z : ValRing R} (hz : z ≠ 0) :
    ∃ (d : ℕ) (a : R) (u : (ValRing R)ˣ), 0 < d ∧ a ≠ 0 ∧
      z.val^d = base R a * u.val.val := by
  let S := Set.range (fun s : LocalGroup R ↦ integralAction s z)
  have hs : S.Finite := ((localAction R).lc z).range_finite
  let T := hs.toFinset
  have ht : T.Nonempty := ⟨z,hs.mem_toFinset.mpr ⟨1,rfl⟩⟩
  have hm (g : LocalGroup R) (y : ValRing R) (hy : y ∈ T) : integralAction g y ∈ T := by
    obtain ⟨t,rfl⟩ := hs.mem_toFinset.mp hy
    exact hs.mem_toFinset.mpr ⟨g*t,rfl⟩
  let b := ∏ y ∈ T, y
  have he : ∀ g, (localAction R).act g b = b := by
    intro g
    change integralAction g (∏ y ∈ T, y) = ∏ y ∈ T, y
    rw [map_prod]
    apply Finset.prod_bij (fun y _ ↦ integralAction g y) (hm g)
    · intro y _ v _ hy
      exact Subtype.ext (g.injective (congrArg Subtype.val hy))
    · intro y hy
      exact ⟨_,hm g⁻¹ y hy,Subtype.ext (g.apply_symm_apply y.val)⟩
    · intros; rfl
  obtain ⟨a,ha⟩ := local_fixed b he
  have hx : z.val ≠ 0 := fun h ↦ hz (Subtype.ext h)
  have hu (y : ValRing R) (hy : y ∈ T) :
      ∃ u : (ValRing R)ˣ, z.val = y.val * u.val.val := by
    obtain ⟨g,rfl⟩ := hs.mem_toFinset.mp hy
    obtain ⟨t,ht⟩ := unit_ratio g⁻¹ ((map_ne_zero_iff g g.injective).mpr hx)
    refine ⟨t,?_⟩
    change z.val = g z.val * _
    rw [ht,show g⁻¹ (g z.val) = z.val from g.symm_apply_apply z.val,
      mul_div_cancel₀ _ ((map_ne_zero_iff g g.injective).mpr hx)]
  choose! u hu' using hu
  have hb : base R a = ∏ y ∈ T, y.val := by
    change base R a = ∏ y ∈ T, (ValRing R).val y
    rw [← map_prod]
    exact congrArg Subtype.val ha
  have hp : z.val ^ T.card = base R a * (∏ y ∈ T, u y).val.val := by
    rw [hb,Units.coe_prod]
    change _ = _ * (ValRing R).val _
    rw [map_prod,← Finset.prod_mul_distrib,← Finset.prod_const]
    exact Finset.prod_congr rfl hu'
  refine ⟨T.card,a,_,Finset.card_pos.mpr ht,?_,hp⟩
  intro h
  rw [h,map_zero,zero_mul] at hp
  exact pow_ne_zero _ hx hp

end BUFM.PositiveBG.TameTower
end
