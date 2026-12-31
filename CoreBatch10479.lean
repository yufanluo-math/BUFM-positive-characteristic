import CoreBatch00297
import CoreBatch10364
import CoreBatch10420
import CoreBatch00345
import CoreBatch10451
import CoreBatch10215


-- AngularLocalUnit
section



/-! # Projection to units along a prescribed prime element -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R}
namespace UnitProjection

theorem positive (hπ : Irreducible π) (n : ℕ) (u : Rˣ)
    (he : parameterUnit π hπ ^ n = unitsInto R u) : n = 0 := by
  have eq : π ^ n = u.val := by
    apply into_inj
    rw [map_pow]
    exact congrArg Units.val he
  cases n with
  | zero => rfl
  | succ n =>
    have hn : residue R π = 0 := by
      by_contra h
      exact hπ.not_isUnit ((residue_ne_zero_iff_isUnit _).mp h)
    have hu := (residue_ne_zero_iff_isUnit _).mpr u.isUnit
    exact (hu (by rw [← eq,map_pow,hn,zero_pow n.succ_ne_zero])).elim

theorem unique (hπ : Irreducible π) {i j : ℤ} {u v : Rˣ}
    (h : parameterUnit π hπ ^ i * unitsInto R u = parameterUnit π hπ ^ j * unitsInto R v) :
    u = v := by
  have he : parameterUnit π hπ ^ (i-j) = unitsInto R (v/u) := by
    rw [zpow_sub,← div_eq_mul_inv,map_div,div_eq_div_iff_mul_eq_mul,mul_comm _ (parameterUnit π hπ ^ j)]
    exact h
  have eq (n : ℤ) (w : Rˣ) (hw : parameterUnit π hπ ^ n = unitsInto R w) : n = 0 := by
    rcases le_total 0 n with hn | hn
    · have h0 := positive hπ n.toNat w
        (by rw [← zpow_natCast,Int.toNat_of_nonneg hn,hw])
      omega
    have h0 := positive hπ (-n).toNat w⁻¹
      (by rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_neg,hw,map_inv])
    omega
  rw [eq _ _ he,zpow_zero] at he
  have hinj : Function.Injective (unitsInto R) := fun _ _ h' ↦
    Units.ext (into_inj (congrArg Units.val h'))
  exact (div_eq_one.mp (hinj (he.symm.trans (map_one _).symm))).symm

variable [Finite (ResidueField R)]

theorem factor (hπ : Irreducible π) (x : (FractionRing R)ˣ) :
    ∃ n : ℤ, ∃ u : Rˣ, x = parameterUnit π hπ ^ n * unitsInto R u := by
  obtain ⟨n,u,h⟩ := Local.factors hπ x.val x.ne_zero
  let v := Units.map (integralCopy R).symm.toRingHom.toMonoidHom u
  have hv : (unitsInto R v).val = u.val.val :=
    congrArg Subtype.val ((integralCopy R).apply_symm_apply u.val)
  refine ⟨n,v,Units.ext ?_⟩
  rw [Units.val_mul,Units.val_zpow_eq_zpow_val,hv]
  exact h

theorem split (hπ : Irreducible π) :
    ∃ r : (FractionRing R)ˣ →* Rˣ,
      (∀ u, r (unitsInto R u) = u) ∧ r (parameterUnit π hπ) = 1 := by
  choose n u hu using factor hπ
  have prod (x y) : u (x*y) = u x * u y := by
    apply unique (i:=n (x*y)) (j:=n x+n y) hπ
    rw [← hu,zpow_add,map_mul,mul_mul_mul_comm,← hu,← hu]
  refine ⟨MonoidHom.mk' u prod,?_,?_⟩
  · intro x
    change u (unitsInto R x) = x
    exact unique (i:=n (unitsInto R x)) (j:=0) hπ
      (by rw [← hu,zpow_zero,one_mul])
  change u (parameterUnit π hπ) = 1
  exact unique (i:=n (parameterUnit π hπ)) (j:=1) hπ
    (by rw [← hu,zpow_one,map_one,mul_one])

end UnitProjection
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- JrRecPowers
section



/-! # Profinite generation and abstract powers -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Reduction
open scoped Classical
universe u

/-- Upper bound in the rank formula of Jarden and Shusterman for the rational field. -/
def RationalRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ S : Finset (GK ℚ_[p]),
    S.card ≤ Module.finrank ℚ_[p] ℚ_[p] + 2 ∧
    Dense (Subgroup.closure (S : Set (GK ℚ_[p])) : Set (GK ℚ_[p]))

theorem RationalRank.generators (h : RationalRank) : RationalGenerators := by
  intro p _
  obtain ⟨S,hs,hd⟩ := h p
  have hle : Fintype.card S ≤ Fintype.card (Fin 3) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    rwa [Module.finrank_self] at hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let l := Function.extend e (fun s : S ↦ s.val) (fun _ ↦ (1 : GK ℚ_[p]))
  refine ⟨l,hd.mono (Subgroup.closure_mono ?_)⟩
  intro x hx
  exact ⟨e ⟨x,hx⟩,e.injective.extend_apply _ _ _⟩

/-- Corollary 2 of Nikolov and Segal for the abstract power subgroup. -/
def NikolovSegal.{a} : Prop :=
  ∀ {G : Type a} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G],
    (∃ S : Finset G, Dense (Subgroup.closure (S : Set G) : Set G)) →
    ∀ q : ℕ, 0 < q → IsOpen (Subgroup.closure {y : G | ∃ x, x ^ q = y} : Set G)

theorem NikolovSegal.powers (h : NikolovSegal.{u}) : Patch.OpenPowers.{u} := by
  intro G I _ _ _ _ _ _ _ s hs
  have hf := Set.finite_range s
  exact h (G:=G) ⟨hf.toFinset,by rw [Set.Finite.coe_toFinset]; exact hs⟩

end BUFM.PositiveBG.Journal
end
#print axioms BUFM.PositiveBG.Journal.RationalRank.generators
#print axioms BUFM.PositiveBG.Journal.NikolovSegal.powers

end


-- SerreAutomorphisms
section


/-! # Every additive automorphism of the geometric torsion is obtained from the full matrix image -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

open BUFM.Reduction BUFM.Primes
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]
variable (b : Vec.{u} p ≃+ Torsion F p)


def automorphismMatrix (f : Vec.{u} p ≃+ Vec.{u} p) : (Two (PrimeField.{u} p))ˣ where
  val := LinearMap.toMatrix' (linearize f.toAddMonoidHom)
  inv := LinearMap.toMatrix' (linearize f.symm.toAddMonoidHom)
  val_inv := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    exact LinearMap.ext fun x ↦ f.apply_symm_apply x
  inv_val := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    exact LinearMap.ext fun x ↦ f.symm_apply_apply x

theorem automorphism_mul (f : Vec.{u} p ≃+ Vec.{u} p) (v : Vec.{u} p) :
    (automorphismMatrix f).val *ᵥ v = f v := by
  change Matrix.toLin' (LinearMap.toMatrix' (linearize f.toAddMonoidHom)) v = _
  rw [Matrix.toLin'_toMatrix']
  rfl

theorem full_of_GL (h : Function.Surjective (representation b)) : Full F p := by
  intro f
  let t := (b.trans f).trans b.symm
  obtain ⟨g,hg⟩ := h (automorphismMatrix t)
  refine ⟨g,fun x ↦ ?_⟩
  obtain ⟨v,rfl⟩ := b.surjective x
  rw [← applied b g v,hg,automorphism_mul]
  exact b.apply_symm_apply _

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- SquareWeil
section



/-! # The geometric Weil pairing in a torsion basis -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

open BUFM.Reduction BUFM.Primes
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]
variable (b : Vec.{u} p ≃+ Torsion F p)

def squareLaw : Prop := Plane.intertwines (k:=PrimeField.{u} p)
  (linear b) (fun w : Mu F p 1 ↦ NormSymbol.valMu w) (fun g y ↦ actOn g y)

theorem linear_action (g : GK F) (x : Torsion F p) :
    linear b g (b.symm x) = b.symm (act p g x) := by
  change b.symm (act p g (b (b.symm x))) = _
  rw [b.apply_symm_apply]

theorem nonempty_pairing (h : squareLaw b) : Nonempty (Weil F p) := by
  obtain ⟨B,ha,hp,hn⟩ := Plane.pairingOfSquare (k:=PrimeField.{u} p)
    b (linear b) (fun w : Mu F p 1 ↦ NormSymbol.valMu w) (fun g y ↦ actOn g y)
    (act p) (linear_action b) h
  exact ⟨⟨B,ha,hp,hn⟩⟩

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- SerreExterior
section



/-! # Serre's surjectivity and the equivariant exterior square -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000
open BUFM.Primes

def SerreExterior.{a} : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime],
    ∃ b : Vec.{a} p ≃+ Torsion (ULift.{a} ℚ) p,
      Function.Surjective (representation b) ∧
      squareLaw b

theorem SerreExterior.serre (s : SerreExterior.{u}) : Serre.{u} := by
  intro p _
  obtain ⟨b,hs,he⟩ := s p
  exact ⟨⟨b⟩,full_of_GL b hs,nonempty_pairing b he⟩

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- TorsionFrame
section


/-! # Choosing the basis from a nonidentity unipotent
For N² = 0 and N nonzero, one of the two ordered pairs (N eᵢ,eᵢ)
is a basis. The argument works over every field, including F₂. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

namespace ImageTest
variable {k : Type u} [Field k]

theorem off_diagonal (N : Two k) (hn : N ≠ 0) (hs : N^2 = 0) :
    N 1 0 ≠ 0 ∨ N 0 1 ≠ 0 := by
  by_contra! h
  have h₀ (i : Fin 2) : N i i = 0 := by
    have he := congrArg (fun M : Two k ↦ M i i) hs
    fin_cases i <;> simpa [pow_two,mul_apply,Fin.sum_univ_two,h.1,h.2] using he
  apply hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h.1,h.2,h₀]

theorem frame (N : Two k) (hn : N ≠ 0) (hs : N^2 = 0) :
    ∃ P : (Two k)ˣ, (N+1)*P.val = P.val*up 1 := by
  have col (i j : Fin 2) : N i 0 * N 0 j + N i 1 * N 1 j = 0 := by
    simpa [pow_two,mul_apply,Fin.sum_univ_two] using
      congrArg (fun M : Two k ↦ M i j) hs
  rcases off_diagonal N hn hs with h|h
  · let Q : Two k := !![N 0 0,1; N 1 0,0]
    have hu : IsUnit Q := (isUnit_iff_isUnit_det Q).mpr (by
      simp [det_fin_two,Q,isUnit_iff_ne_zero,h])
    refine ⟨hu.unit,?_⟩
    change (N+1)*Q = Q * up 1
    rw [add_mul,one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up,Q,mul_apply,Fin.sum_univ_two,col]
  · let Q : Two k := !![N 0 1,0; N 1 1,1]
    have hu : IsUnit Q := (isUnit_iff_isUnit_det Q).mpr (by
      simp [det_fin_two,Q,isUnit_iff_ne_zero,h])
    refine ⟨hu.unit,?_⟩
    change (N+1)*Q = Q * up 1
    rw [add_mul,one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up,Q,mul_apply,Fin.sum_univ_two,col]

variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

theorem adapt (b : Vec.{u} p ≃+ Torsion F p) (τ : GK F)
    (hn : (representation b τ).val ≠ 1) (hs : ((representation b τ).val - 1)^2 = 0) :
    ∃ c : Vec.{u} p ≃+ Torsion F p, (representation c τ).val = up (1 : PrimeField.{u} p) := by
  obtain ⟨P,hP⟩ := frame ((representation b τ).val - 1) (sub_ne_zero.mpr hn) hs
  rw [sub_add_cancel] at hP
  let c := (vectorChange P).trans b
  refine ⟨c,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  apply c.injective
  rw [applied]
  change act p τ (b (P.val *ᵥ Pi.single i 1)) = b (P.val *ᵥ (up (1 : PrimeField.{u} p) *ᵥ Pi.single i 1))
  rw [← applied b τ,mulVec_mulVec,hP,mulVec_mulVec]

end ImageTest

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- TorsionShears
section


/-! # Generating SL₂ from one transvection and motion of its fixed line
Row operations put the moving column on the opposite axis. Conjugation
then gives every lower transvection, without a restriction on p. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

namespace ImageTest
variable {G k : Type u} [Group G] [Field k] {ρ : G →* (Two k)ˣ}

theorem opposite (hu : ∀ t, HasMatrix ρ (up t))
    {z : G} (hz : (ρ z).val 0 0 = 0) (hc : (ρ z).val 1 0 ≠ 0)
    (t : k) : HasMatrix ρ (low t) := by
  let u := t * (ρ z).val 0 1 / (ρ z).val 1 0
  have he : (ρ z).val * up u = low t * (ρ z).val := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [up,low,mul_fin_two,hz,u]
    all_goals field_simp <;> ring
  obtain ⟨y,hy⟩ := hu u
  refine ⟨z * y * z⁻¹, ?_⟩
  rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,hy,he,
    mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

theorem generate (hu : ∀ t, HasMatrix ρ (up t))
    (hm : ∃ g, (ρ g).val 1 0 ≠ 0) : Shears ρ := by
  obtain ⟨g,hg⟩ := hm
  let a := -(ρ g).val 0 0 / (ρ g).val 1 0
  obtain ⟨z,hz⟩ := Elliptic.mul (hu a) (show HasMatrix ρ (ρ g).val from ⟨g,rfl⟩)
  have h₀ : (ρ z).val 0 0 = 0 := by
    rw [hz]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp [up,a]
    all_goals field_simp <;> ring
  have h₁ : (ρ z).val 1 0 ≠ 0 := by
    rw [hz]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp [up,hg]
  intro t M h
  rcases h with rfl|rfl
  · exact hu t
  · exact opposite hu h₀ h₁ t

theorem onto (hs : Shears ρ)
    (hd : ∀ a : kˣ, ∃ g, (ρ g).val.det = a.val) : Function.Surjective ρ := by
  intro M
  obtain ⟨g,hg⟩ := hd (GeneralLinearGroup.det M)
  have he : ((ρ g)⁻¹*M).val.det = 1 := by
    rw [Units.val_mul,det_mul,show M.val.det = _ from hg.symm,← det_mul,← Units.val_mul,
      inv_mul_cancel,Units.val_one,det_one]
  obtain ⟨y,hy⟩ := determinant_one hs he
  exact ⟨g*y,by rw [map_mul,show ρ y = (ρ g)⁻¹*M from Units.ext hy,mul_inv_cancel_left]⟩

variable {p : ℕ} [Fact p.Prime] {r : G →* (Two (PrimeField.{u} p))ˣ}

theorem upper (h : HasMatrix r (up 1)) (t : PrimeField.{u} p) :
    HasMatrix r (up t) := by
  obtain ⟨n,rfl⟩ := nat_rep t
  obtain ⟨x,hx⟩ := h
  exact ⟨x^n, by rw [map_pow,Units.val_pow_eq_pow_val,hx,up_pow,mul_one]⟩

end ImageTest

end BUFM.Dwork.Binary.Elliptic.Curve
end

end
