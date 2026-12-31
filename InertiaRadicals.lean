import UntwistRoot
import CoreBatch00331




/-! # The tame inertia characters for a fixed uniformizer -/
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
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]

structure Level (ℓ : ℕ) where
  n : ℕ
  pos : 0 < n
  good : ¬ ℓ ∣ n

instance (i : Level ℓ) : NeZero i.n := ⟨i.pos.ne'⟩

instance : Nonempty (Level ℓ) := ⟨⟨1,one_pos,(Fact.out : ℓ.Prime).not_dvd_one⟩⟩

def Level.join (i j : Level ℓ) : Level ℓ :=
  ⟨i.n * j.n, Nat.mul_pos i.pos j.pos,fun h ↦
    ((Fact.out : ℓ.Prime).dvd_mul.mp h).elim i.good j.good⟩

omit [CharZero R] [Finite (ResidueField R)] [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]
variable {π : R} (L : RootLaw R ℓ) (hπ : Irreducible π)
abbrev Mu (R : Type u) [CommRing R] [IsDomain R] (i : Level ℓ) :=
  rootsOfUnity i.n (Coefficient.Closure R)

def radical (π : R) (i : Level ℓ) : Coefficient.Closure R :=
  (IsAlgClosed.exists_pow_nat_eq (base R π) i.pos).choose

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem radical_pow (π : R) (i : Level ℓ) : (radical π i)^i.n = base R π :=
  (IsAlgClosed.exists_pow_nat_eq (base R π) i.pos).choose_spec

include L in
theorem fixed_unity (g : inertia R) (i : Level ℓ) {x : Coefficient.Closure R}
    (h : x^i.n = 1) : g.val x = x := by
  rw [L ((inertial g.val).mpr g.property) i.pos i.good h,pow_one]

include L hπ in
theorem same_multiplier (i : Level ℓ) (g : inertia R)
    {x y : Coefficient.Closure R} (hx : x^i.n = base R π) (hy : y^i.n = base R π) :
    g.val x / x = g.val y / y := by
  have hx₀ := root_nonzero hπ.ne_zero i.pos hx
  have hy₀ := root_nonzero hπ.ne_zero i.pos hy
  have he : (x/y)^i.n = 1 := by rw [div_pow,hx,← hy,div_self (pow_ne_zero _ hy₀)]
  have hh := fixed_unity L g i he
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff _ g.val.injective).mpr hy₀) hy₀] at hh
  rw [div_eq_div_iff hx₀ hy₀,hh,mul_comm]

def test (L : RootLaw R ℓ) (hπ : Irreducible π) (i : Level ℓ) :
    inertia R →* Mu R i where
  toFun g := rootsOfUnity.mkOfPowEq _ (ratio_root hπ.ne_zero i.pos (radical_pow π i) g.val)
  map_one' := by
    apply rootsOfUnity.coe_injective
    change radical π i / radical π i = 1
    exact div_self (root_nonzero hπ.ne_zero i.pos (radical_pow π i))
  map_mul' g h := by
    apply rootsOfUnity.coe_injective
    let x := radical π i
    have hx := root_nonzero hπ.ne_zero i.pos (radical_pow π i)
    have he : g.val (h.val x / x) = h.val x / x :=
      fixed_unity L g i (ratio_root hπ.ne_zero i.pos (radical_pow π i) h.val)
    rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ g.val.injective).mpr hx)] at he
    change g.val (h.val x) / x = g.val x / x * (h.val x / x)
    rw [he,mul_div_assoc,mul_comm]

theorem test_val (i : Level ℓ) (g : inertia R) :
    (test L hπ i g).val.val = g.val (radical π i) / radical π i := rfl

theorem test_formula (i : Level ℓ) (g : inertia R) {x : Coefficient.Closure R}
    (hx : x^i.n = base R π) : (test L hπ i g).val.val = g.val x / x :=
  same_multiplier L hπ i g (radical_pow π i) hx

theorem test_trivial (i : Level ℓ) (g : inertia R) {x : Coefficient.Closure R}
    (hx : x^i.n = base R π) : test L hπ i g = 1 ↔ g.val x = x := by
  rw [← (rootsOfUnity.coe_injective (M:=Coefficient.Closure R) (n:=i.n)).eq_iff]
  change (test L hπ i g).val.val = 1 ↔ _
  rw [test_formula L hπ i g hx,div_eq_one_iff_eq (root_nonzero hπ.ne_zero i.pos hx)]

theorem test_lc (i : Level ℓ) : IsLocallyConstant (test L hπ i) := by
  let x := radical π i
  have h : IsLocallyConstant (fun g : inertia R ↦ g.val x) :=
    (NormSymbol.radical_lc x).comp_continuous continuous_subtype_val
  refine (IsLocallyConstant.iff_exists_open _).mpr fun g ↦ ⟨_,h.isOpen_fiber (g.val x),rfl,?_⟩
  intro y hy
  apply rootsOfUnity.coe_injective
  change y.val x / x = g.val x / x
  rw [show y.val x = g.val x from hy]

end BUFM.PositiveBG.TameTower
end
