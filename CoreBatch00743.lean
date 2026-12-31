import CoreBatch00738
import CoreBatch00200
import CoreBatch00209
import CoreBatch00732
import CoreBatch00198
import CoreBatch00229
import CoreBatch00733
import CoreBatch00737
import CoreBatch00236
import BUFM.AdicLimit
import CoreBatch00191


-- Positive.HalfWeight
section




/-! # The half-integral shift obtained by principal square-root correction in odd residue characteristic -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Correction Isobaric Polar Primes PadicInt
namespace AtCoefficient
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    {D : Curves.Valuation.{u} p} {R : Type u} [CommRing R] [IsLocalRing R]
    {G : Type u} [Group G] [TopologicalSpace G] {χ ψ : G →* Rˣ}

variable {κ : ℤ_[p] →+* D.D} {δ : GK K →* D.Dˣ} {m : ℤ}

omit [NumberField K] in
theorem half_shift (hp : p ≠ 2) (hd : IsLocallyConstant δ)
    (s : PrincipalRoot (δ / cyclicPower K κ m)) :
    IntegralChar s.r ∧ PotentialShift κ s.r := by
  have h₂ := odd_residue_two (ResidueField D.D) hp
  refine ⟨((integral_of_lc hd).div (cyclic_lc κ m)).root h₂ s,?_⟩
  let H : OpenNormalSubgroup (GK K) := ⟨⟨δ.ker,hd.isOpen_fiber 1⟩,δ.normal_ker⟩
  intro v w hw
  refine ⟨H,-m,?_⟩
  intro x hx hk
  refine ⟨fun h ↦ (hp h).elim,fun _ ↦ ⟨s.red x,?_⟩⟩
  rw [s.square,MonoidHom.div_apply,show δ x = 1 from hk,one_div,zpow_neg]
  rfl

omit [NumberField K] in
theorem dyadic_shift (hp : p = 2) (κ : ℤ_[p] →+* D.D) (m : ℤ) :
    PotentialShift κ (cyclicPower K κ m) := by
  intro v w hw
  let H : OpenNormalSubgroup (GK K) := ⟨⟨⊤,isOpen_univ⟩,⟨fun _ _ _ ↦ trivial⟩⟩
  exact ⟨H,m,fun _ _ _ ↦ ⟨fun _ ↦ rfl,fun h ↦ (h hp).elim⟩⟩

omit [NumberField K] in
theorem finite_shift (κ : ℤ_[p] →+* D.D) (hd : IsLocallyConstant δ) :
    PotentialShift κ δ := by
  let H : OpenNormalSubgroup (GK K) := ⟨⟨δ.ker,hd.isOpen_fiber 1⟩,δ.normal_ker⟩
  intro v w hw
  refine ⟨H,0,?_⟩
  intro x hx hk
  simp only [show δ x = 1 from hk,Admissible,zpow_zero,Units.val_one,map_one,one_pow,
    and_self,implies_true]

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.TamePrecision
section



/-! # Locally constant Teichmüller multipliers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Correction Isobaric Polar Primes PadicInt
namespace AtCoefficient
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    {D : Curves.Valuation.{u} p} {R : Type u} [CommRing R] [IsLocalRing R]
    {G : Type u} [Group G] [TopologicalSpace G] {χ ψ : G →* Rˣ}

variable {k : Type u} [Field k] [Finite k] [IsAdicComplete (maximalIdeal R) R]

theorem tame_lc (f : k →+* ResidueField R) {ν : G →* kˣ} (h : IsLocallyConstant ν) :
    IsLocallyConstant (tameCharacter f ν) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h g] with x hx
  exact tame_same (unit_number f) ((lift_tame f ν).choose_spec.1 x)
    ((lift_tame f ν).choose_spec.1 g)
    (by rw [← tameCharacter.scalar,← tameCharacter.scalar,hx])

omit [NumberField K] in
theorem principal_cyclic {B : Type u} [CommRing B] [IsLocalRing B] [Finite (ResidueField B)]
    {Z : Type u} [Group Z] {η : Z →* Bˣ} {j : GK K →* Z}
    (f : ResidueField B →+* ResidueField D.D) (hp : p ≠ 2)
    (κ : ℤ_[p] →+* D.D) (m : ℤ) (h : IsLocallyConstant (reducedFactor η j))
    (he : ∀ x, residue D.D (cyclicPower K κ m x).val = f (residue B (η (j x)).val)) :
    ∃ s : PrincipalRoot (seedFactor f η j / cyclicPower K κ m),
      IntegralChar s.r ∧ PotentialShift κ s.r := by
  obtain ⟨s⟩ := principal_correction (odd_residue_two _ hp) he
  exact ⟨s,half_shift hp (tame_lc f h) s⟩

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.TwistReductions
section



/-! # Finite level continuity under twisting and integral conjugation -/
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

theorem scalar_levels (hs : ∀ n, IsLocallyConstant (modLevel s n)) (ht : IntegralChar θ) (n : ℕ) :
    IsLocallyConstant (modLevel (twist s θ) n) := by
  let f := truncate R n
  have ih := ((ht n).prodMk (hs n)).comp (fun z ↦ z.1.val • z.2)
  have he : ⇑(modLevel (twist s θ) n) = fun x ↦ (coeffMod R n (θ x)).val • modLevel s n x := by
    funext x
    change f.mapMatrix ((θ x).val • (s x).val) = f (θ x).val • f.mapMatrix (s x).val
    exact Matrix.map_smul' f _ _ (map_mul f)
  rw [he]
  exact ih

theorem basis_levels (hs : ∀ n, IsLocallyConstant (modLevel s n)) (P : GL ι R) (n : ℕ) :
    IsLocallyConstant (modLevel (rebasis P s) n) := by
  let f := (truncate R n).mapMatrix (m := ι)
  have he : ⇑(modLevel (rebasis P s) n) = fun x ↦ f P.inv * modLevel s n x * f P.val := by
    funext x
    change f (P.inv * (s x).val * P.val) = _
    rw [map_mul,map_mul]
    rfl
  rw [he]
  exact (hs n).comp (fun z ↦ f P.inv * z * f P.val)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TwistSteinberg
section


/-! # The single-block model survives twists of finite order on the cyclotomic kernel -/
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

def KernelFinite (p : ℕ) [Fact p.Prime] (θ : GK K →* Rˣ) : Prop :=
  ∀ x ∈ (epsilon K p).ker, ∃ m : ℕ, 0 < m ∧ θ (x^m) = 1

theorem steinberg_twist (hs : SteinbergModel p s) (ht : IntegralChar θ)
    (hu : KernelFinite p θ) : SteinbergModel p (twist s θ) := by
  obtain ⟨k,_,_,_,j,r,he,⟨Z⟩,htr⟩ := hs.realize
  obtain ⟨m,hm,hx⟩ := hu Z.u Z.kernel
  let c := (Units.map j.toMonoidHom).comp θ
  have hc : c (Z.u^m) = 1 := by rw [MonoidHom.comp_apply,hx,map_one]
  refine ⟨scalar_levels hs.reductions ht,k,inferInstance,inferInstance,inferInstance,j,
    twist r c,twisted_semisimple he c,twisted_parameter Z hm hc,?_⟩
  intro x
  change (j.mapMatrix (scale (θ x) (s x)).val).trace = ((c x).val • (r x).val).trace
  rw [reduce_scale,Matrix.trace_smul,Matrix.trace_smul]
  exact congrArg (j (θ x).val • ·) (htr x)

theorem steinberg_basis (hs : SteinbergModel p s) (P : GL ι R) :
    SteinbergModel p (rebasis P s) := by
  obtain ⟨k,_,_,_,j,r,he,hz,htr⟩ := hs.realize
  refine ⟨basis_levels hs.reductions P,k,inferInstance,inferInstance,inferInstance,j,r,he,hz,?_⟩
  intro x
  let f := GeneralLinearGroup.map (n := ι) j
  change (f (P⁻¹ * s x * P)).val.trace = _
  rw [map_mul,map_mul,Units.val_mul,Matrix.trace_mul_comm,← Units.val_mul,← mul_assoc,
    ← map_mul,mul_inv_cancel,map_one,one_mul]
  exact htr x

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TrivialWeilInertia
section




/-! # Simultaneously killing the finite inertia characters in the local Weil parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open Pattern
variable {E : Type u} [Field E] {j : FractionRing D.D →+* E}

open Periods Jacquet
variable {r₀ : decomp w →* Matrix ι ι E}
    {θ : Fin (Fintype.card ι) → inertia w → E} {ξ : decomp w → E}

omit [DecidableEq ι] in
theorem inertia_kernel (hθ : ∀ i, IsLocallyConstant (θ i)) (ho : ∀ i, θ i 1 = 1) :
    ∃ H : OpenNormalSubgroup (GK K), ∀ t : inertia w, t.val ∈ H.toSubgroup →
      ∀ i, θ i t = 1 := by
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have h : IsOpen (⋂ i, θ i ⁻¹' {1}) := isOpen_iInter_of_finite fun i ↦ (hθ i).isOpen_fiber 1
  obtain ⟨T,hT,he⟩ := isOpen_induced_iff.mp h
  have ht : (1 : inertia w) ∈ Subtype.val ⁻¹' T := by
    rw [he]
    exact Set.mem_iInter.mpr ho
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one hT ht
  refine ⟨H,fun t h ↦ ?_⟩
  have hm : t ∈ Subtype.val ⁻¹' T := hH h
  rw [he] at hm
  have hh := Set.mem_iInter.mp hm
  exact hh

variable {δ : GK K →* D.Dˣ}

omit [DecidableEq ι] in
theorem shifted_inertia (hθ : ∀ i, IsLocallyConstant (θ i)) (ho : ∀ i, θ i 1 = 1)
    (hδ : ShiftOn κ δ w H)
    (hξ : ∀ t : inertia w, ξ (Subgroup.inclusion (inertia_le w) t) = j (inc D (δ t.val).val)) :
    ∃ (H : OpenNormalSubgroup (GK K)) (m : ℤ), ∀ t : inertia w, t.val ∈ H.toSubgroup →
    ∃ c, Admissible p D m c (weight κ t.val) ∧
      ∀ i, ξ (Subgroup.inclusion (inertia_le w) t) * θ i t = j (inc D c.val) := by
  obtain ⟨H',hH'⟩ := inertia_kernel hθ ho
  obtain ⟨m,h⟩ := hδ
  exact ⟨H ⊓ H',m,fun t ht ↦ ⟨δ t.val,h _ t.prop ht.1,
    fun i ↦ by rw [hH' t ht.2 i,mul_one,hξ]⟩⟩


end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.SteinbergInput
section


/-! # From local period comparisons to potential ordinarity at all places above p -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open Pattern
variable {E : Type u} [Field E] {j : FractionRing D.D →+* E}

open Periods Jacquet
variable {r₀ : decomp w →* Matrix ι ι E}
    {θ : Fin (Fintype.card ι) → inertia w → E} {ξ : decomp w → E}

structure SteinbergInput (j : FractionRing D.D →+* E) (κ : ℤ_[p] →+* D.D)
    (q : GK K →* GL ι D.D) (w : RootIdeal K) (δ : GK K →* D.Dˣ) where
  S : Type u
  [fin : Fintype S]
  Q : ℕ
  ν : Slope E Q
  a : ℕ → E
  start : a 0 ≠ 0
  step : ∀ i, i+1 < Fintype.card ι → a (i+1) = (Q : E) * a i
  sum : (∑ i ∈ Finset.range (Fintype.card ι), ν.val (a i)) = (triangles (Fintype.card ι) : ℚ)
  B : S → Filtration E (Fintype.card ι)
  M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) E
  weil : M * Periods.diag (Fintype.card ι) a =
    (Q : E) • (Periods.diag (Fintype.card ι) a * M)
  θ : Fin (Fintype.card ι) → inertia w → E
  r : decomp w →* Matrix ι ι E
  realization : ∀ g : decomp w, j.mapMatrix ((inc D).mapMatrix (q g.val).val) = j (inc D (δ g.val).val) • r g
  lines : Lines (decomp w) (inertia w) E
  periods : Periods.Comparison B M ν a θ r lines
  classField : RankOne (Subgroup.inclusion (inertia_le w)) (weightIn j κ w) lines
  finite : ∀ i, IsLocallyConstant (θ i)
  identity : ∀ i, θ i 1 = 1

variable {δ : GK K →* D.Dˣ}

def SteinbergInput.periodsFor (h : SteinbergInput j κ q w δ) (hδ : ShiftOn κ δ w H) :
    SteinbergPeriods j κ q w where
  S := h.S
  fin := h.fin
  Q := h.Q
  ν := h.ν
  a := h.a
  start := h.start
  step := h.step
  sum := h.sum
  B := h.B
  M := h.M
  weil := h.weil
  θ := h.θ
  ξ g := j (inc D (δ g.val).val)
  r := h.r
  realization := h.realization
  lines := h.lines
  periods := h.periods
  classField := h.classField
  shift := shifted_inertia (j := j) (ξ := fun g ↦ j (inc D (δ g.val).val)) h.finite h.identity hδ (fun _ ↦ rfl)

theorem steinberg_ordinary [Nonempty ι] (R : FieldView L K)
    (hf : SinglePrime.FullInertia L p) (hk : Function.Injective κ)
    (h : ∀ v : atPrime K p, ∀ w, Above w v.val → Nonempty (SteinbergInput j κ q w δ))
    (hδ : PotentialShift κ δ) : PotentialOrdinary κ q := by
  intro v w hw
  obtain ⟨C⟩ := h v w hw
  obtain ⟨H,hH⟩ := hδ v w hw
  exact (C.periodsFor hH).ordinary R hf hk v.prop hw


end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.UnframedPeriods
section



/-! # Transport of the local comparison to the integral cohomology lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open Pattern
variable {E : Type u} [Field E] {j : FractionRing D.D →+* E}

open Periods Jacquet
variable {r₀ : decomp w →* Matrix ι ι E}
    {θ : Fin (Fintype.card ι) → inertia w → E} {ξ : decomp w → E}

abbrev localMatrix (w : RootIdeal K) (ρ : GK K →* GL ι E) :=
  (Units.coeHom (Matrix ι ι E)).comp (ρ.comp (decomp w).subtype)

structure LocalParameters (j : FractionRing D.D →+* E) (κ : ℤ_[p] →+* D.D)
    (ρ : GK K →* GL ι E) (w : RootIdeal K) where
  S : Type u
  [fin : Fintype S]
  Q : ℕ
  ν : Slope E Q
  a : ℕ → E
  start : a 0 ≠ 0
  step : ∀ i, i+1 < Fintype.card ι → a (i+1) = (Q : E) * a i
  sum : (∑ i ∈ Finset.range (Fintype.card ι), ν.val (a i)) = (triangles (Fintype.card ι) : ℚ)
  B : S → Filtration E (Fintype.card ι)
  M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) E
  weil : M * Periods.diag (Fintype.card ι) a =
    (Q : E) • (Periods.diag (Fintype.card ι) a * M)
  θ : Fin (Fintype.card ι) → inertia w → E
  lines : Lines (decomp w) (inertia w) E
  periods : Periods.Comparison B M ν a θ (localMatrix w ρ) lines
  classField : RankOne (Subgroup.inclusion (inertia_le w)) (weightIn j κ w) lines
  finite : ∀ i, IsLocallyConstant (θ i)
  identity : ∀ i, θ i 1 = 1


variable {ρ : GK K →* GL ι E}

def LocalParameters.on_lattice (h : LocalParameters j κ ρ w)
    (P : GL ι E) (he : ∀ g, P.val * (ρ g).val =
      (GeneralLinearGroup.map (j.comp (inc D)) (q g)).val * P.val) :
    SteinbergInput j κ q w 1 where
  S := h.S
  fin := h.fin
  Q := h.Q
  ν := h.ν
  a := h.a
  start := h.start
  step := h.step
  sum := h.sum
  B := h.B
  M := h.M
  weil := h.weil
  θ := h.θ
  r := localMatrix w ((GeneralLinearGroup.map (j.comp (inc D))).comp q)
  realization g := by
    rw [MonoidHom.one_apply,Units.val_one,map_one,map_one,one_smul]
    rfl
  lines := h.lines
  periods := by
    letI := h.fin
    exact h.periods.matrix P (fun g ↦ he g.val)
  classField := h.classField
  finite := h.finite
  identity := h.identity

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.WeilInertia
section



/-! # Simultaneous kernels of the finite Weil actions at all places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}

/-- The finite inertia representations of the Weil parameters, including
places over the coefficient prime. We use conjugacy only on their kernels. -/
structure WeilInertia (K : Type u) [Field K] (n : ℕ) where
  act : ∀ v : Place K, ∀ w, Above w v → inertia w →* GL (Fin n) ℂ
  lc : ∀ v w hw, IsLocallyConstant (act v w hw)
  conjugate : ∀ v : Place K, ∀ l w, ∀ (hl : Above l v) (hw : Above w v)
    (s : GK K) (he : ∀ x : AInt K, applyInt s x ∈ w ↔ x ∈ l) (g : inertia w),
    act v l hl ⟨_,move_inertia he g.prop⟩ = 1 → act v w hw g = 1
  finite : ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, ∀ w hw, act v w hw = 1

namespace WeilInertia
variable (T : WeilInertia K n)

def clean (g : GK K) : Prop :=
  ∀ (v : Place K) (w) (hw : Above w v) (hg : InertiaAt w g), T.act v w hw ⟨g,hg⟩ = 1

theorem onePlace (v : Place K) (w) (hw : Above w v) :
    ∃ U : OpenNormalSubgroup (GK K), ∀ g : inertia w, g.val ∈ U.toSubgroup → T.act v w hw g = 1 := by
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have h := (T.lc v w hw).isOpen_fiber 1
  obtain ⟨B,hB,he⟩ := isOpen_induced_iff.mp h
  have ht : (1 : inertia w) ∈ Subtype.val ⁻¹' B := by
    rw [he]
    exact map_one _
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one hB ht
  refine ⟨U,fun g hg ↦ ?_⟩
  have hr : g ∈ Subtype.val ⁻¹' B := hU hg
  rwa [he] at hr

end WeilInertia

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.UniformWeilKernel
section


/-! # One normal subgroup works at every prolongation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}

namespace WeilInertia
variable (T : WeilInertia K n)

theorem uniform (h : TransitivePrimes K) (H : OpenNormalSubgroup (GK K)) :
    ∃ U : OpenNormalSubgroup (GK K), U.toSubgroup ≤ H.toSubgroup ∧
      ∀ g ∈ U.toSubgroup, T.clean g := by
  classical
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨S,hS,hT⟩ := T.finite
  haveI := hS.fintype
  choose w hw using fun v : S ↦ prime_above v.val
  choose A hA using fun v : S ↦ T.onePlace v.val (w v) (hw v)
  have ho := isOpen_iInter_of_finite fun v ↦ (A v).toOpenSubgroup.isOpen'
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    (H.toOpenSubgroup.isOpen'.inter ho)
    ⟨H.toSubgroup.one_mem,Set.mem_iInter.mpr fun v ↦ (A v).toSubgroup.one_mem⟩
  refine ⟨U,fun _ hg ↦ (hU hg).1,?_⟩
  intro g hg v l hl ht
  by_cases hv : v ∈ S
  · let i : S := ⟨v,hv⟩
    obtain ⟨s,hs⟩ := h v (w i) l (hw i) hl
    have hu : s⁻¹ * g * s ∈ U.toSubgroup := by
      simpa only [inv_inv] using U.isNormal'.conj_mem g hg s⁻¹
    exact T.conjugate v (w i) l (hw i) hl s hs ⟨g,ht⟩
      (hA i _ (Set.mem_iInter.mp (hU hu).2 i))
  rw [hT v hv]
  rfl

end WeilInertia

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OnePrimeSite
section




/-! # Construction of a marked ordinary prime from local class field theory -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open RationalSet Requirements Primes.Catalogue Primes.Catalogue.FullSpace Completions
variable {d : Set ℕ} {T : Type u} [Fintype T] {X : Catalogue (atField K d) T}
    {U : OpenNormalSubgroup (GK L)} {a b t j : ℕ}


omit [NumberField L] in
theorem site_at (B : LocalLaws.{u}) (s : Specification R U d p t j b a)
    (i : overPrime X p) :
    ∃ P : PrimePlace X p i, P.A.D = Sites.degree (X.primes i).val ∧
      Nonempty (Abelian (X.w i) p) ∧
      ∃ m : Presentation (X.primes i).val (X.w i) p, m.model = P.A := by
  have hi := X.above i
  obtain ⟨⟨m⟩,e⟩ := B K p _ _ hi (is_over_prime i)
    (s.mu _ (X.primes i).property hi (k := 2) (by decide) le_rfl)
  obtain ⟨z,hz,hf⟩ := s.mu _ (X.primes i).property hi (k := 1) (by decide) (by decide)
  have hA : Identified m.model (actualInertia X i) := by
    refine ⟨?_,m.tor⟩
    intro y hy
    obtain ⟨x,hx⟩ := m.lift y hy
    exact ⟨incl (X.w i) x,x.property,hx⟩
  exact ⟨⟨m.model,hA,m.q,m.units,z,hz,fun g ↦ hf _ g.property⟩,m.deg,e,m,rfl⟩

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.AllPrimeSites
section


/-! # Assembly of local presentations and orders at the places above the coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open RationalSet Requirements Primes.Catalogue Primes.Catalogue.FullSpace Completions
variable {d : Set ℕ} {T : Type u} [Fintype T] {X : Catalogue (atField K d) T}
    {U : OpenNormalSubgroup (GK L)} {a b t j : ℕ}


variable {F : Type u} [Field F] [NumberField F] [Algebra F K]

omit [NumberField L] in
theorem sites (B : LocalLaws.{u}) (s : Specification R U d p t j b a)
    (V : FieldView F K) (hf : SinglePrime.FullInertia F p) (hk : Function.Injective κ)
    (f : ∀ i : overPrime X p, X.oldGroup i →* GL ι D.D)
    (h : ∀ i : overPrime X p, ∃ o, Ordered (w := X.w i) κ (f i) o) :
    ∃ (P : SitesAtP X p) (o : T → Index ι),
      ∀ i : overPrime X p, OrdinaryLines (P.place i).A (f i) (o i) := by
  classical
  choose P hP using fun i : overPrime X p ↦ site_at B s i
  choose o ho using h
  let g : T → Index ι := fun i ↦ if z : i ∈ overPrime X p then o ⟨i,z⟩ else Fintype.equivFin _
  refine ⟨⟨P,fun i ↦ (hP i).1⟩,g,?_⟩
  intro i
  change OrdinaryLines (P i).A (f i) (g i)
  have hg : g i = o i := dif_pos i.property
  obtain ⟨_,⟨e⟩,m,hm⟩ := hP i
  rw [hg,← hm]
  exact (ho i).lines V hf hk (is_over_prime i) (X.above i) e m
    (s.roots _ (X.primes i).property _ (X.above i))

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.FiniteIntegralChar
section



/-! # Detecting a finite-image character by its finite precision reductions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Correction Isobaric Polar Primes PadicInt
namespace AtCoefficient
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    {D : Curves.Valuation.{u} p} {R : Type u} [CommRing R] [IsLocalRing R]
    {G : Type u} [Group G] [TopologicalSpace G] {χ ψ : G →* Rˣ}

open Filter Topology

theorem IntegralChar.finite_lc [IsHausdorff (maximalIdeal R) R]
    (h : IntegralChar χ) (hf : (Set.range χ).Finite) : IsLocallyConstant χ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have he : ∀ᶠ x in 𝓝 g, ∀ y ∈ Set.range χ, χ x = y → y = χ g := by
    apply (eventually_all_finite hf).mpr
    intro y hy
    by_cases he : y = χ g
    · exact Eventually.of_forall fun _ _ ↦ he
    have hx : ∃ n, coeffMod R n y ≠ coeffMod R n (χ g) := by
      by_contra! h₁
      exact he (Units.ext (Patch.eq_of_precisions (maximalIdeal R)
        (fun n ↦ congrArg Units.val (h₁ n))))
    obtain ⟨n,hn⟩ := hx
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (h n) g] with x hx
    intro hz
    exact (hn (hz ▸ hx)).elim
  filter_upwards [he] with x hx
  exact hx _ (Set.mem_range_self x) rfl

theorem IntegralChar.residue_lc (h : IntegralChar χ) :
    IsLocallyConstant ((Units.map (residue R).toMonoidHom).comp χ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (h 1) g] with y hy
  apply Units.ext
  change residue R (χ y).val = residue R (χ g).val
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  have he : (χ y).val - (χ g).val ∈ maximalIdeal R ^ 1 :=
    Ideal.Quotient.eq.mp (congrArg Units.val hy)
  rwa [pow_one] at he

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.FrobeniusExponent
section




/-! # Transfer of a finite exponent from Frobenius values to a continuous character -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


open PositiveBG.AtCoefficient IsLocalRing
variable {G R : Type u} [Group G] [TopologicalSpace G] [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {χ : G →* Rˣ}
    {S : Set G}

theorem exponent_on_dense (hc : IntegralChar χ) (hd : Dense S)
    {b : ℕ} (he : ∀ x ∈ S, χ x ^ b = 1) (y : G) :
    χ y ^ b = 1 := by
  apply Units.ext
  apply Patch.eq_of_precisions (maximalIdeal R)
  intro n
  obtain ⟨x,hx,h⟩ := hd.inter_nhds_nonempty ((hc n).eventually_eq y)
  change coeffMod R n (χ x) = coeffMod R n (χ y) at h
  have h' : coeffMod R n (χ y ^ b) = coeffMod R n 1 := by
    rw [map_pow,← h,← map_pow,he x hx]
  exact congrArg Units.val h'

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem finite_range (f : R →+* Ω) (hf : Function.Injective f)
    (hc : IntegralChar χ) (hd : Dense S)
    {b : ℕ} (hb : 0 < b) (he : ∀ x ∈ S, (Units.map f.toMonoidHom (χ x)) ^ b = 1) :
    (Set.range χ).Finite := by
  have hu : Function.Injective (Units.map f.toMonoidHom) :=
    fun _ _ h ↦ Units.ext (hf (congrArg Units.val h))
  have ht : ∀ x ∈ S, χ x ^ b = 1 := by
    intro x hx
    apply hu
    rw [map_pow,map_one,he x hx]
  apply ((finite_roots hb).preimage hu.injOn).subset
  rintro _ ⟨g,rfl⟩
  change (Units.map f.toMonoidHom (χ g)) ^ b = 1
  rw [← map_pow,exponent_on_dense hc hd ht,map_one]

end BUFM.Dwork.Hecke

end
end


-- Positive.CharacterType
section


/-! # Arithmetic realizations of algebraic characters on a common Frobenius set -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


open PositiveBG.AtCoefficient IsLocalRing
variable {G R : Type u} [Group G] [TopologicalSpace G] [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {χ : G →* Rˣ}
    {S : Set G}

structure Frobenius (K : Type u) [Field K] (G : Type u) [TopologicalSpace G]
    (R : Type u) [CommRing R] (Ω : Type v) [Field Ω] where
  f : R →+* Ω
  injective : Function.Injective f
  q : ℕ
  modulus : q ≠ 0
  good : Set G
  dense : Dense good
  ideal : G → Ideals K
  away : ∀ g ∈ good, ideal g ∈ Hecke.away K q

variable {X : Frobenius K G R Ω} {a b : (K →ₐ[ℚ] Ω) → ℤ} {ψ : G →* Rˣ}

def Label (X : Frobenius K G R Ω) (χ : G →* Rˣ) (a : (K →ₐ[ℚ] Ω) → ℤ) : Prop :=
  ∃ t : Ideals K →* Ωˣ, InfinityType X.q a t ∧
    ∀ g ∈ X.good, t (X.ideal g) = Units.map X.f.toMonoidHom (χ g)

omit [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed Ω] in
theorem Label.mul (h : Label X χ a) (e : Label X ψ b) : Label X (χ*ψ) (a+b) := by
  obtain ⟨t,ht,hu⟩ := h
  obtain ⟨v,hv,hw⟩ := e
  refine ⟨t*v,fun x hx ↦ ?_,fun g hg ↦ ?_⟩
  · rw [MonoidHom.mul_apply,ht x hx,hv x hx]
    unfold monomial
    simp only [Pi.add_apply,zpow_add,Finset.prod_mul_distrib,MonoidHom.mul_apply]
  rw [MonoidHom.mul_apply,MonoidHom.mul_apply,map_mul,hu _ hg,hw _ hg]

omit [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed Ω] in
theorem Label.pow (h : Label X χ a) (n : ℕ) : Label X (χ^n) (n • a) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    refine ⟨1,fun x _ ↦ ?_,fun g _ ↦ ?_⟩
    · simp [monomial]
    simp
  | succ n ih =>
    rw [pow_succ,add_smul,one_smul]
    exact ih.mul h

omit [IsAlgClosed Ω] in
theorem Label.finite (h : Label X χ a) (ha : ∀ φ, a φ = 0) (hc : IntegralChar χ) :
    (Set.range χ).Finite := by
  obtain ⟨t,ht,he⟩ := h
  have hz : a = 0 := funext ha
  rw [hz] at ht
  apply finite_range X.f X.injective hc X.dense (bound_pos (K := K) X.modulus)
  intro g hg
  rw [← he g hg]
  exact zero_power ht (X.away g hg)

end BUFM.Dwork.Hecke

end
end


-- Positive.ZeroExponent
section



/-! # A single exponent for the determinant and multiplier after a weight shift -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


open PositiveBG.AtCoefficient IsLocalRing
variable {G R : Type u} [Group G] [TopologicalSpace G] [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {χ : G →* Rˣ}
    {S : Set G}

open Matrix Dwork.Correction
variable {X : Frobenius K G R Ω} {a b : (K →ₐ[ℚ] Ω) → ℤ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι R}
    {μ ν θ : G →* Rˣ} {σ : G → G} {P : GL ι R}

omit [IsAlgClosed Ω] in
theorem Label.power_one (h : Label X χ a) (ha : ∀ φ, a φ = 0) (hc : IntegralChar χ) (g : G) :
    χ g ^ rayBound K X.q = 1 := by
  obtain ⟨t,ht,he⟩ := h
  have hz : a = 0 := funext ha
  rw [hz] at ht
  refine exponent_on_dense hc X.dense ?_ g
  intro x hx
  apply Units.ext
  apply X.injective
  have hy := zero_power ht (X.away _ hx)
  rw [he x hx,← map_pow] at hy
  rw [Units.val_one,map_one]
  exact congrArg Units.val hy

omit [TopologicalSpace G] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem determinant_twist (T : G →* GL ι R) (μ : G →* Rˣ) :
    GeneralLinearGroup.det.comp (twist T μ) =
    μ ^ Fintype.card ι * GeneralLinearGroup.det.comp T := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  rw [MonoidHom.mul_apply,MonoidHom.pow_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,
    Units.val_mul,Units.val_pow_eq_pow_val,GeneralLinearGroup.val_det_apply,
    GeneralLinearGroup.val_det_apply]
  exact Matrix.det_smul _ _

omit [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed Ω] in
theorem Label.determinant (h : Label X (GeneralLinearGroup.det.comp T) a)
    (hμ : Label X μ b) :
    Label X (GeneralLinearGroup.det.comp (twist T μ)) (Fintype.card ι • b + a) := by
  rw [determinant_twist]
  exact (hμ.pow _).mul h

end BUFM.Dwork.Hecke

end
end


-- Positive.FiniteByDeterminant
section


/-! # Finiteness of the multiplier from the algebraicity of the determinant -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


open PositiveBG.AtCoefficient IsLocalRing
variable {G R : Type u} [Group G] [TopologicalSpace G] [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {χ : G →* Rˣ}
    {S : Set G}

open Matrix Dwork.Correction
variable {X : Frobenius K G R Ω} {a b : (K →ₐ[ℚ] Ω) → ℤ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι R}
    {μ ν θ : G →* Rˣ} {σ : G → G} {P : GL ι R}

omit [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed Ω] [CharZero Ω]
    [TopologicalSpace G] in
theorem finite_of_exponent (f : R →+* Ω) (hf : Function.Injective f) {e : ℕ}
    (he : 0 < e) (h : ∀ g, χ g ^ e = 1) : (Set.range χ).Finite := by
  have hu : Function.Injective (Units.map f.toMonoidHom) :=
    fun _ _ he ↦ Units.ext (hf (congrArg Units.val he))
  apply ((finite_roots he).preimage hu.injOn).subset
  rintro _ ⟨g,rfl⟩
  change (Units.map f.toMonoidHom (χ g)) ^ e = 1
  rw [← map_pow,h,map_one]

omit [IsAlgClosed Ω] in
theorem Label.finite_pair (h : Label X (GeneralLinearGroup.det.comp T) a)
    (hμ : Label X μ b) (hp : 0 < Fintype.card ι)
    (ha : ∀ φ, ((Fintype.card ι • b) + a) φ = 0)
    (hc : IntegralChar (GeneralLinearGroup.det.comp (twist T μ)))
    (he : Equation σ T P ν) (hw : ∀ g, μ (σ g) * μ g * ν g = θ g) :
    (Set.range θ).Finite ∧ (Set.range (GeneralLinearGroup.det.comp (twist T μ))).Finite := by
  have hx := (h.determinant hμ).power_one ha hc
  have hd := bound_pos (K := K) X.modulus
  refine ⟨finite_of_exponent X.f X.injective (Nat.mul_pos hp hd) ?_,
    finite_of_exponent X.f X.injective hd hx⟩
  intro g
  have ht (y) : GeneralLinearGroup.det (twist T μ y) ^ rayBound K X.q = 1 := hx y
  rw [pow_mul,← (he.twist hw 1).determinant g,mul_pow,ht,ht,one_mul]

end BUFM.Dwork.Hecke

end
end
