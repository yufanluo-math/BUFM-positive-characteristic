import CoreBatch10274
import CoreBatch10273
import CoreBatch00752


-- Positive.IntegralSimilitude
section


/-! # Inverse polarizations and integral cyclotomic powers under extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

variable {V W : Curves.Valuation.{u} p} {E : Type u} [Field E]
    {j : FractionRing V.D →+* E} {j' : FractionRing W.D →+* E}
    {f : V.D →+* W.D}

variable {φ : k →+* ResidueField V.D} {w : GK F →* GL ι V.D} {B : GL ι V.D}
   {U : GL ι (ResidueField V.D)} {κ : ℤ_[p] →+* V.D}

def IntegralSimilitude (κ : ℤ_[p] →+* V.D) (w : GK F →* GL ι V.D) (B : GL ι V.D) :=
  ∀ g, (w g).valᵀ * B.val * (w g).val =
    (cyclicPower F κ ((Fintype.card ι : ℤ)-1) g).val • B.val

omit [NumberField F] in
theorem cyclic_over (f : V.D →+* W.D) (m : ℤ) :
    (Units.map f.toMonoidHom).comp (cyclicPower F κ m) =
      cyclicPower F (f.comp κ) m := by
  apply MonoidHom.ext
  intro g
  change Units.map _ (weight κ g ^ m) = weight (f.comp κ) g ^ m
  rw [map_zpow]
  rfl

omit [NumberField F] in
theorem IntegralSimilitude.dual_over (h : IntegralSimilitude κ w B)
    (f : V.D →+* W.D) :
    Equation id ((GeneralLinearGroup.map f).comp w) (GeneralLinearGroup.map f B)⁻¹
      (cyclicPower F (f.comp κ) ((Fintype.card ι : ℤ)-1)) := by
  have he : Equation id w B⁻¹ (cyclicPower F κ ((Fintype.card ι : ℤ)-1)) :=
    fun g ↦ inverse_similitude (A := w g) (B := B) (h g)
  rw [← map_inv,← cyclic_over]
  exact he.extend f

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OddAlternatingMultiplier
section



/-! # Total oddness of the multiplier forced by the alternating polarization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace LargeResidual
open AuxiliaryPrime Dwork.Binary
variable {ℓ n : ℕ} {K ι k F : Type u} [Field k] [Field F] [Field K]
    [Fintype ι] [LinearOrder ι] (H : Subgroup (GL ι F))
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000


open Dwork.Correction Completions AtCoefficient

theorem even_rank {O : Type u} [CommRing O] [IsDomain O] [CharZero O]
    (J : GL ι O) (h : J.valᵀ = - J.val) : Even (Fintype.card ι) := by
  by_contra hc
  have ho := Nat.not_even_iff_odd.mp hc
  have hd := congrArg Matrix.det h
  rw [Matrix.det_transpose,Matrix.det_neg,ho.neg_one_pow,neg_one_mul] at hd
  have hn := (Matrix.isUnit_iff_isUnit_det J.val).mp J.isUnit
  exact hn.ne_zero ((neg_eq_self O O).mp hd.symm)

variable [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]

theorem odd [NumberField K] (κ : ℤ_[ℓ] →+* V.D) (J : GL ι V.D) (h : J.valᵀ = - J.val) :
    OddTate K κ ((Fintype.card ι : ℤ)-1) :=
  fun _ _ hx ↦ cyclic_power_sign κ (even_rank J h) hx

end LargeResidual
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.GoodExtension
section


/-! # Preserving the full trace comparison over an enlarged coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

variable {V W : Curves.Valuation.{u} p} {E : Type u} [Field E]
    {j : FractionRing V.D →+* E} {j' : FractionRing W.D →+* E}
    {f : V.D →+* W.D}

variable {w : GK F →* GL ι V.D} {T : GK F →* GL ι E}

omit [Fact p.Prime] [NumberField F] in
theorem base_levels (f : V.D →+* W.D) [IsLocalHom f]
    (h : ∀ n, IsLocallyConstant (modLevel w n)) (n : ℕ) :
    IsLocallyConstant (modLevel ((GeneralLinearGroup.map f).comp w) n) := by
  have h₁ : Ideal.map f (maximalIdeal V.D) ≤ maximalIdeal W.D :=
    ((local_hom_TFAE f).out 0 2).mp (inferInstance : IsLocalHom f)
  have h₂ : maximalIdeal V.D ^ n ≤ Ideal.comap f (maximalIdeal W.D ^ n) := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact pow_le_pow_left' h₁ n
  let q := Ideal.quotientMap _ f h₂
  exact (h n).comp q.mapMatrix

omit [Fact p.Prime] [NumberField F] in
theorem scalar_over (e : ∀ x : V.D, j' (inc W (f x)) = j (inc V x)) :
    scalarExtension j' ((GeneralLinearGroup.map f).comp w) = scalarExtension j w := by
  apply MonoidHom.ext
  intro g
  exact Units.ext (Matrix.ext fun i k ↦ e ((w g).val i k))

omit [Fact p.Prime] [NumberField F] in
theorem GoodTraces.extend [TopologicalSpace E] [IsLocalHom f] (h : GoodTraces j w T)
    (e : ∀ x : V.D, j' (inc W (f x)) = j (inc V x)) :
    GoodTraces j' ((GeneralLinearGroup.map f).comp w) T := by
  refine ⟨base_levels f h.reduction,?_,?_,h.associated,?_⟩
  · obtain ⟨B,hB,hb⟩ := h.finite
    refine ⟨B,hB,fun v hv l hl g hg ↦ ?_⟩
    rw [MonoidHom.comp_apply,hb v hv l hl g hg,map_one]
  · rw [scalar_over e]
    exact h.integral
  rw [scalar_over e]
  exact h.match_at_good

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ExtendTwistedTrace
section



/-! # Transport of integral characters, determinants and scalar twists -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

variable {V W : Curves.Valuation.{u} p} {E : Type u} [Field E]
    {j : FractionRing V.D →+* E} {j' : FractionRing W.D →+* E}
    {f : V.D →+* W.D}

variable {s₀ : GK F →* GL ι V.D} {μ : GK F →* V.Dˣ}
    {Ω : Type u} [Field Ω] {σ : E →+* Ω} {T : GK F →* GL ι E}

omit [Fact p.Prime] [NumberField F] in
theorem integral_over (f : V.D →+* W.D) [IsLocalHom f] (h : IntegralChar μ) :
    IntegralChar ((Units.map f.toMonoidHom).comp μ) := by
  intro n
  have h₁ : Ideal.map f (maximalIdeal V.D) ≤ maximalIdeal W.D :=
    ((local_hom_TFAE f).out 0 2).mp (inferInstance : IsLocalHom f)
  have h₂ : maximalIdeal V.D ^ n ≤ Ideal.comap f (maximalIdeal W.D ^ n) := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact pow_le_pow_left' h₁ n
  let q := Ideal.quotientMap _ f h₂
  exact (h n).comp (Units.map q.toMonoidHom)

omit [Fact p.Prime] [NumberField F] in
theorem determinant_over (f : V.D →+* W.D) :
    (Units.map f.toMonoidHom).comp (GeneralLinearGroup.det.comp s₀) =
      GeneralLinearGroup.det.comp ((GeneralLinearGroup.map f).comp s₀) := by
  apply MonoidHom.ext
  intro g
  exact Units.ext (RingHom.map_det f (s₀ g).val)

omit [Fact p.Prime] [NumberField F] in
theorem twist_over (f : V.D →+* W.D) :
    (GeneralLinearGroup.map f).comp (twist s₀ μ) =
    twist ((GeneralLinearGroup.map f).comp s₀) ((Units.map f.toMonoidHom).comp μ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change f.mapMatrix ((μ g).val • (s₀ g).val) = f (μ g).val • f.mapMatrix (s₀ g).val
  exact Matrix.map_smul' f _ _ (map_mul f)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ExtendFrobenius
section



/-! # Transport all infinity types through the same enlargement of coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

variable {V W : Curves.Valuation.{u} p} {E : Type u} [Field E]
    {j : FractionRing V.D →+* E} {j' : FractionRing W.D →+* E}
    {f : V.D →+* W.D}

variable {s₀ : GK F →* GL ι V.D} {μ : GK F →* V.Dˣ}
    {Ω : Type u} [Field Ω] {σ : E →+* Ω} {T : GK F →* GL ι E}

open Dwork.Hecke
variable [CharZero Ω] [IsAlgClosed Ω]
    {X : Dwork.Hecke.Frobenius F (GK F) V.D Ω} {a : (F →ₐ[ℚ] Ω) → ℤ}

def moveIdeals (X : Dwork.Hecke.Frobenius F (GK F) V.D Ω) (j' : FractionRing W.D →+* E)
    (σ : E →+* Ω) : Dwork.Hecke.Frobenius F (GK F) W.D Ω :=
  ⟨valueMap j' σ,value_injective j' σ,X.q,X.modulus,X.good,X.dense,X.ideal,X.away⟩

omit [Fact p.Prime] [IsAlgClosed Ω] in
theorem move_label (hx : X.f = valueMap j σ) (e : ∀ x, j' (inc W (f x)) = j (inc V x))
    (h : Label X μ a) : Label (moveIdeals X j' σ) ((Units.map f.toMonoidHom).comp μ) a := by
  obtain ⟨t,ht,hu⟩ := h
  refine ⟨t,ht,fun g hg ↦ (hu g hg).trans ?_⟩
  apply Units.ext
  change X.f (μ g).val = σ (j' (inc W (f (μ g).val)))
  rw [hx,e]
  rfl

omit [Fact p.Prime] [NumberField F] in
theorem reduced_over {s : GL ι V.D} {k : Type u} [Field k] {x : GL ι k}
    {i : k →+* ResidueField V.D} (f : V.D →+* W.D) [IsLocalHom f]
    (h : GeneralLinearGroup.map (residue V.D) s = GeneralLinearGroup.map i x) :
    GeneralLinearGroup.map (residue W.D) (GeneralLinearGroup.map f s) =
      GeneralLinearGroup.map ((ResidueField.map f).comp i) x := by
  have ht := congrArg Units.val (congrArg (GeneralLinearGroup.map (ResidueField.map f)) h)
  change (ResidueField.map f).mapMatrix ((residue V.D).mapMatrix s.val) = _ at ht
  rw [reduced_matrix] at ht
  exact Units.ext ht

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.IsometryModel
section



/-! # Real and arithmetic fibres of the simultaneous isometry scheme -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions SinglePlace
namespace Isometries

variable {ι k k' : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field k']
    {Γ : Type v} [Group Γ] {G : Type w} [Group G] {pr : Γ →* G}
    {B J : GL ι k} {B' J' : GL ι k'}
    {s : G →* GL ι k} {t : Γ →* GL ι k} {s' : G →* GL ι k'} {t' : Γ →* GL ι k'}

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [TopologicalSpace Γ] {m : ℕ}
    {π : Γ →* GK K} {P : LinePaths π m} {s₀ : GK K →* GL ι k} {s₁ : GK K →* GL ι k'}
    {h : Together π s₀ B t J} {h' : Together π s₁ B' t' J'}

open Specialization

omit [NumberField K] in
theorem at_real (T : P.Model (simultaneous h h')) {c : GK K}
    {D : Type u} [Field D] (f : D →+* k) {V B₀ : GL ι D}
    (hB : B = GeneralLinearGroup.map f B₀) (hs : s₀ c = GeneralLinearGroup.map f V)
    (h₀ : Anti.Negative (t (P.zero c)) J)
    (h₁ : Anti.Negative (s₁ c) B') (h₂ : Anti.Negative (t' (P.zero c)) J') :
    RealIsomorphisms T.X c V B₀ := by
  subst B
  refine .fibre f _ _ _ _ _ _ h₀ h₁ h₂ ?_
  intro U hU W hW hu hw
  let y : Space (GeneralLinearGroup.map f B₀) J × Space B' J' := (⟨U,hU⟩,⟨W,hW⟩)
  apply T.zero.at_fixed (x := y)
  rw [fixed,P.proj,hs]
  exact ⟨hu,hw⟩

omit [NumberField K] in
theorem at_point (T : P.Model (simultaneous h h')) (V : FieldView K L)
    (u : T.X.A →ₐ[K] L) :
    ∃ (ht : (u T.X.t)^m ≠ 1) (a : Space B J) (b : Space B' J'),
      ∀ g : GK L,
        (t (P.path V (u T.X.t) ht g)).val * a.val.val = a.val.val * (s₀ (V.emb g)).val ∧
        (t' (P.path V (u T.X.t) ht g)).val * b.val.val = b.val.val * (s₁ (V.emb g)).val := by
  have ht := T.X.smooth_parameter u
  rw [T.degree] at ht
  obtain ⟨y,hy⟩ := (T.fibre V _ ht).lift u rfl
  refine ⟨ht,y.1,y.2,fun g ↦ ?_⟩
  have hy' := (fixed h h' y).mp (hy g)
  rw [P.square] at hy'
  exact hy'

end Isometries

end BUFM.PositiveBG

end
end


-- Positive.AlternatingSystem
section


/-! # Congruence of alternating forms and signs of involutions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions SinglePlace
namespace Isometries

variable {ι k k' : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field k']
    {Γ : Type v} [Group Γ] {G : Type w} [Group G] {pr : Γ →* G}
    {B J : GL ι k} {B' J' : GL ι k'}
    {s : G →* GL ι k} {t : Γ →* GL ι k} {s' : G →* GL ι k'} {t' : Γ →* GL ι k'}

structure Alternating (t : Γ →* GL ι k) (J : GL ι k) (χ : Γ →* kˣ) : Prop where
  skew : J.valᵀ = -J.val
  form : ∀ g, pull J (t g) = (χ g).val • J.val

variable {χ : Γ →* kˣ} {χ₀ : G →* kˣ}

theorem Alternating.negative (A : Alternating t J χ)
    (h : (2 : k) ≠ 0) {g : Γ} (hg : g*g = 1) (hc : χ g = -1) : Anti.Negative (t g) J := by
  refine ⟨h,by rw [← map_mul,hg,map_one],A.skew,?_⟩
  have ha := A.form g
  rw [hc,Units.val_neg,Units.val_one,neg_one_smul] at ha
  exact ha

theorem Alternating.together (S : Alternating s B χ₀) (A : Alternating t J (χ₀.comp pr)) :
    Together pr s B t J :=
  fun g ↦ ⟨_,S.form (pr g),A.form g⟩

def extend (f : k →+* k') (s : G →* GL ι k) := (GeneralLinearGroup.map f).comp s

theorem extend_lc [TopologicalSpace G] (f : k →+* k') (hs : IsLocallyConstant s) :
    IsLocallyConstant (extend f s) :=
  hs.comp (GeneralLinearGroup.map f)

theorem Alternating.map (A : Alternating t J χ) (f : k →+* k') :
    Alternating (extend f t) (GeneralLinearGroup.map f J) ((Units.map f.toMonoidHom).comp χ) := by
  refine ⟨Dwork.Correction.skew_extend A.skew f,fun g ↦ ?_⟩
  have he := congrArg f.mapMatrix (A.form g)
  have hm : f.mapMatrix ((χ g).val • J.val) = f (χ g).val • f.mapMatrix J.val :=
    Matrix.map_smul' f _ _ (map_mul f)
  rw [pull,map_mul,map_mul,hm] at he
  exact he

theorem Alternating.restrict (A : Alternating s B χ₀) (pr : Γ →* G) :
    Alternating (s.comp pr) B (χ₀.comp pr) := ⟨A.skew,fun g ↦ A.form (pr g)⟩

end Isometries

end BUFM.PositiveBG

end
end


-- Positive.JointSymplecticImage
section


/-! # Simultaneous symplectic monodromy and the isometry scheme -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions SinglePlace
namespace Isometries

variable {ι k k' : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field k']
    {Γ : Type v} [Group Γ] {G : Type w} [Group G] {pr : Γ →* G}
    {B J : GL ι k} {B' J' : GL ι k'}
    {s : G →* GL ι k} {t : Γ →* GL ι k} {s' : G →* GL ι k'} {t' : Γ →* GL ι k'}

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [TopologicalSpace Γ] {m : ℕ}
    {π : Γ →* GK K} {P : LinePaths π m} {s₀ : GK K →* GL ι k} {s₁ : GK K →* GL ι k'}
    {χ : GK K →* kˣ} {χ' : GK K →* k'ˣ}

open Specialization

/-- Two finite local systems on the punctured line and the fixed
auxiliary representation. The target representation is still arbitrary. -/
structure Twin (π : Γ →* GK K) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (χ : GK K →* kˣ) (χ' : GK K →* k'ˣ) where
  t : Γ →* GL ι k
  J : GL ι k
  t' : Γ →* GL ι k'
  J' : GL ι k'
  aux : GK K →* GL ι k'
  B' : GL ι k'
  first : Alternating t J (χ.comp π)
  second : Alternating t' J' (χ'.comp π)
  source : Alternating aux B' χ'
  continuous : IsLocallyConstant t
  continuous' : IsLocallyConstant t'
  locally : IsLocallyConstant aux
  full : Full π t J t' J'

namespace Twin
variable (D : Twin π ι χ χ') (S : Alternating s₀ B χ)

def action := simultaneous (S.together D.first) (D.source.together D.second)

def Signed (χ : GK K →* kˣ) : Prop :=
  (2 : k) ≠ 0 ∧ ∀ (φ : K →+* ℂ) (c : GK K), RealLift φ c → χ c = -1

omit [NumberField K] in
theorem signs (hs : Signed χ) (hs' : Signed χ')
    {φ : K →+* ℂ} {c : GK K} (hc : RealLift φ c) :
    Anti.Negative (D.t (P.zero c)) D.J ∧ Anti.Negative (D.aux c) D.B' ∧
      Anti.Negative (D.t' (P.zero c)) D.J' := by
  have h₂ : P.zero c * P.zero c = 1 := by rw [← map_mul,hc.square,map_one]
  exact ⟨D.first.negative hs.1 h₂ (by rw [MonoidHom.comp_apply,P.proj,hs.2 _ _ hc]),
    D.source.negative hs'.1 hc.square (hs'.2 _ _ hc),
    D.second.negative hs'.1 h₂ (by rw [MonoidHom.comp_apply,P.proj,hs'.2 _ _ hc])⟩

theorem model [Finite k] [Finite k'] (hK : RealBase K)
    (hP : P.Classifies) (hp : Continuous π)
    (hs : Signed χ) (hs' : Signed χ') (h₀ : IsLocallyConstant s₀) :
    Nonempty (P.Model (D.action S)) := by
  let φ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c,hc⟩ := real_at (hK φ)
  obtain ⟨ht,hu,ht'⟩ := D.signs (P := P) hs hs' hc
  haveI := inhabited (g := P.zero c)
    (s := s₀) (pr := π) (by rw [P.proj]; exact S.negative hs.1 hc.square (hs.2 _ _ hc)) ht
  haveI := inhabited (g := P.zero c) (s := D.aux) (pr := π) (by rw [P.proj]; exact hu) ht'
  exact hP _ (D.action S)
    (Isometries.locally _ _ hp h₀ D.continuous D.locally D.continuous')
    (D.full.transitive _ _)

end Twin

end Isometries

end BUFM.PositiveBG

end
end


-- Positive.TameEnlargement
section


/-! # A tame list and large residue field without a hypothesis on the original lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

variable {V W : Curves.Valuation.{u} p} {E : Type u} [Field E]
    {j : FractionRing V.D →+* E} {j' : FractionRing W.D →+* E}
    {f : V.D →+* W.D}

theorem tame_enlargement [CharZero V.D] [IsAlgClosed E] (X : FiniteExtensions.{u} p)
    (j : FractionRing V.D →+* E) (ι : Type u) [Fintype ι] :
    ∃ (W : Curves.Valuation.{u} p) (f : V.D →+* W.D) (j' : FractionRing W.D →+* E),
    Function.Injective f ∧ IsLocalHom f ∧
    (∀ x : V.D, j' (inc W (f x)) = j (inc V x)) ∧
    (∃ h, Nonempty (RootList p h ι W.D)) ∧ 2 * Fintype.card ι + 1 < Nat.card (ResidueField W.D) := by
  obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes (p + 2 * Fintype.card ι + 2)
  have hp : p < r := by omega
  have hpos := (Fact.out : p.Prime).pos
  obtain ⟨W,f,g,hf,hl,hg,⟨α,hα⟩,⟨β,hβ⟩⟩ :=
    adjoin_two X j (p ^ (Fintype.card ι + 1)) r (pow_pos hpos _) hrp.pos
  refine ⟨W,f,g,hf,hl,hg,⟨Fintype.card ι + 1,⟨⟨Nat.succ_pos _,?_,α,hα⟩⟩⟩,?_⟩
  · exact (Nat.le_succ _).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have ha := reduce_primitive (residue W.D) (char_nonzero hrp hp) hβ
  let a : Fin r → ResidueField W.D := fun i ↦ (residue W.D β)^i.val
  have hi : Function.Injective a := fun i j he ↦ Fin.ext (ha.pow_inj i.isLt j.isLt he)
  have hm := Nat.card_le_card_of_injective a hi
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hm
  omega

end SinglePlace

end BUFM.PositiveBG

end
end
