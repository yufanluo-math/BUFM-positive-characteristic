import CoreBatch00136
import CoreBatch00134
import BUFM.CosetOperators
import BUFM.LinkedOperators
import CoreBatch00116
import BUFM.IntegralRootExtension
import CoreBatch00128
import CoreBatch00117
import CoreBatch00154
import CoreBatch00178
import Positive.ProjectFibre


-- Positive.PositionDoubleCoset
section




/-! # Relative position operators are the finite Weyl double cosets -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

variable {H : Subgroup G} {Z : Type u} [MulAction H Z] {z : Z}
    {a : H} {c : Common χ a.val I} {P : Z → Prop}

variable {Δ X W : Type u} [CommGroup Δ] [MulAction Δ X] [MulAction Δ Y]
  [Fintype Z] [DecidableEq W] {rel : Z → Z → W} {σ : W}
namespace FlagQuotient
variable (Q : FlagQuotient Δ H M X Y Z)

omit [MulAction D Y] in
theorem from_cell (hr : ∀ (g : H) z u, rel (g • z) (g • u) = rel z u)
    (b : Cell U H Q.base a (fun z ↦ rel Q.base z = σ))
    (c : Common χ a.val I) : c.Formula Q.fine ((Q.position rel hr).op (O := O) σ) := by
  intro f m
  rw [Q.average hr σ f m,← Finset.sum_filter]
  let P := fun z ↦ rel Q.base z = σ
  haveI : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (_ = σ))
  rw [Finset.sum_subtype _ (p := P) (by intro z; simp [P])]
  symm
  apply Fintype.sum_equiv (b.numbering c)
  intro i
  have hv := Q.conjugate ((b.elem c i)⁻¹ • m) Q.base (b.elem c i)
  rw [smul_inv_smul,Q.standard] at hv
  exact congrArg f hv.symm

end FlagQuotient

end BUFM.Control

end
end


-- Positive.FromUpper
section



/-! # Lower Hecke compatibility by injectivity of pullback -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

variable {Δ X : Type u} [Fintype D] [CommGroup Δ] [MulAction Δ X] [MulAction Δ Y]
    {Q : Cover Δ D X Y} {a v : Module.End O (X → O)} {R : Common χ s I}

theorem Cover.Pair.lower_link (h : Q.Pair a B) (hp : Function.Surjective π)
    (hc : Function.Surjective χ) (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)
    (hu : R.Formula π A) (hv : R.Formula (Q.π ∘ π) v)
    (hh : ∀ f, B (A f) = A (B f)) : Q.Linked a v B A := by
  refine Q.linked hp hc ha hu hv ?_ hh
  intro f
  have he (x : X → O) : A (Q.fibres.pull x) = Q.fibres.pull (v x) :=
    hu.pull hp Q.π _ hv x
  apply Q.pull_inj
  rw [← h.pull,← he,← he,← h.pull,hh]

end BUFM.Control

end
end


-- Positive.ResidualPower
section



/-! # Passing an odd power in the coefficient field to the residue field -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {A k L : Type u} [CommRing A] [IsIntegrallyClosed A]
    [Field k] [Algebra A k] [IsFractionRing A k] [Field L] {n : ℕ}

theorem integral_power (hn : 0 < n) {x : A}
    (h : ∃ y : k, y^n = algebraMap A k x) : ∃ z : A, z^n = x := by
  obtain ⟨y,hy⟩ := h
  have hint : IsIntegral A y := IsIntegral.of_pow hn
    (hy.symm ▸ (isIntegral_algebraMap : IsIntegral A (algebraMap A k x)))
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨z,IsFractionRing.injective A k ?_⟩
  rw [map_pow,hz,hy]

theorem residual_power (q : A →+* L) (hn : 0 < n) {x : A} (hx : IsUnit x)
    (h : ∃ y : k, y^n = algebraMap A k x) : ∃ z : Lˣ, z.val^n = q x := by
  obtain ⟨z,hz⟩ := integral_power hn h
  apply det_root_unit _ (hx.map q).ne_zero hn
  exact ⟨q z,by rw [← map_pow,hz]⟩

end BUFM.Dwork.Fermat

end
end


-- Positive.LefschetzPower
section



/-! # An integral determinant root from the projected Lefschetz formula -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

variable {L : Type v} [Field L] {χ : AddChar (ZMod m) (MulChar F L)}
    {X : ZMod m → (rootsOfUnity m E →* L)} 

variable {A k κ : Type v} [CommRing A] [IsIntegrallyClosed A]
    [Field k] [Algebra A k] [IsFractionRing A k] [Field κ] {a : k →+* L}
    {χ₀ : ZMod m → F → k} {ψ : AddChar F L} [CharZero L] [Nonempty ι] [IsAlgClosed E]

theorem lefschetz_power (q : A →+* κ) (h : Function.Injective s) (hn : ∀ i, s i ≠ 0)
    (hs : ∑ i, s i = 0) (ho : Odd m) (hm : 2 ≤ m) (hN : Odd (Fintype.card ι))
    (hc : Function.Injective χ) (hψ : ψ.IsPrimitive) (ha : ∀ z y, a (χ₀ z y) = χ z y)
    (hX : ∀ b y, y ≠ 0 → X b (tag f d y) = χ b y)
    {Δ : A} (hd : IsUnit Δ)
    (ht : a (algebraMap A k Δ) = ∏ i,
      middleTrace (Fintype.card F) X (fun x ↦ exponentAt s x + s i)) :
    ∃ z : κˣ, z.val^Fintype.card ι = q Δ := by
  apply residual_power (k := k) q Fintype.card_pos hd
  apply fermat_determinant h hn hs ho hm hN hc hψ ha (hd.map _).ne_zero
  rw [ht]
  exact prod_congr rfl fun i _ ↦ line_eigenvalue hn hc hX i

end BUFM.Dwork.Fermat

end
end


-- Positive.HodgePair
section


/-! # Changing the Hodge convention and conjugating the embedding -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable (u : (ZMod m)ˣ)

theorem hodge_exact (hs : ∑ i, s i = 0) (h : Function.Injective s)
    (ho : Odd m) (i : ι) :
    (hodgeAt u s i + 1) * m = ∑ x, digit u (exponentAt s x + s i) := by
  rw [hodgeAt,sub_add_cancel]
  exact carry_exact u (character_sum h ho hs (s i))

theorem hodge_opposite (hs : ∑ i, s i = 0) (h : Function.Injective s)
    (hn : ∀ i, s i ≠ 0) (ho : Odd m) (i : ι) :
    (m:ℤ) - 2 - hodgeAt u s i = hodgeAt (-u) s i := by
  have hv := (surviving_iff s hn (s i)).mpr ⟨i,rfl⟩
  have ha (x : Slots s) : digit u (exponentAt s x + s i) +
      digit (-u) (exponentAt s x + s i) = (m:ℤ) := by
    simpa only [digit,Units.val_neg,neg_mul,mul_neg] using opposed u (hv x)
  have hh := sum_congr (s₁ := univ) rfl (fun i _ ↦ ha i)
  rw [sum_add_distrib,← hodge_exact u hs h ho,← hodge_exact (-u) hs h ho,
    sum_const,card_univ,slot_count h,nsmul_eq_mul] at hh
  apply mul_right_cancel₀ (show (m:ℤ) ≠ 0 from by exact_mod_cast NeZero.ne m)
  linear_combination -hh

end BUFM.Dwork.Fermat

end
end


-- Positive.FermatSpecialization
section





/-! # The geometric input to the determinant computation at a good place -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

open Fermat
variable {D : Numbers} {A : GL ι k}

def labels (D : Numbers) (e : ι ≃ Index D.r) (i : ι) := exponent D.odd (e i)

omit [DecidableEq ι] in
theorem rank_eq (e : ι ≃ Index D.r) : Fintype.card ι = D.n :=
  (Fintype.card_congr e).trans (Dwork.rank D.r)

omit [DecidableEq ι] in
theorem odd_rank (e : ι ≃ Index D.r) : Odd (Fintype.card ι) :=
  ⟨D.r+2,by rw [rank_eq e];unfold Numbers.n;omega⟩

omit [DecidableEq ι] in
theorem sum_labels (e : ι ≃ Index D.r) : ∑ i, labels D e i = 0 :=
  (Equiv.sum_comp e (exponent D.odd)).trans (exponent_sum D.odd D.r)

/-- Data at one good specialization. The trace equality is the
character-projector form of the geometric fixed point formula, with
one-dimensional summands. -/
structure AtZero (D : Numbers) (e : ι ≃ Index D.r) (A : GL ι k) where
  F : Type u
  [fieldF : Field F]
  [fin : Fintype F]
  E : Type u
  [fieldE : Field E]
  [closed : IsAlgClosed E]
  f : F →+* E
  d : D.m ∣ Fintype.card F - 1
  O : Type u
  [ring : CommRing O]
  [normal : IsIntegrallyClosed O]
  K : Type u
  [fieldK : Field K]
  [alg : Algebra O K]
  [frac : IsFractionRing O K]
  Ω : Type u
  [fieldΩ : Field Ω]
  [cz : CharZero Ω]
  a : K →+* Ω
  q : O →+* k
  Δ : Oˣ
  red : q Δ = A.val.det
  χ : AddChar (ZMod D.m) (MulChar F Ω)
  inj : Function.Injective χ
  χ₀ : ZMod D.m → F → K
  descent : ∀ z y, a (χ₀ z y) = χ z y
  ψ : AddChar F Ω
  primitive : ψ.IsPrimitive
  X : ZMod D.m → (rootsOfUnity D.m E →* Ω)
  agree : ∀ b y, y ≠ 0 → X b (Fermat.tag f d y) = χ b y
  trace : a (algebraMap O K Δ) = ∏ i,
    middleTrace (Fintype.card F) X (fun x ↦ exponentAt (labels D e) x + labels D e i)

attribute [instance] AtZero.fieldF AtZero.fin AtZero.fieldE AtZero.closed AtZero.ring
  AtZero.normal AtZero.fieldK AtZero.alg AtZero.frac AtZero.fieldΩ AtZero.cz

theorem AtZero.power {e : ι ≃ Index D.r} (T : AtZero D e A) : System.Powered A := by
  haveI : Nonempty ι := ⟨e.symm (Sum.inl 0)⟩
  unfold System.Powered
  rw [← T.red]
  exact lefschetz_power T.q ((exponent_inj D.odd D.size).comp e.injective)
    (fun i ↦ exponent_ne D.odd D.size (e i)) (sum_labels e) D.odd
    (by have := D.size;unfold Numbers.m;omega) (odd_rank e) T.inj T.primitive T.descent
    T.agree T.Δ.isUnit T.trace

end BUFM.Dwork.Matching

end
end


-- Positive.CompatibleAtZero
section



/-! # Compatibility of the two pairs of polarized systems at zero -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable {G : Type w} [TopologicalSpace G] {C : Set G} {f : G → Γ}
    {D : Numbers} {e : ι ≃ Index D.r} {s : ℕ} [Finite k] [Finite L]

structure SectionData (A : Comparison δ ι k L) (U : Subgroup Γ) (D : Numbers)
    (e : ι ≃ Index D.r) (f : G → Γ) (C : Set G) : Prop where
  factor : ∀ g, δ g = 1 → ∃ a ∈ U, ∃ t, a * f t = g
  dense : Dense C
  cD : IsLocallyConstant (A.D.mat ∘ f)
  cE : IsLocallyConstant (A.E.mat ∘ f)
  cS : IsLocallyConstant (A.S.mat ∘ f)
  cT : IsLocallyConstant (A.T.mat ∘ f)
  first : ∀ t ∈ C, Nonempty (AtZero D e (A.D.mat (f t)))
  second : ∀ t ∈ C, Nonempty (AtZero D e (A.E.mat (f t)))

structure Targets (A : Comparison δ ι k L) (D : Numbers) (f : G → Γ) (s : ℕ) where
  F : Type u
  [field : Field F]
  [fin : Finite F]
  small : Nat.card F = 2^s
  pos : 0 < s
  j : F →+* k
  choice : D.n*(2^s - 1) ∣ 2^D.d - 1
  card : Nat.card k = 2^(2*D.d)
  descends : ∀ t, ∃ x, Units.map j.toMonoidHom x = GeneralLinearGroup.det (A.S.mat (f t))
  J : GL ι L
  symplecticPower : ∀ t, ∃ a : Lˣ,
    (A.T.mat (f t)).val * J.val * (A.T.mat (f t)).valᵀ = a.val • J.val

attribute [instance] Targets.field Targets.fin

omit [Finite L] in
theorem Targets.compatible (Z : SectionData A U D e f C) (h : Targets A D f s)
    (H : A.Full U) : A.D.compatible A.S ∧ A.E.compatible A.T := by
  constructor
  · apply System.factor_compatible (U := U) _ Z.factor Z.dense Z.cD Z.cS
      (fun g hg ↦ (Z.first g hg).some.power)
    · intro t _
      obtain ⟨x,hx⟩ := h.descends t
      rw [System.root_iff,component_bar,class_one,rank_eq e,← hx]
      exact D.old_scalars h.pos h.small h.card h.choice h.j x
    exact fun g hg ↦ ⟨(H.1 g hg).1,(H.even g hg).2.1,(H.1 g hg).2.1⟩
  apply System.factor_compatible (U := U) _ Z.factor Z.dense Z.cE Z.cT
    (fun g hg ↦ (Z.second g hg).some.power)
  · intro t _
    obtain ⟨_,hh⟩ := h.symplecticPower t
    exact System.similitude_root (odd_rank e) hh
  exact fun g hg ↦ ⟨(H.1 g hg).1,(H.even g hg).2.2,(H.1 g hg).2.2⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.FiniteMatchingCover
section


/-! # The transitive finite set with compatible real fibres -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable {G : Type w} [TopologicalSpace G] {C : Set G} {f : G → Γ}
    {D : Numbers} {e : ι ≃ Index D.r} {s : ℕ} [Finite k] [Finite L]

variable [TopologicalSpace Γ]

structure LocallyConstant (A : Comparison δ ι k L) : Prop where
  sgn : IsLocallyConstant δ
  d : IsLocallyConstant A.D.mat
  e : IsLocallyConstant A.E.mat
  s : IsLocallyConstant A.S.mat
  t : IsLocallyConstant A.T.mat

omit [Finite k] [Finite L] in
theorem Defined.cont (h : A.LocallyConstant) (H : Defined A x) : IsLocallyConstant H.action := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [h.sgn.eventually_eq g,h.d.eventually_eq g,h.e.eventually_eq g,
    h.s.eventually_eq g,h.t.eventually_eq g] with a hsg hd he hs ht
  apply Equiv.ext
  intro y
  apply Subtype.ext
  change A.move a y.val = A.move g y.val
  simp only [move,System.move,System.proj,mode,hsg,hd,he,hs,ht]

structure Cover (A : Comparison δ ι k L) (U : Subgroup Γ) where
  x : Both ι k L
  H : Defined A x
  finite : Finite (fibre x)
  inhabited : Nonempty (fibre x)
  cont : IsLocallyConstant H.action
  geometric : ∀ y z : fibre x, ∃ g ∈ U, H.action g y = z
  real : ∀ g, A.SymmetricAt g → ∃ y : fibre x, H.action g y = y

theorem matching_cover (F : A.Full U) (h : A.LocallyConstant)
    (Z : SectionData A U D e f C) (t : Targets A D f s) (hc : A.SymmetricAt c) :
    Nonempty (Cover A U) := by
  obtain ⟨hd,he⟩ := t.compatible Z F
  obtain ⟨y,H,hg,hr⟩ := choose_real F hd he (odd_rank e) hc
  exact ⟨⟨y,H,inferInstance,⟨⟨y,rfl,rfl⟩⟩,H.cont h,hg,hr⟩⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.OddPart
section


/-! # Torsion in the principal units at two -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable [CharP k 2] [IsLocalHom q]

theorem odd_part {x : Oˣ} {m : ℕ} (hm : Odd m) (hx : q x = 1) (he : x^m = 1) :
    x = 1 := by
  let y := ∑ i ∈ Finset.range m, x.val ^ i
  have hy : IsUnit y := by
    apply isUnit_of_map_unit q
    rw [isUnit_iff_ne_zero]
    have h : q y = m := by simp [y,hx]
    rw [h,Ne,CharP.cast_eq_zero_iff k 2,← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hm
  have hp : x.val^m = 1 := by rw [← Units.val_pow_eq_pow_val,he];rfl
  apply Units.ext
  exact sub_eq_zero.mp (hy.mul_right_eq_zero.mp ((geom_sum_mul x.val m).trans (sub_eq_zero.mpr hp)))

theorem bounded_two {θ : G →* Oˣ} (hf : (Set.range θ).Finite)
    (hr : ∀ g, q (θ g) = 1) : ∃ s : ℕ, 0 < s ∧ ∀ g, θ g ^ (2^s) = 1 := by
  haveI : Finite θ.range := hf.to_subtype
  obtain ⟨r,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := θ.range)).ne'
  refine ⟨r+1,Nat.succ_pos _,fun g ↦ ?_⟩
  have ht : θ g ^ Nat.card θ.range = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := θ.rangeRestrict g))
  rw [he,pow_mul] at ht
  have hy : q ((θ g ^ 2^r).val) = 1 := by
    rw [Units.val_pow_eq_pow_val,map_pow,hr,one_pow]
  rw [pow_succ,pow_mul,odd_part hm hy ht,one_pow]

omit [IsLocalHom q] in
theorem odd_units [Finite k] : Odd (Nat.card kˣ) := by
  letI := Fintype.ofFinite k
  obtain ⟨⟨r,hr⟩,_,he⟩ := FiniteField.card k 2
  rw [Nat.card_units,Nat.card_eq_fintype_card,he]
  change Odd (2^r-1)
  cases r with
  | zero => omega
  | succ r =>
    rw [pow_succ]
    have := Nat.two_pow_pos r
    exact ⟨2^r-1,by omega⟩

end BUFM.Dwork.Correction

end
end


-- Positive.KillingExponent
section


/-! # A determinant twist chosen to be trivial on the residue field -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable [CharP k 2] [Finite k] [IsLocalHom q]

theorem exponent {n : ℕ} (hn : Odd n) {θ : G →* Oˣ} (hf : (Set.range θ).Finite)
    (hr : ∀ g, q (θ g) = 1) :
    ∃ b : ℕ, (∀ g, θ g ^ (n*b) = θ g) ∧ ∀ a : Oˣ, q (a^b).val = 1 := by
  obtain ⟨s,hs,hθ⟩ := bounded_two hf hr
  have hc := (Nat.coprime_two_right.mpr (hn.mul (odd_units (k := k)))).pow_right s
  have hx : 1 < 2^s := Nat.one_lt_pow hs.ne' (by decide)
  obtain ⟨m,he⟩ := Nat.exists_mul_emod_eq_one_of_coprime hc hx
  refine ⟨Nat.card kˣ * m,fun g ↦ ?_,fun a ↦ ?_⟩
  · rw [← mul_assoc,← Nat.mod_add_div (n * Nat.card kˣ * m) (2^s),he,pow_add,pow_mul,
      hθ,one_pow,pow_one,mul_one]
  rw [Units.val_pow_eq_pow_val,map_pow,pow_mul]
  have hh : (q a.val)^Nat.card kˣ = 1 :=
    congrArg Units.val (pow_card_eq_one' (x := Units.map q.toMonoidHom a))
  rw [hh,one_pow]

end BUFM.Dwork.Correction

end
end


-- Positive.PolarizationError
section


/-! # Detecting the polarization error from the matched lines -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

def Equation (σ : G → G) (W : G →* GL ι O) (P : GL ι O) (θ : G →* Oˣ) : Prop :=
  ∀ g, (W (σ g)).val * P.val * (W g).valᵀ = (θ g).val • P.val

theorem scalar_unique [Nonempty ι] {a : k} (h : S.val = a • S.val) : a = 1 := by
  have he := congrArg (fun M ↦ M * S.inv) h
  simp only [Matrix.smul_mul,S.val_inv] at he
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] using
    congrArg (fun M : Matrix ι ι k ↦ M i i) he.symm

theorem Equation.error [Nonempty ι] (h : Equation σ W P θ)
    (hW : ∀ g, q.mapMatrix (W g).val = (r g).val)
    {a : kˣ} (hP : q.mapMatrix P.val = a.val • S.val)
    (hS : ∀ g, (r (σ g)).val * S.val * (r g).valᵀ = S.val)
    (g : G) : q (θ g) = 1 := by
  have he := congrArg q.mapMatrix (h g)
  have ht : q.mapMatrix (W g).valᵀ = (q.mapMatrix (W g).val)ᵀ := rfl
  have ha : q.mapMatrix ((θ g).val • P.val) = q (θ g).val • q.mapMatrix P.val :=
    Matrix.map_smul' q _ _ (map_mul q)
  rw [map_mul,map_mul,ht,hW,hW,hP,ha,hP,Matrix.mul_smul,Matrix.smul_mul,hS] at he
  apply scalar_unique (S := S)
  rw [smul_comm (q (θ g).val)] at he
  exact smul_right_injective (Matrix ι ι k) a.ne_zero he

theorem Equation.determinant (h : Equation σ W P θ) (g : G) :
    GeneralLinearGroup.det (W (σ g)) * GeneralLinearGroup.det (W g) =
      θ g ^ Fintype.card ι := by
  apply Units.ext
  rw [Units.val_mul,GeneralLinearGroup.val_det_apply,GeneralLinearGroup.val_det_apply,
    Units.val_pow_eq_pow_val]
  have he := congrArg Matrix.det (h g)
  rw [det_mul,det_mul,det_transpose,mul_right_comm,det_smul] at he
  exact (GeneralLinearGroup.det P).isUnit.mul_left_inj.mp he

end BUFM.Dwork.Correction

end
end


-- Positive.DeterminantCorrection
section


/-! # The finite-order determinant twist restores exact polarization -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

def repair (W : G →* GL ι O) (b : ℕ) : G →* Oˣ :=
  ((GeneralLinearGroup.det.comp W)^b)⁻¹

theorem repair_apply (W : G →* GL ι O) (b : ℕ) (g : G) :
    repair W b g = (GeneralLinearGroup.det (W g)^b)⁻¹ := by
  rw [repair,MonoidHom.inv_apply,MonoidHom.pow_apply,MonoidHom.comp_apply]

theorem repair_finite (h : (Set.range (GeneralLinearGroup.det.comp W)).Finite) (b : ℕ) :
    (Set.range (repair W b)).Finite := by
  apply (h.image (fun x ↦ (x^b)⁻¹)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨_,Set.mem_range_self g,(repair_apply W b g).symm⟩

theorem Equation.restore [IsLocalHom q] [CharP k 2] [Finite k]
    (h : Equation σ W P θ) (hn : Odd (Fintype.card ι))
    (hf : (Set.range θ).Finite) (hr : ∀ g, q (θ g) = 1)
    (hd : (Set.range (GeneralLinearGroup.det.comp W)).Finite) :
    ∃ b : ℕ, (Set.range (repair W b)).Finite ∧
      (∀ g, q (repair W b g) = 1) ∧ ∀ g, repair W b (σ g) * repair W b g * θ g = 1 := by
  obtain ⟨b,hb,he⟩ := exponent hn hf hr
  refine ⟨b,repair_finite hd b,fun g ↦ ?_,fun g ↦ ?_⟩
  · rw [repair_apply,← inv_pow,he]
  rw [repair_apply,repair_apply,← mul_inv,← mul_pow,h.determinant,← pow_mul,hb,
    inv_mul_cancel]

end BUFM.Dwork.Correction

end
end


-- Positive.NormalizePairing
section


/-! # Simultaneous normalization of the representation and its pairing -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

def scale (a : Oˣ) (M : GL ι O) : GL ι O where
  val := a.val • M.val
  inv := a.inv • M.inv
  val_inv := by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,a.val_inv,one_smul,M.val_inv]
  inv_val := by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,a.inv_val,one_smul,M.inv_val]

def twist (W : G →* GL ι O) (χ : G →* Oˣ) : G →* GL ι O :=
  MonoidHom.mk' (fun g ↦ scale (χ g) (W g)) (by
    intro g h
    apply Units.ext
    change (χ (g*h)).val • (W (g*h)).val = (χ g).val • (W g).val * ((χ h).val • (W h).val)
    rw [map_mul,map_mul,Units.val_mul,Units.val_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul])

theorem Equation.twist (h : Equation σ W P θ)
    {χ η : G →* Oˣ} (he : ∀ g, χ (σ g) * χ g * θ g = η g) (u : Oˣ) :
    Equation σ (Correction.twist W χ) (scale u P) η := by
  intro g
  change ((χ (σ g)).val • (W (σ g)).val) * (u.val • P.val) *
    ((χ g).val • (W g).val)ᵀ = (η g).val • (u.val • P.val)
  rw [← he,Units.val_mul,Units.val_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,transpose_smul,Matrix.mul_smul,h g]
  simp only [smul_smul]
  congr 1
  ring

theorem reduce_scale (q : O →+* k) (u : Oˣ) (P : GL ι O) :
    q.mapMatrix (scale u P).val = q u • q.mapMatrix P.val :=
  Matrix.map_smul' q _ _ (map_mul q)

end BUFM.Dwork.Correction

end
end


-- Positive.SpecializedMatching
section


/-! # Both identifications at a real point of the finite cover -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

variable {G : Type w} [Group G] [TopologicalSpace G] {j : G →* Γ}
    {c : Γ}

structure Lift (D S : System δ ι k) (j : G →* Γ) (c : Γ) where
  P : GL ι k
  τ : G →* kˣ
  b : kˣ
  cont : IsLocallyConstant τ
  matchG : ∀ g, P⁻¹ * D.mat (j g) * P = dilate ι (τ g) * S.mat (j g)
  matchC : P⁻¹ * D.mat c * reverse P = dilate ι b * S.mat c

namespace Comparison
variable [TopologicalSpace Γ] {A : Comparison δ ι k L} {U : Subgroup Γ}

theorem Cover.specialize [Nonempty ι] (C : Cover A U) (h : A.LocallyConstant)
    (hj : Continuous j) (he : ∀ g, δ (j g) = 1) (hc : δ c = -1)
    (y : fibre C.x) (hg : ∀ g, C.H.action (j g) y = y) (hy : C.H.action c y = y) :
    Nonempty (Lift A.D A.S j c) ∧ Nonempty (Lift A.E A.T j c) := by
  have hx (a : Γ) (e : C.H.action a y = y) : A.move a y.val = y.val :=
    congrArg Subtype.val e
  constructor
  · obtain ⟨P,τ,b,hτ,h₁,h₂⟩ := System.points (h.d.comp_continuous hj)
      (h.s.comp_continuous hj) he (y := y.val.1)
      (fun g ↦ congrArg Prod.fst (hx _ (hg g))) hc (congrArg Prod.fst (hx _ hy))
    exact ⟨⟨P,τ,b,hτ,h₁,h₂⟩⟩
  obtain ⟨P,τ,b,hτ,h₁,h₂⟩ := System.points (h.e.comp_continuous hj)
    (h.t.comp_continuous hj) he (y := y.val.2)
    (fun g ↦ congrArg Prod.snd (hx _ (hg g))) hc (congrArg Prod.snd (hx _ hy))
  exact ⟨⟨P,τ,b,hτ,h₁,h₂⟩⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.ExactPolarization
section


/-! # Exact odd-rank matching in residual characteristic two -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

variable [CharP k 2] [Finite k] [IsLocalHom q]

theorem Equation.exact_match [Nonempty ι] (h : Equation σ W P θ)
    (hn : Odd (Fintype.card ι)) (hq : Function.Surjective q)
    (hf : (Set.range θ).Finite) (hd : (Set.range (GeneralLinearGroup.det.comp W)).Finite)
    (hP' : P.valᵀ = P.val)
    (hW : ∀ g, q.mapMatrix (W g).val = (r g).val)
    {a : kˣ} (hP : q.mapMatrix P.val = a.val • S.val)
    (hS : ∀ g, (r (σ g)).val * S.val * (r g).valᵀ = S.val) :
    ∃ (b : ℕ) (u : Oˣ), (Set.range (repair W b)).Finite ∧
      Equation σ (Correction.twist W (repair W b)) (scale u P) 1 ∧
      (scale u P).valᵀ = (scale u P).val ∧ q.mapMatrix (scale u P).val = S.val ∧
      ∀ g, q.mapMatrix (Correction.twist W (repair W b) g).val = (r g).val := by
  obtain ⟨b,hb,ht,he⟩ := h.restore hn hf (h.error hW hP hS) hd
  obtain ⟨x,hx⟩ := hq a.inv
  have hu := isUnit_of_map_unit q x (by rw [hx]; exact a⁻¹.isUnit)
  refine ⟨b,hu.unit,hb,h.twist (η := 1) he _,?_,?_,?_⟩
  · change (x • P.val)ᵀ = x • P.val
    rw [transpose_smul,hP']
  · rw [reduce_scale,hP,IsUnit.unit_spec,hx,smul_smul,a.inv_val,one_smul]
  intro g
  change q.mapMatrix (scale (repair W b g) (W g)).val = _
  rw [reduce_scale,ht,one_smul,hW]

end BUFM.Dwork.Correction

end
end


-- Positive.MatchingMatrix
section



/-! # Lifting a projective comparison to the integral lattice -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

variable {G : Type w} [Group G] [TopologicalSpace G] {j : G →* Γ}
    {c : Γ} {D S : System δ ι k} {O : Type u} [CommRing O] {q : O →+* k}

theorem liftGL [IsLocalHom q] (hq : Function.Surjective q) (B : GL ι k) :
    ∃ P : GL ι O, GeneralLinearGroup.map q P = B := by
  obtain ⟨P,hP⟩ := Lattice.lift_matrix hq B.val
  have hu : IsUnit P := by
    rw [isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit q
    rw [RingHom.map_det,hP]
    exact (isUnit_iff_isUnit_det _).mp B.isUnit
  exact ⟨hu.unit,Units.ext hP⟩

theorem dilate_val (a : kˣ) (M : GL ι k) :
    (dilate ι a * M).val = a.val • M.val := by
  rw [Units.val_mul,dilation,Matrix.smul_mul,one_mul]

theorem Lift.integral [IsLocalHom q] (h : Lift D S j c) (hq : Function.Surjective q)
    {W : G →* GL ι O} {J : GL ι O} (hW : ∀ g, GeneralLinearGroup.map q (W g) = D.mat (j g))
    (hJ : GeneralLinearGroup.map q J = D.mat c) :
    ∃ P : GL ι O,
      (∀ g, q.mapMatrix (P⁻¹ * W g * P).val = (h.τ g).val • (S.mat (j g)).val) ∧
        q.mapMatrix (P⁻¹ * J * Polar.twist 1 P).val = h.b.val • (S.mat c).val := by
  obtain ⟨P,hP⟩ := liftGL hq h.P
  refine ⟨P,fun g ↦ ?_,?_⟩
  · change (GeneralLinearGroup.map q (P⁻¹ * W g * P)).val = _
    rw [map_mul,map_mul,map_inv,hP,hW,h.matchG,dilate_val]
  have e : GeneralLinearGroup.map q (Polar.twist 1 P) = reverse h.P := by
    rw [← hP]
    apply Units.ext
    rw [reverse_val]
    change q.mapMatrix (Polar.twist 1 P).val = ((GeneralLinearGroup.map q P)⁻¹).valᵀ
    rw [← map_inv]
    change q.mapMatrix ((1:O) • P.invᵀ) = _
    rw [one_smul]
    rfl
  change (GeneralLinearGroup.map q (P⁻¹ * J * Polar.twist 1 P)).val = _
  rw [map_mul,map_mul,map_inv,hP,e,hJ,h.matchC,dilate_val]


end BUFM.Dwork.Matching

end
end
