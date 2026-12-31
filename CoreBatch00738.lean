import CoreBatch00733
import BUFM.ConjugateInertia
import CoreBatch00198
import BUFM.LocalPrimes
import CoreBatch00201
import BUFM.ScaledConjugation
import CoreBatch00204
import CoreBatch00209
import BUFM.OrderedFrame
import CoreBatch00227
import BUFM.FreePoints
import CoreBatch00200
import BUFM.AbsoluteCyclotomy


-- Positive.AfterRestriction
section


/-! # Recording the local weight before any auxiliary soluble extension -/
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

def weight (κ : ℤ_[p] →+* D.D) (x : GK K) : D.Dˣ :=
  Units.map κ.toMonoidHom (epsilon K p x)⁻¹

def Admissible (p : ℕ) (D : Curves.Valuation p) (m : ℤ) (c x : D.Dˣ) : Prop :=
  (p = 2 → c = x ^ m) ∧ (p ≠ 2 → residue D.D c.val = 1 ∧ c^2 = x ^ m)

def OrdinaryOn (κ : ℤ_[p] →+* D.D) (q : GK K →* GL ι D.D) (w : RootIdeal K)
    (H : OpenNormalSubgroup (GK K)) :=
  ∃ (S : GL ι (FractionRing D.D)) (o : Index ι) (m : ℤ),
    (∀ x ∈ decomp w, x ∈ H.toSubgroup → Pattern.On (upper (rankOf o)) (conjugate q S x)) ∧
    ∀ x, InertiaAt w x → x ∈ H.toSubgroup → ∃ c, Admissible p D m c (weight κ x) ∧
      ∀ j, conjugate q S x j j = inc D (c * weight κ x ^ (o j).val).val

omit [NumberField K] in
theorem OrdinaryOn.mono (a : OrdinaryOn κ q w H) (h : H'.toSubgroup ≤ H.toSubgroup) :
    OrdinaryOn κ q w H' := by
  obtain ⟨S,o,m,hs,hg⟩ := a
  exact ⟨S,o,m,fun x hx hx' ↦ hs x hx (h hx'),fun x hx hx' ↦ hg x hx (h hx')⟩

def PotentialOrdinary (κ : ℤ_[p] →+* D.D) (q : GK K →* GL ι D.D) :=
  ∀ v : atPrime K p, ∀ w, Above w v.val → ∃ H, OrdinaryOn κ q w H

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.ChangeProlongation
section



/-! # Changing the prolongation of the prime while retaining the same open normal subgroup -/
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

omit [NumberField K] [Fact p.Prime] in
theorem move_group {a : GK K} {l : RootIdeal K} (h : ∀ z : AInt K, applyInt a z ∈ l ↔ z ∈ w)
    {g : GK K} (hg : g ∈ decomp l) : a⁻¹ * g * a ∈ decomp w := by
  intro z
  rw [← h,← h,← apply_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,apply_mul]
  exact hg _

omit [NumberField K] in
theorem same_weight (κ : ℤ_[p] →+* D.D) (a g : GK K) :
    weight κ (a⁻¹*g*a) = weight κ g := by
  rw [weight,weight,map_mul,map_mul,map_inv (epsilon K p),mul_comm _ (epsilon K p g),mul_assoc,
    inv_mul_cancel,mul_one]

omit [NumberField K] [Fact p.Prime] in
theorem moved_matrix (q : GK K →* GL ι D.D) (S : GL ι (FractionRing D.D)) (a g : GK K) :
    conjugate q (GeneralLinearGroup.map (inc D) (q a) * S) g =
      conjugate q S (a⁻¹*g*a) := by
  rw [conjugate,conjugate,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,
    Units.val_mul,map_mul,map_mul]
  change S.inv * (inc D).mapMatrix (q a).inv * _ * ((inc D).mapMatrix (q a).val * _) = _
  simp only [mul_assoc]
  rfl

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.SimultaneousOrdinary
section




/-! # Simultaneous potential ordinarity at every prolongation over the coefficient prime -/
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

omit [NumberField K] in
theorem OrdinaryOn.other (a : OrdinaryOn κ q w H) (T : TransitivePrimes K)
    {l : RootIdeal K} (hw : Above w v) (hl : Above l v) : OrdinaryOn κ q l H := by
  obtain ⟨S,o,m,hs,hg⟩ := a
  obtain ⟨b,hb⟩ := T v w l hw hl
  have hm (x : GK K) (hx : x ∈ H.toSubgroup) : b⁻¹*x*b ∈ H.toSubgroup := by
    simpa only [inv_inv] using H.isNormal'.conj_mem _ hx b⁻¹
  refine ⟨GeneralLinearGroup.map (inc D) (q b) * S,o,m,?_,?_⟩
  · intro x hx hk
    rw [moved_matrix]
    exact hs _ (move_group hb hx) (hm x hk)
  intro x hx hk
  obtain ⟨c,hc,hd⟩ := hg _ (move_inertia hb hx) (hm x hk)
  simp only [same_weight] at hc hd
  exact ⟨c,hc,fun j ↦ by rw [moved_matrix]; exact hd j⟩

theorem PotentialOrdinary.uniform (a : PotentialOrdinary κ q) (T : TransitivePrimes K) :
    ∃ U, ∀ v : atPrime K p, ∀ l, Above l v.val → OrdinaryOn κ q l U := by
  classical
  haveI := compact_galois (K := K)
  haveI := top_group (K := K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI := (atPrime_finite K p).fintype
  choose w hw using fun v : atPrime K p ↦ prime_above v.val
  choose V hV using fun v ↦ a v (w v) (hw v)
  have ho := isOpen_iInter_of_finite (fun v ↦ (V v).toOpenSubgroup.isOpen')
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho
    (Set.mem_iInter.mpr fun v ↦ (V v).toSubgroup.one_mem)
  exact ⟨U,fun v l hl ↦ ((hV v).other T (hw v) hl).mono (fun _ h ↦ Set.mem_iInter.mp (hU h) v)⟩

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.TwistWeights
section




/-! # Multiplying the initial ordinary weights by the Galois twist -/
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

open Dwork.Correction Isobaric
variable {χ ψ : GK K →* D.Dˣ} {m k : ℤ}

omit [Fact p.Prime] in
theorem Admissible.mul {c d x : D.Dˣ} (hc : Admissible p D m c x)
    (hd : Admissible p D k d x) : Admissible p D (m+k) (c*d) x := by
  constructor
  · intro h
    rw [hc.1 h,hd.1 h,zpow_add]
  intro h
  rw [Units.val_mul,map_mul,(hc.2 h).1,(hd.2 h).1,mul_one,mul_pow,
    (hc.2 h).2,(hd.2 h).2,zpow_add]
  exact ⟨rfl,rfl⟩

omit [NumberField K] [Fact p.Prime] in
theorem twisted_matrix (S : GL ι (FractionRing D.D)) (x : GK K) :
    conjugate (twist q χ) S x = (inc D (χ x).val) • conjugate q S x := by
  change S.inv * (inc D).mapMatrix ((χ x).val • (q x).val) * S.val = _
  rw [TameGeometry.Arc.map_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

def ShiftOn (κ : ℤ_[p] →+* D.D) (χ : GK K →* D.Dˣ) (w : RootIdeal K)
    (H : OpenNormalSubgroup (GK K)) : Prop :=
  ∃ m : ℤ, ∀ x, InertiaAt w x → x ∈ H.toSubgroup → Admissible p D m (χ x) (weight κ x)

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.ShiftOrdinary
section


/-! # Ordinary flags under integral and half-integral shifts on inertia -/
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

open Dwork.Correction Isobaric
variable {χ ψ : GK K →* D.Dˣ} {m k : ℤ}

omit [NumberField K] in
theorem OrdinaryOn.shift (a : OrdinaryOn κ q w H) (h : ShiftOn κ χ w H') :
    OrdinaryOn κ (twist q χ) w (H ⊓ H') := by
  obtain ⟨S,o,k,hs,hg⟩ := a
  obtain ⟨m,hm⟩ := h
  refine ⟨S,o,m+k,?_,?_⟩
  · intro x hx he i j hij
    rw [twisted_matrix,Matrix.smul_apply,hs _ hx he.1 _ _ hij,smul_zero]
  intro x hx he
  obtain ⟨c,hc,hd⟩ := hg _ hx he.1
  refine ⟨χ x*c,(hm x hx he.2).mul hc,?_⟩
  intro i
  rw [twisted_matrix,Matrix.smul_apply,hd,smul_eq_mul,← map_mul,← Units.val_mul,mul_assoc]

def PotentialShift (κ : ℤ_[p] →+* D.D) (χ : GK K →* D.Dˣ) : Prop :=
  ∀ v : atPrime K p, ∀ w, Above w v.val → ∃ H, ShiftOn κ χ w H

omit [NumberField K] in
theorem PotentialOrdinary.shift (h : PotentialOrdinary κ q) (g : PotentialShift κ χ) :
    PotentialOrdinary κ (twist q χ) := by
  intro v w hw
  obtain ⟨H,hH⟩ := h v w hw
  obtain ⟨V,hV⟩ := g v w hw
  exact ⟨_,hH.shift hV⟩

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.RebaseOrdinary
section


/-! # Integral changes of basis in the ordinary filtration -/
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

open Dwork.Correction Isobaric
variable {χ ψ : GK K →* D.Dˣ} {m k : ℤ}

omit [NumberField K] [Fact p.Prime] in
theorem rebased_matrix (S : GL ι (FractionRing D.D)) (P : GL ι D.D) (x : GK K) :
    conjugate (rebasis P q) ((GeneralLinearGroup.map (inc D) P)⁻¹ * S) x =
      conjugate q S x := by
  let f := GeneralLinearGroup.map (n := ι) (inc D)
  change (((f P)⁻¹ * S)⁻¹).val * (f (P⁻¹ * q x * P)).val * ((f P)⁻¹ * S).val = (S⁻¹).val * (f (q x)).val * S.val
  simp only [← Units.val_mul,map_mul,map_inv,_root_.mul_inv_rev,inv_inv,mul_assoc,
    inv_mul_cancel_left,mul_inv_cancel_left]

omit [NumberField K] in
theorem PotentialOrdinary.basis (h : PotentialOrdinary κ q) (P : GL ι D.D) :
    PotentialOrdinary κ (rebasis P q) := by
  intro v w hw
  obtain ⟨H,S,o,m,hs,hg⟩ := h v w hw
  refine ⟨H,(GeneralLinearGroup.map (inc D) P)⁻¹ * S,o,m,?_,?_⟩
  · intro x hx hu
    rw [rebased_matrix]
    exact hs _ hx hu
  intro x hx hu
  rw [rebased_matrix]
  exact hg _ hx hu

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.PullOrdinary
section


/-! # Restriction of a potential flag along a local map of decomposition groups -/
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

omit [NumberField K] [NumberField L] [Algebra L K] in
theorem OrdinaryOn.pull {l : RootIdeal L} {a : decomp l →* GL ι D.D}
    (h : OrdinaryOn κ q w H) (g : decomp l → GK K)
    (ha : ∀ x, a x = q (g x)) (hs : ∀ x, g x ∈ decomp w)
    (hu : ∀ x, g x ∈ H.toSubgroup) (hi : ∀ z : inertia l, InertiaAt w (g (incl l z)))
    (he : ∀ z : inertia l, epsilon K p (g (incl l z)) = epsilon L p z.val) :
    ∃ o, Ordered κ a o := by
  obtain ⟨S,o,m,ht,hd⟩ := h
  have hc (x : decomp l) : conjugate a S x = conjugate q S (g x) := by
    rw [conjugate,conjugate,ha]
  have hw (z : inertia l) : weight κ (g (incl l z)) = inverseWeight κ l z := by
    rw [weight,inverseWeight,he]
  choose c ha hg using fun z ↦ hd _ (hi z) (hu _)
  simp only [hw] at ha hg
  refine ⟨o,S,c,?_,fun x ↦ by rw [hc]; exact ht _ (hs x) (hu x),?_⟩
  · by_cases hp : p = 2
    · exact .inl ⟨m,fun z ↦ (ha z).1 hp⟩
    exact .inr ⟨hp,fun z ↦ ((ha z).2 hp).1,m,fun z ↦ ((ha z).2 hp).2⟩
  · intro z j
    rw [hc]
    exact hg z j

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.InfiniteLocalWeight
section




/-! # Separating the powers of the cyclotomic character on every open inertia subgroup -/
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

theorem powers_inj {G : Type*} [Group G] {a : G} (h : ¬ IsOfFinOrder a) :
    Function.Injective (fun n : ℕ ↦ a ^ n) := by
  have lt {m n : ℕ} (hm : m < n) (he : a^m = a^n) : False :=
    h (isOfFinOrder_iff_pow_eq_one.mpr ⟨n-m,Nat.sub_pos_of_lt hm,
      by rw [pow_sub a hm.le,he,mul_inv_cancel]⟩)
  intro i j he
  rcases lt_trichotomy i j with l|e|l
  · exact (lt l he).elim
  · exact e
  exact (lt l he.symm).elim

theorem separating (R : FieldView L K) (hf : SinglePrime.FullInertia L p)
    (hk : Function.Injective κ) (hv : (p : OK K) ∈ v.val) (hw : Above w v)
    (H : OpenNormalSubgroup (GK K)) :
    ∃ z, InertiaAt w z ∧ z ∈ H.toSubgroup ∧
      Function.Injective (fun i : ℕ ↦ (weight κ z)^i) := by
  obtain ⟨z,hz⟩ := Completions.infinite_inertia R hf hv hw
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hi : H.toSubgroup.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  refine ⟨_,(inertia w).pow_mem z.prop H.toSubgroup.index,H.toSubgroup.pow_index_mem _,?_⟩
  apply powers_inj
  apply PrincipalWeight.infinite hk
  rw [isOfFinOrder_inv_iff,map_pow]
  exact fun h ↦ hz (h.of_pow hi)


end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.ExtendedOrdinary
section



/-! # Descent of an ordinary basis from an arbitrary coefficient field -/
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

def OrdinaryOver (j : FractionRing D.D →+* E) (κ : ℤ_[p] →+* D.D)
    (q : GK K →* GL ι D.D) (w : RootIdeal K) (H : OpenNormalSubgroup (GK K)) : Prop :=
  ∃ (P : GL ι E) (o : Index ι) (m : ℤ),
    (∀ x ∈ decomp w, x ∈ H.toSubgroup → On (upper (rankOf o))
      (P.inv * j.mapMatrix ((inc D).mapMatrix (q x).val) * P.val)) ∧
    ∀ x, InertiaAt w x → x ∈ H.toSubgroup → ∃ c, Admissible p D m c (weight κ x) ∧
      ∀ i, (P.inv * j.mapMatrix ((inc D).mapMatrix (q x).val) * P.val) i i =
        j (inc D (c * weight κ x ^ (o i).val).val)

theorem OrdinaryOver.descend (h : OrdinaryOver j κ q w H)
    (R : FieldView L K) (hf : SinglePrime.FullInertia L p)
    (hk : Function.Injective κ) (hv : (p : OK K) ∈ v.val) (hw : Above w v) :
    OrdinaryOn κ q w H := by
  obtain ⟨P,o,m,hu,he⟩ := h
  obtain ⟨z,hz,hZ,hp⟩ := separating R hf hk hv hw H
  obtain ⟨c,_,hd⟩ := he z hz hZ
  have hi : Function.Injective (fun i ↦ inc D (c * weight κ z ^ (o i).val).val) := by
    intro i l hil
    apply o.injective
    apply Fin.ext
    apply hp
    apply mul_left_cancel (a := c)
    exact Units.ext (IsFractionRing.injective D.D _ hil)
  obtain ⟨Q,hQ⟩ := FlagDescent.descend (hu z (inertia_le w hz) hZ) hd hi
  refine ⟨Q,o,m,fun x hx hx' ↦ (hQ _ (hu _ hx hx')).1,?_⟩
  intro x hx hx'
  obtain ⟨d,had,he'⟩ := he x hx hx'
  refine ⟨d,had,fun i ↦ j.injective ?_⟩
  exact ((hQ _ (hu x (inertia_le w hx) hx')).2 i).trans (he' i)


end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.FlagFromIncreasing
section



/-! # Transfer of a period flag to the ordinary condition before changing the CM field -/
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

abbrev weightIn (j : FractionRing D.D →+* E) (κ : ℤ_[p] →+* D.D)
    (w : RootIdeal K) (x : inertia w) := j (inc D (weight κ x.val).val)

omit [NumberField K] in
theorem ordinary_over_of_flag (hf : Increasing (Fintype.card ι) r₀
    (Subgroup.inclusion (inertia_le w)) (fun i t ↦ θ i t * weightIn j κ w t ^ i.val))
    (hr : ∀ g : decomp w, j.mapMatrix ((inc D).mapMatrix (q g.val).val) = ξ g • r₀ g)
    {m : ℤ} (hs : ∀ t : inertia w, t.val ∈ H.toSubgroup → ∃ c,
      Admissible p D m c (weight κ t.val) ∧ ∀ i, ξ (Subgroup.inclusion (inertia_le w) t)
        * θ i t = j (inc D c.val)) :
    OrdinaryOver j κ q w H := by
  let o := Fintype.equivFin ι
  obtain ⟨P,hP,hd⟩ := hf.twisted o ξ
  refine ⟨P,o,m,fun x hx _ ↦ ?_,fun x hx hx' ↦ ?_⟩
  · rw [hr ⟨x,hx⟩]
    exact hP _
  let t : inertia w := ⟨x,hx⟩
  let s := Subgroup.inclusion (inertia_le w) t
  obtain ⟨c,hc,he⟩ := hs t hx'
  refine ⟨c,hc,fun i ↦ ?_⟩
  have hs' : j.mapMatrix ((inc D).mapMatrix (q x).val) = ξ s • r₀ s := hr s
  rw [hs']
  refine (hd t i).trans ?_
  rw [← mul_assoc,he]
  change j (inc D c.val) * j (inc D (weight κ t.val).val) ^ (o i).val =
    j (inc D (c * weight κ t.val ^ (o i).val).val)
  rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,map_mul,map_pow]


end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.SteinbergFlag
section



/-! # The ordinary flag of a twisted Steinberg realization over the original coefficient field -/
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

structure SteinbergPeriods (j : FractionRing D.D →+* E) (κ : ℤ_[p] →+* D.D)
    (q : GK K →* GL ι D.D) (w : RootIdeal K) where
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
  ξ : decomp w → E
  r : decomp w →* Matrix ι ι E
  realization : ∀ g : decomp w, j.mapMatrix ((inc D).mapMatrix (q g.val).val) = ξ g • r g
  lines : Lines (decomp w) (inertia w) E
  periods : Periods.Comparison B M ν a θ r lines
  classField : RankOne (Subgroup.inclusion (inertia_le w)) (weightIn j κ w) lines
  shift : ∃ (H : OpenNormalSubgroup (GK K)) (m : ℤ), ∀ t : inertia w, t.val ∈ H.toSubgroup →
    ∃ c, Admissible p D m c (weight κ t.val) ∧
      ∀ i, ξ (Subgroup.inclusion (inertia_le w) t) * θ i t = j (inc D c.val)

theorem SteinbergPeriods.ordinary [Nonempty ι] (h : SteinbergPeriods j κ q w)
    (R : FieldView L K) (hf : SinglePrime.FullInertia L p)
    (hk : Function.Injective κ) (hv : (p : OK K) ∈ v.val) (hw : Above w v) :
    ∃ H, OrdinaryOn κ q w H := by
  obtain ⟨H,m,hm⟩ := h.shift
  letI := h.fin
  have hs := split_steinberg Fintype.card_pos h.start h.step h.sum
  have he := h.periods.flag hs h.weil h.classField
  exact ⟨H,(ordinary_over_of_flag he h.realization hm).descend R hf hk hv hw⟩


end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.PadicScalar
section



/-! # The canonical p-adic scalars of a complete local ring with residue characteristic p -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PadicInt
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

theorem injective [IsDomain R] [CharZero R] (κ : ℤ_[p] →+* R) : Function.Injective κ := by
  apply (injective_iff_map_eq_zero κ).mpr
  intro x hx
  by_contra he
  have hu := (unitCoeff he).isUnit.map κ
  have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [unitCoeff_spec he,map_mul,map_pow,map_natCast] at hx
  exact mul_ne_zero hu.ne_zero (pow_ne_zero _ hp) hx

variable [IsLocalRing R] [CharP (ResidueField R) p]

theorem p_power (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) p] (n : ℕ) :
    ringChar (Lower (maximalIdeal R) n) ∣ p^n := by
  have hp : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast]
    exact CharP.cast_eq_zero _ _
  apply ringChar.dvd
  simpa only [map_pow,map_natCast,Nat.cast_pow] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp n))

def approx (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) p] (n : ℕ) : ℤ_[p] →+* Lower (maximalIdeal R) n :=
  (ZMod.castHom (p_power p R n) _).comp (toZModPow n)

end Coefficient

end BUFM.PositiveBG

end
end


-- Positive.UniqueScalar
section


/-! # Uniqueness of p-adic scalars, at finite and infinite precision -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PadicInt
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

theorem finite_scalar {n : ℕ} (h : ringChar R ∣ p^n) (f g : ℤ_[p] →+* R) (x : ℤ_[p]) :
    f x = g x := by
  let t := (toZModPow n x).val
  have hd : (p : ℤ_[p])^n ∣ x - t := by
    rw [← Ideal.mem_span_singleton,← ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast,
      sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  have ev (f : ℤ_[p] →+* R) : f x = t := by
    obtain ⟨c,hc⟩ := hd
    have he := congrArg f hc
    rw [map_sub,map_mul,map_pow,map_natCast,map_natCast,← Nat.cast_pow,
      (ringChar.spec _ _).mpr h,zero_mul,sub_eq_zero] at he
    exact he
  exact (ev f).trans (ev g).symm

variable [IsLocalRing R] [CharP (ResidueField R) p]

theorem unique [IsHausdorff (maximalIdeal R) R] (f g : ℤ_[p] →+* R) : f = g := by
  ext x
  apply Patch.eq_of_precisions (maximalIdeal R)
  exact fun n ↦ finite_scalar (p_power p R n) ((πn _ n).comp f) ((πn _ n).comp g) x

end Coefficient

end BUFM.PositiveBG

end
end


-- Positive.CanonicalScalar
section


/-! # Construction of the scalar inclusion by compatibility of the truncations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PadicInt
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

theorem canonical (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) p] [IsAdicComplete (maximalIdeal R) R] :
    ∃! κ : ℤ_[p] →+* R, ∀ x n, πn (maximalIdeal R) n (κ x) = approx p R n x := by
  let I := maximalIdeal R
  have h (x : ℤ_[p]) {m n : ℕ} (e : m ≤ n) :
      lower I e (approx p R n x) = approx p R m x :=
    finite_scalar (p_power p R m) ((lower I e).comp (approx p R n)) (approx p R m) x
  choose f hf using fun x ↦ lift_entries I (fun n ↦ approx p R n x) (fun e ↦ h x e)
  let g : ℤ_[p] →+* R :=
    { toFun := f
      map_one' := Patch.eq_of_precisions I fun n ↦ by rw [hf,map_one,map_one]
      map_mul' := fun x y ↦ Patch.eq_of_precisions I fun n ↦ by rw [hf,map_mul,map_mul,hf,hf]
      map_zero' := Patch.eq_of_precisions I fun n ↦ by rw [hf,map_zero,map_zero]
      map_add' := fun x y ↦ Patch.eq_of_precisions I fun n ↦ by rw [hf,map_add,map_add,hf,hf] }
  exact ⟨g,hf,fun y _ ↦ unique y g⟩

end Coefficient

end BUFM.PositiveBG

end
end


-- Positive.ScalarPrecision
section




/-! # Finite precision for characters and principal square roots -/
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

abbrev coeffMod (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) : Rˣ →* (Polar.Lower (maximalIdeal R) n)ˣ :=
  Units.map (Polar.πn (maximalIdeal R) n).toMonoidHom

def IntegralChar (χ : G →* Rˣ) : Prop :=
  ∀ n, IsLocallyConstant (fun g ↦ coeffMod R n (χ g))

theorem integral_of_lc (h : IsLocallyConstant χ) : IntegralChar χ :=
  fun n ↦ h.comp (coeffMod R n)

theorem IntegralChar.div (h : IntegralChar χ) (h' : IntegralChar ψ) :
    IntegralChar (χ / ψ) := by
  intro n
  simp only [MonoidHom.div_apply,map_div]
  exact (h n).div (h' n)

theorem IntegralChar.root (h : IntegralChar χ) (h₂ : (2 : ResidueField R) ≠ 0)
    (s : PrincipalRoot χ) : IntegralChar s.r := by
  intro n
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (h n) g] with y hy
  exact Units.ext (s.congruence h₂ _ (congrArg Units.val hy))

theorem IntegralChar.pull {H : Type u} [Group H] [TopologicalSpace H]
    (h : IntegralChar χ) {f : H →* G} (hf : Continuous f) : IntegralChar (χ.comp f) :=
  fun n ↦ (h n).comp_continuous hf

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.IntegralCyclotomic
section



/-! # Continuity of every integral power of the cyclotomic character in the coefficient ring -/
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

def cyclicPower (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) (m : ℤ) : GK K →* D.Dˣ where
  toFun g := weight κ g ^ m
  map_one' := by simp only [weight,map_one,inv_one,one_zpow]
  map_mul' x y := by simp only [weight,map_mul,_root_.mul_inv,map_inv,mul_zpow]

omit [NumberField K] in
theorem weight_lc (κ : ℤ_[p] →+* D.D) (n : ℕ) :
    IsLocallyConstant (fun x : GK K ↦ coeffMod D.D n (weight κ x)) := by
  have he := finite_levels (show Continuous (cyclotomic K p) from
    Units.continuous_val.comp (epsilon_continuous K)) n
  let f := (Polar.πn (maximalIdeal D.D) n).comp κ
  have hf (x : ℤ_[p]) : f x = Coefficient.approx p D.D n x :=
    Coefficient.finite_scalar (Coefficient.p_power p D.D n) _ _ x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp he x] with y hy
  rw [weight,weight,map_inv,map_inv,map_inv,map_inv]
  apply congrArg Inv.inv
  apply Units.ext
  change f (cyclotomic K p y) = f (cyclotomic K p x)
  rw [hf,hf,Coefficient.approx,RingHom.comp_apply,RingHom.comp_apply]
  exact congrArg _ hy

omit [NumberField K] in
theorem cyclic_lc (κ : ℤ_[p] →+* D.D) (m : ℤ) : IntegralChar (cyclicPower K κ m) := by
  intro n
  change IsLocallyConstant (fun x : GK K ↦ coeffMod D.D n (weight κ x ^ m))
  simp only [map_zpow]
  exact (weight_lc κ n).comp (fun x ↦ x ^ m)

end AtCoefficient

end BUFM.PositiveBG

end
end
