import CoreBatch00122
import CoreBatch00121
import BUFM.RootsUnchanged
import CoreBatch00134
import CoreBatch00117
import CoreBatch00127
import BUFM.RawIwahori
import BUFM.MonomialRelations


-- Positive.IntegralPencil
section



/-! # A geometric transvection cuts out the rank-one minors of the original pencil -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


theorem diff_columns (h : Transvection (B*A⁻¹)) :
    ∃ v : ι → k, ∀ j, ∃ t : k, ∀ i, (B.val-A.val) i j = t * v i := by
  obtain ⟨v,hv⟩ := h.2.2
  refine ⟨v,fun j ↦ ?_⟩
  obtain ⟨t,ht⟩ := hv (action A (Pi.single j 1))
  rw [LinearMap.sub_apply,Module.End.one_apply,← Module.End.mul_apply,← map_mul,
    inv_mul_cancel_right,act,act,← Matrix.sub_mulVec,Matrix.mulVec_single_one] at ht
  exact ⟨t,fun i ↦ congrFun ht i⟩

theorem diff_minors (h : Transvection (B*A⁻¹)) : all_minors (B.val-A.val) := by
  obtain ⟨v,hv⟩ := diff_columns h
  intro i j a c
  obtain ⟨t,ht⟩ := hv j
  obtain ⟨s,hs⟩ := hv c
  rw [ht,hs,hs,ht]
  ring

theorem transvection_det (h : Transvection (B*A⁻¹)) : B.val.det = A.val.det := by
  have he := congrArg (fun C : GL ι k ↦ C.val.det) (inv_mul_cancel_right B A)
  change (B * A⁻¹ * A).val.det = B.val.det at he
  rw [Units.val_mul,Matrix.det_mul,h.2.1,one_mul] at he
  exact he.symm

end BUFM.Dwork

end
end


-- Positive.PencilChange
section



/-! # Specializing the pencil on its given lattice -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


variable {R L : Type u} [CommRing R] [Field L] {A₀ B₀ : GL ι R}
    {q : R →+* k} {f : R →+* L} 

theorem all_minors.of_map {M : Matrix ι ι R} (hf : Function.Injective f)
    (h : all_minors (f.mapMatrix M)) : all_minors M := by
  intro i j a c
  apply hf
  rw [map_mul,map_mul]
  exact h i j a c

theorem reduce_polys (hf : Function.Injective f) (q : R →+* k)
    {M N : Matrix ι ι R} (h : (f.mapMatrix M).charpoly = (f.mapMatrix N).charpoly) :
    (q.mapMatrix M).charpoly = (q.mapMatrix N).charpoly := by
  rw [RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,Matrix.charpoly_map,Matrix.charpoly_map] at h ⊢
  rw [Polynomial.map_injective f hf h]

namespace Numbers
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : Rˣ}

def integralList (ζ : Rˣ) (i : ι) : R := ζ.val ^ (exponent D.odd (e i)).val

theorem integral_map (ζ : Rˣ) (q : R →+* k) :
    q.mapMatrix (diagonal (D.integralList e ζ)) =
      diagonal (D.list e (Units.map q.toMonoidHom ζ)) := by
  rw [RingHom.mapMatrix_apply,Matrix.diagonal_map (map_zero q)]
  exact congrArg diagonal (funext fun _ ↦ map_pow _ _ _)

end Numbers

end BUFM.Dwork

end
end


-- Positive.IntegralImage
section


/-! # Geometric generation on the original integral cohomology -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


variable {R L : Type u} [CommRing R] [Field L] {A₀ B₀ : GL ι R}
    {q : R →+* k} {f : R →+* L} 

namespace Numbers
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : Rˣ}

structure LocalMonodromy (D : Numbers) (e : ι ≃ Index D.r) (f : R →+* L) (ζ : Rˣ)
    (A B : GL ι R) : Prop where
  at_zero : (f.mapMatrix B.val).charpoly = (diagonal (D.list e (Units.map f.toMonoidHom ζ))).charpoly
  at_one : Transvection (GeneralLinearGroup.map f B * (GeneralLinearGroup.map f A)⁻¹)
  at_infinity : Long ((Matrix.toLin' (f.mapMatrix A.val)) ^ D.m - 1)

theorem LocalMonodromy.residual [IsDomain R] [IsAlgClosed L]
    (h : D.LocalMonodromy e f ζ A₀ B₀) (hf : Function.Injective f)
    (hζ : IsPrimitiveRoot ζ D.m) (hq : (D.m : k) ≠ 0)
    (q : R →+* k) : 
    IsPrimitiveRoot (Units.map q.toMonoidHom ζ) D.m ∧
    (q.mapMatrix A₀.val).charpoly = (1 : Matrix ι ι k).charpoly ∧
    (q.mapMatrix B₀.val).charpoly = (diagonal (D.list e (Units.map q.toMonoidHom ζ))).charpoly ∧
    all_minors (q.mapMatrix B₀.val - q.mapMatrix A₀.val) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [D.dim e];have := D.n_pos;omega)
  have hv := hζ.map_of_injective (Units.map_injective (f := f.toMonoidHom) hf)
  have hr : IsPrimitiveRoot (Units.map q.toMonoidHom ζ) D.m := IsPrimitiveRoot.coe_units_iff.mp
    (Primes.reduce_primitive q hq (IsPrimitiveRoot.coe_units_iff.mpr hζ))
  have hd : (f.mapMatrix A₀.val).det = 1 := by
    exact (transvection_det h.at_one).symm.trans
      ((same_det h.at_zero).trans (det_diagonal.trans (D.product e hv)))
  have hu := unipotent_charpoly h.at_infinity hd (by rw [D.dim e];exact D.coprime)
  refine ⟨hr,?_,?_,?_⟩
  · have ha := reduce_polys (M := A₀.val) (N := 1) hf q (by rw [map_one,hu])
    rw [map_one] at ha
    exact ha
  · have hb := reduce_polys (M := B₀.val) (N := diagonal (D.integralList e ζ)) hf q
      (by rw [integral_map,h.at_zero])
    rw [integral_map] at hb
    exact hb
  · have he : all_minors (B₀.val - A₀.val) := all_minors.of_map hf (by
      rw [map_sub]
      exact diff_minors h.at_one)
    have he' := he.map q
    rw [map_sub] at he'
    exact he'

theorem LocalMonodromy.image [IsDomain R] [IsAlgClosed L]
    (h : D.LocalMonodromy e f ζ A₀ B₀) (hf : Function.Injective f)
    (hζ : IsPrimitiveRoot ζ D.m) (hq : (D.m : k) ≠ 0)
    (hc : D.classification e (Units.map q.toMonoidHom ζ)) :
    both (GeneralLinearGroup.map q A₀) (GeneralLinearGroup.map q B₀) = special ι k := by
  obtain ⟨hr,ha,hb,he⟩ := h.residual D e hf hζ hq q
  exact D.reduced_image e hr hc ha hb he

end Numbers

end BUFM.Dwork

end
end


-- Positive.ShearOrder
section


/-! # The order of a transvection without restrictions on the rank -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


theorem one_column_det (hc : Column (1 : GL ι k) C j) : C.val.det = C.val j j := by
  have he : C.val = (1 : Matrix ι ι k).updateCol j (fun i ↦
      ∑ l, C.val l j • (1 : Matrix ι ι k) i l) := by
    ext i s
    by_cases hs : s = j
    · subst s
      rw [Matrix.updateCol_self]
      simp [Matrix.one_apply]
    rw [Matrix.updateCol_ne hs,hc i s hs]
    rfl
  calc
    _ = _ := congrArg Matrix.det he
    _ = _ := by rw [Matrix.det_updateCol_sum,Matrix.det_one,smul_eq_mul,mul_one]

theorem one_column_square (h : Column (1 : GL ι k) C j) (hd : C.val.det = 1) :
    (C.val - 1)^2 = 0 := by
  have he : C.val j j = 1 := (one_column_det h).symm.trans hd
  rw [pow_two]
  ext i l
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : s = j
  · subst s
    by_cases hl : l = j
    · subst l
      rw [Matrix.sub_apply,Matrix.sub_apply,he,Matrix.one_apply_eq,sub_self,mul_zero]
    rw [Matrix.sub_apply,Matrix.sub_apply,h j l hl,Units.val_one,sub_self,mul_zero]
  rw [Matrix.sub_apply,h i s hs,Units.val_one,sub_self,zero_mul]

theorem one_column_order [Nonempty ι] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : Column (1 : GL ι k) C j) (hd : C.val.det = 1) : C ^ p = 1 := by
  haveI : CharP (Matrix ι ι k) p := charP_of_injective_algebraMap' k _ p
  have he := pow_eq_zero_of_le (Fact.out : p.Prime).two_le (one_column_square h hd)
  rw [sub_pow_char_of_commute p (Commute.one_right _),one_pow,sub_eq_zero] at he
  exact Units.ext (by simpa using he)

theorem Transvection.primary [Nonempty ι] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : Transvection C) : C ^ p = 1 := by
  have ht : Transvection (C * (1 : GL ι k)⁻¹) := by simpa using h
  obtain ⟨P,j,hj⟩ := common_column (diff_minors ht)
  rw [change,change,map_one] at hj
  have hd : (MulAut.conj P C).val.det = 1 := (det_conjugate P C).trans h.2.1
  apply (MulAut.conj P).injective
  rw [map_pow,map_one]
  exact one_column_order p hj hd

end BUFM.Dwork

end
end


-- Positive.BranchOrders
section



/-! # Orders of all three inertia generators after reduction -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


structure Orders (A B : GL ι k) (m p : ℕ) : Prop where
  infinity : A ^ (p ^ Fintype.card ι) = 1
  zero : B ^ m = 1
  one : (B*A⁻¹)^p = 1

namespace Numbers
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ}

theorem reduced_orders (p : ℕ) [Fact p.Prime] [CharP k p] (h : IsPrimitiveRoot ζ D.m)
    (ha : A.val.charpoly = (1 : Matrix ι ι k).charpoly)
    (hb : B.val.charpoly = (diagonal (D.list e ζ)).charpoly)
    (hr : all_minors (B.val - A.val)) : Orders A B D.m p := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [D.dim e];have := D.n_pos;omega)
  obtain ⟨P,j,hP⟩ := common_column hr
  have hv := D.companion e h ((charpoly_change _ _).trans ha)
    ((charpoly_change _ _).trans hb) hP
  constructor
  · apply (MulAut.conj P).injective
    rw [map_pow,map_one]
    exact hv.primary p
  · apply (MulAut.conj P).injective
    rw [map_pow,map_one]
    exact hv.odd_power
  apply (MulAut.conj P).injective
  rw [map_pow,map_mul,map_inv,map_one]
  exact hv.transvection.primary p

end Numbers

end BUFM.Dwork

end
end


-- Positive.BranchSeparation
section


/-! # Separation of the two transvections by coprime powers -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


variable {L : Type u} [Field L] {X Y : GL ι L} {q : ℕ}
    {U : Subgroup (GL ι k × GL ι L)}

theorem independent {G H : Type u} [Group G] [Group H] {S : Subgroup (G × H)}
    {x : G} {y : H} (h : (x,y) ∈ S) (hx : x^p = 1) (hy : y^q = 1) (hp : p.Coprime q) :
    (x,1) ∈ S ∧ (1,y) ∈ S := by
  constructor
  · apply coprime_mem _ _ hp
    · simpa [Prod.pow_def,hx] using S.one_mem
    have ht := S.pow_mem h q
    simpa [Prod.pow_def,hy] using ht
  apply coprime_mem _ _ hp
  · have ht := S.pow_mem h p
    simpa [Prod.pow_def,hx] using ht
  simpa [Prod.pow_def,hy] using S.one_mem

def loop {G : Type u} [Group G] (x y : G) (i : ℕ) :=
  MulAut.conj (y^i) (y*x⁻¹)

theorem Orders.loop (h : Orders A B m p) (i : ℕ) :
    (Dwork.loop A B i)^p = 1 := by
  rw [Dwork.loop,← map_pow,h.one,map_one]

theorem Orders.generates (h : Orders A B m p) (hc : m.Coprime p)
    (h₀ : ∀ i, Dwork.loop A B i ∈ H) : both A B ≤ H := by
  obtain ⟨ha,hb⟩ := normal_generates (x := A) (y := B) (U := H) h₀ h.infinity h.zero (hc.pow_right _)
  apply (Subgroup.closure_le _).mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|hx
  · exact ha
  exact Set.mem_singleton_iff.mp hx ▸ hb

theorem joint (ha : Orders A B m p) (hb : Orders X Y m q)
    (hp : m.Coprime p) (hq : m.Coprime q) (hd : p.Coprime q)
    (h : ∀ i, (loop A B i,loop X Y i) ∈ U) :
    (both A B).prod (both X Y) ≤ U := by
  have ht i := independent (h i) (ha.loop i) (hb.loop i) hd
  rw [Subgroup.prod_le_iff,Subgroup.map_le_iff_le_comap,Subgroup.map_le_iff_le_comap]
  exact ⟨ha.generates hp (fun i ↦ (ht i).1),hb.generates hq (fun i ↦ (ht i).2)⟩

end BUFM.Dwork

end
end


-- Positive.PowerPullback
section


/-! # The joint image after pullback by the power map -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


variable {L : Type u} [Field L] {X Y : GL ι L} {q : ℕ}
    {U : Subgroup (GL ι k × GL ι L)}

variable {Γ Z : Type u} [Group Γ] [Group Z] {a b₀ : Γ}
    {r : Γ →* GL ι k} {s : Γ →* GL ι L}

theorem loop_winding (w : Γ →* Z) (hc : w a = w b₀) (i : ℕ) :
    loop a b₀ i ∈ w.ker := by
  rw [MonoidHom.mem_ker,loop,MulAut.conj_apply,map_mul,map_inv,map_mul,map_mul,map_inv,hc]
  simp

theorem pullback_image (w : Γ →* Z) (hc : w a = w b₀) (hg : Subgroup.closure {a,b₀} = ⊤)
    (ha : Orders (r a) (r b₀) m p) (hb : Orders (s a) (s b₀) m q)
    (hp : m.Coprime p) (hq : m.Coprime q) (hd : p.Coprime q) :
    (w.ker.map (r.prod s)) = (both (r a) (r b₀)).prod (both (s a) (s b₀)) := by
  apply le_antisymm
  · rw [← range_two (s := r) hg,← range_two (s := s) hg]
    rintro _ ⟨x,_,rfl⟩
    exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩
  apply joint ha hb hp hq hd
  intro i
  refine ⟨_,loop_winding w hc i,?_⟩
  unfold loop
  rw [MonoidHom.prod_apply, MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply]
  simp only [map_mul,map_inv,map_pow]

end BUFM.Dwork

end
end


-- Positive.GeometricFibre
section



/-! # Inputs at the three punctures of the parameter curve -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


variable {Γ : Type u} [Group Γ] {a b₀ : Γ}

structure GeometricFibre (D : Numbers) (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] 
    (a b₀ : Γ) where
  e : ι ≃ Index D.r
  R : Type u
  [ring : CommRing R]
  [domain : IsDomain R]
  L : Type u
  [field : Field L]
  [closed : IsAlgClosed L]
  f : R →+* L
  inj : Function.Injective f
  q : R →+* k
  prime : (D.m : k) ≠ 0
  ζ : Rˣ
  primitive : IsPrimitiveRoot ζ D.m
  system : Γ →* GL ι R
  local_data : D.LocalMonodromy e f ζ (system a) (system b₀)

attribute [instance] GeometricFibre.ring GeometricFibre.domain GeometricFibre.field
  GeometricFibre.closed

namespace GeometricFibre
variable {D : Numbers} (F : GeometricFibre D ι k a b₀)

abbrev r := modRep F.q F.system
abbrev z := Units.map F.q.toMonoidHom F.ζ

theorem reduced : IsPrimitiveRoot F.z D.m :=
  (F.local_data.residual D F.e F.inj F.primitive F.prime F.q).1

theorem orders (p : ℕ) [Fact p.Prime] [CharP k p] : Orders (F.r a) (F.r b₀) D.m p := by
  obtain ⟨hr,ha,hb,he⟩ := F.local_data.residual D F.e F.inj F.primitive F.prime F.q
  exact D.reduced_orders F.e p hr ha hb he

theorem full (h : D.classification F.e F.z) : both (F.r a) (F.r b₀) = special ι k :=
  F.local_data.image D F.e F.inj F.primitive F.prime h

end GeometricFibre

end BUFM.Dwork

end
end


-- Positive.JointGeometric
section


/-! # Joint geometric surjectivity at two and at an odd split prime -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


variable {Γ Z L : Type u} [Group Γ] [Group Z] [Field L] {a b₀ : Γ}
    {D : Numbers} [CharP k 2] [Fact p.Prime] [CharP L p]

theorem joint_geometric (F : GeometricFibre D ι k a b₀) (E : GeometricFibre D ι L a b₀)
    (hk : Nat.card k = 2^(2*D.d)) (hL : Nat.card L = p) (hp : 2 < p)
    (K₂ : Kantor ι k) (Kp : PrimeKantor ι L p) (w : Γ →* Z) (hc : w a = w b₀)
    (hg : Subgroup.closure {a,b₀} = ⊤) :
    w.ker.map (F.r.prod E.r) = (special ι k).prod (special ι L) := by
  have hmp : D.m.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h ↦ E.prime ((CharP.cast_eq_zero_iff L p D.m).mpr h))).symm
  have h₂p := Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp.ne')
  rw [pullback_image w hc hg (F.orders 2) (E.orders p) (Nat.coprime_two_right.mpr D.odd) hmp h₂p]
  rw [F.full (D.even_image F.e F.reduced hk K₂),E.full (D.odd_image E.e hp hL hmp Kp)]

end BUFM.Dwork

end
end


-- Positive.FullFromPunctures
section



/-! # From the two integral monodromies to the projective cover -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable {Δ Z : Type u} [Group Δ] [Group Z] {a b : Δ}
    {D : Numbers} [CharP k 2] {p : ℕ} [Fact p.Prime] [CharP L p]

theorem from_punctures (F : GeometricFibre D ι k a b) (E : GeometricFibre D ι L a b)
    (hk : Nat.card k = 2^(2*D.d)) (hL : Nat.card L = p) (hp : 2 < p)
    (K₂ : Kantor ι k) (Kp : PrimeKantor ι L p) (w : Δ →* Z) (hc : w a = w b)
    (hg : Subgroup.closure {a,b} = ⊤) (j : w.ker →* Γ)
    (hj : ∀ t : w.ker, A.D.mat (j t) = F.r t.val ∧ A.E.mat (j t) = E.r t.val)
    (hs : ∀ t, δ (j t) = 1 ∧ A.S.mat (j t) = 1 ∧ A.T.mat (j t) = 1) :
    A.Full j.range := by
  have he := joint_geometric F E hk hL hp K₂ Kp w hc hg
  refine ⟨?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hs t
  change _ = ((special ι k).prod (special ι L) : Set (GL ι k × GL ι L))
  rw [← he]
  ext x
  constructor
  · rintro _x
    obtain ⟨_,⟨t,rfl⟩,rfl⟩ := _x
    exact ⟨t.val,t.prop,Prod.ext (hj t).1.symm (hj t).2.symm⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨j ⟨t,ht⟩,⟨_,rfl⟩,Prod.ext (hj _).1 (hj _).2⟩

omit [CharP k 2] [CharP L p] [Fact p.Prime] in
theorem Full.even (H : A.Full U) (t : Γ) (ht : t ∈ U) :
    δ t = 1 ∧ A.D.mat t ∈ special ι k ∧ A.E.mat t ∈ special ι L := by
  have hh := Set.mem_image_of_mem (fun g ↦ (A.D.mat g,A.E.mat g)) ht
  rw [H.2] at hh
  exact ⟨(H.1 _ ht).1,hh⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.SimpleCoordinates
section




/-! # Coordinatizing the ordinary and rotated simple affine roots -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open RootBlock
variable {p j : ℕ} [Fact p.Prime]
    {R k D₀ : Type u} [CommRing R] [Field k] [Fintype k] [Group D₀]
    {δ : kˣ →* D₀} {pair : D₀ → D₀ → D} {S : Common χ s (Option kˣ)}

/-- The rank-two subgroup need not be a standard inclusion. This also
allows conjugation by a length-zero rotation in the ambient local group. -/
structure SimpleCoordinates (R : Type u) [CommRing R] (S : Common χ s (Option kˣ))
    (δ : kˣ →* D₀) (pair : D₀ → D₀ → D) where
  incl : Block R →* G
  res : Rˣ →* kˣ
  lift : kˣ → Rˣ
  section_eq : ∀ y, res (lift y) = y
  sign : res (-1) = -1
  swap_eq : incl (RootBlock.swap R) = s
  upper : R → U
  diag : Rˣ → Rˣ → U
  upper_eq : ∀ x, (upper x).val = incl (n x)
  diag_eq : ∀ a b, (diag a b).val = incl (d a b)
  trivial : ∀ x, χ (upper x) = 1
  read : ∀ a b, χ (diag a b) = pair (δ (res a)) (δ (res b))
  base : S.c none = 1
  rep : ∀ y, S.c (some y) = upper (lift y).val

omit [Fact p.Prime] [Fintype k] in
theorem SimpleCoordinates.element (H : SimpleCoordinates R S δ pair) (y : kˣ) :
    s * (S.c (some y)).val * s = (H.upper (H.lift y).inv).val * s *
      (H.diag (H.lift y) (-(H.lift y)⁻¹) * H.upper (H.lift y).inv).val := by
  rw [H.rep,Subgroup.coe_mul,H.upper_eq,H.upper_eq,H.diag_eq]
  simp only [← H.swap_eq]
  simp only [← map_mul]
  rw [reflection, mul_assoc _ (d _ _) (RootBlock.swap R),flipped]
  simp only [mul_assoc]

end BUFM.Control

end
end


-- Positive.SimpleRelation
section


/-! # The diagonal coefficient in the rank-one reflection formula -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open RootBlock
variable {p j : ℕ} [Fact p.Prime]
    {R k D₀ : Type u} [CommRing R] [Field k] [Fintype k] [Group D₀]
    {δ : kˣ →* D₀} {pair : D₀ → D₀ → D} {S : Common χ s (Option kˣ)}

namespace SimpleCoordinates
variable (H : SimpleCoordinates R S δ pair)

omit [Fact p.Prime] [Fintype k] in
theorem switch (a b : Rˣ) : S.σ (χ (H.diag b a)) = χ (H.diag a b) := by
  apply Eq.symm
  apply S.normal
  rw [H.diag_eq,H.diag_eq]
  simp only [← H.swap_eq,← map_mul,flipped]

omit [Fact p.Prime] [Fintype k] in
theorem upper_commute (i : Option kˣ) (y : R) : Commute (S.c i) (H.upper y) := by
  cases i with
  | none => rw [H.base]; exact Commute.one_left _
  | some z =>
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,H.rep,H.upper_eq,H.upper_eq,← map_mul,← map_mul]
    exact congrArg H.incl (RootBlock.commute _ _).eq

include H in
theorem relation (hj : 0 < j) (hd : Nat.card D₀ = p^(2*j)) (hq : p^(3*j) ∣ Nat.card k - 1) :
    S.Reflection (fun y ↦ pair (δ y)⁻¹ (δ y)) := by
  refine ⟨?_,H.base,fun y ↦ ⟨_,_,H.trivial _,fun i ↦ H.upper_commute i _,H.element y,?_⟩⟩
  · simpa only [map_mul,H.swap_eq,map_one] using congrArg H.incl (RootBlock.square (R := R))
  rw [map_mul,H.trivial,mul_one,H.switch,H.read,← neg_one_mul,map_mul,H.sign,map_inv,
    H.section_eq,neg_one_mul,tame_pair δ hj hd hq]
end SimpleCoordinates

end BUFM.Control

end
end


-- Positive.SimpleCosetSquare
section



/-! # The quadratic relation after passage to an operator subring -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open RootBlock
variable {p j : ℕ} [Fact p.Prime]
    {R k D₀ : Type u} [CommRing R] [Field k] [Fintype k] [Group D₀]
    {δ : kˣ →* D₀} {pair : D₀ → D₀ → D} {S : Common χ s (Option kˣ)}

open Iwahori
variable [DecidableEq k]
theorem SimpleCoordinates.square_operator (H : SimpleCoordinates R S δ pair)
    (hj : 0 < j) (hd : Nat.card D₀ = p^(2*j)) (hq : p^(3*j) ∣ Nat.card k - 1)
    (hp : Function.Surjective π) (hc : Function.Surjective χ)
    (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)
    (h : S.Formula π A) :
    A*A = (Nat.card k : Module.End O (Y → O)) +
      (∑ t : kˣ, shift (pair (δ t)⁻¹ (δ t))) * A := by
  have hf : Fintype.card (Option kˣ) = Nat.card k := by
    rw [Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_units]
    exact Nat.sub_add_cancel (Nat.card_pos (α := k))
  rw [← hf]
  exact Common.quadratic hp hc ha h (H.relation hj hd hq)

theorem SimpleCoordinates.quadratic [Fintype D₀] (H : SimpleCoordinates R S δ pair)
    (hj : 0 < j) (hd : Nat.card D₀ = p^(2*j)) (hq : p^(3*j) ∣ Nat.card k - 1)
    (onto : Function.Surjective δ)
    (hp : Function.Surjective π) (hc : Function.Surjective χ)
    (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)
    {B₀ : Type u} [Ring B₀] (inc : B₀ →+* Module.End O (Y → O)) (x : B₀)
    (h : S.Formula π (inc x)) (b : D → B₀) (hb : ∀ d, inc (b d) = shift d) :
    Quadratic.{u,u,u} p j inc x := by
  refine ⟨kˣ,D₀,inferInstance,inferInstance,inferInstance,inferInstance,δ,Nat.card k,fun t ↦ b (pair t⁻¹ t),onto,Nat.card_units k,hd,hq,
    Nat.card_pos,?_⟩
  simp only [hb]
  exact H.square_operator hj hd hq hp hc ha h

end BUFM.Control

end
end


-- Positive.RankData
section



/-! # Finite residue data for each simple root -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open Iwahori Diagonal
variable {W : Type u} [Group W] {L : Length W} {p j : ℕ}
    {w : W →* G} {t₀ : W → Module.End O (Y → O)}

inductive RootData (p j : ℕ) (χ : U →* D) (π : M → Y) (s : G)
    (A : Module.End O (Y → O)) : Prop
  | coord {R k D₀ : Type u} [CommRing R] [Field k] [Fintype k] [DecidableEq k]
      [Group D₀] [Fintype D₀] {δ : kˣ →* D₀} {pair : D₀ → D₀ → D}
      {S : Common χ s (Option kˣ)} (H : SimpleCoordinates R S δ pair)
      (hd : Nat.card D₀ = p^(2*j)) (hq : p^(3*j) ∣ Nat.card k - 1)
      (onto : Function.Surjective δ) (h : S.Formula π A)

theorem RootData.provides [Fact p.Prime] {R : Type u} [Ring R]
    (inc : R →+* Module.End O (Y → O)) (x : R)
    (hp : Function.Surjective π) (hc : Function.Surjective χ)
    (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)
    (b : D → R) (hb : ∀ d, inc (b d) = shift d)
    (hj : 0 < j) (h : RootData p j χ π s (inc x)) :
    Quadratic.{u,u,u} p j inc x := by
  cases h with
  | coord H hd hq onto h' => exact H.quadratic hj hd hq onto hp hc ha inc x h' b hb

end BUFM.Control

end
end


-- Positive.WeightedMonomial
section



/-! # Unscaled monomial relations from the double-coset data -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open Iwahori Diagonal
variable {W : Type u} [Group W] {L : Length W} {p j : ℕ}
    {w : W →* G} {t₀ : W → Module.End O (Y → O)}

variable {α R V H : Type u} [Ring R] [Group H] [Fact p.Prime]
    [MulAction (GroupOf α (p^(2*j))) Y] {χ₀ : U →* GroupOf α (p^(2*j))}
    {B₀ : Coweights p j L α O} {r₁ : H →* W} {proj : α → V}
    {t₁ : W → R} {δ : GroupOf α (p^(2*j)) →* R}
    {inc : R →+* Module.End O (Y → O)}

structure WeylCoordinates (E : IwahoriAction χ₀ π w L t₀)
    (B₀ : Coweights p j L α O) (r₁ : H →* W) (proj : α → V) : Prop where
  roots : ∀ z ∈ L.simple, RootData p j χ₀ π (w z) (t₀ z)
  translates : ∀ i b, E.σ (B₀.c i b) = Equiv.refl _
  permutes : ∀ h, ∃ τ : Equiv.Perm α, (∀ i, proj (τ i) = proj i) ∧
    (∀ i, B₀.twist i = B₀.twist (τ i)) ∧
    (∀ g, E.σ (r₁ h) g = permute τ g) ∧
    ∀ i, r₁ h * ((B₀.c i true)⁻¹ * B₀.c i false) =
      ((B₀.c (τ i) true)⁻¹ * B₀.c (τ i) false) * r₁ h

theorem WeylCoordinates.monomial (hj : 0 < j) (hi : Function.Injective inc)
    (hd : ∀ g, inc (δ g) = shift g) (E : IwahoriAction χ₀ π w L (inc ∘ t₁))
    (H₀ : WeylCoordinates E B₀ r₁ proj) : Monomial inc B₀ t₁ δ r₁ proj := by
  refine ⟨hi,E.braid,fun z hz ↦ (H₀.roots z hz).provides inc _ E.onto E.quotient
    E.action δ hd hj,?_,?_⟩
  · intro i b h
    have he := E.normal (B₀.c i b) h
    rw [H₀.translates] at he
    rw [hd]
    exact he.symm
  intro h
  obtain ⟨τ,h₁,h₂,h₃,h₄⟩ := H₀.permutes h
  refine ⟨τ,h₁,h₂,fun g ↦ ?_,h₄⟩
  rw [hd,hd,← h₃]
  exact E.normal _ _

end BUFM.Control

end
end


-- Positive.AffineLevel
section



/-! # The full Hecke action before restriction to ordinary factors -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

structure AffineLevel (H : RawHecke I O (Y → O)) (C : Coweights p j l (J × ι) O)
    (t₀ : W → Module.End O (Y → O)) (r₁ : WeylGroup J ι →* W) where
  group : Type u
  [grp : Group group]
  M : Type u
  [act : MulAction group M]
  U : Subgroup group
  χ : U →* GroupOf (J × ι) (p^(2*j))
  m : W →* group
  π : M → Y
  operators : IwahoriAction χ π m l t₀
  coordinates : WeylCoordinates operators C r₁ Prod.fst
  away : ∀ g, H.Intertwines H (t₀ g)
  independent : ∀ g, Equivariant (Factors ιw Ω p a) (t₀ g)

attribute [instance] AffineLevel.grp AffineLevel.act
variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)

def AffineLevel.restrict (D : GoodLabels I O) (g : W) :
    commuting (Factors ιw Ω p a) (H.projector D) :=
  RawHecke.projected (A.away g) D (A.independent g)

omit [CharP (ResidueField O) p] [Fintype Ω] [Fintype ιw] [DecidableEq ιw] in
theorem AffineLevel.monomial (hj : 0 < j) (r : Pair Q d (H.projector D)) :
    Monomial (commuting (Factors ιw Ω p a) (H.projector D)).subtype C
      (A.restrict D) (diagonalAction r) r₁ Prod.fst :=
  WeylCoordinates.monomial hj Subtype.val_injective (fun _ ↦ rfl) A.operators A.coordinates

end Cover
end BUFM.Control

end
end
