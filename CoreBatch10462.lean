import CoreBatch10433
import CoreBatch10369
import FibrePairs
import CoreBatch10025
import CoreBatch00331
import CoreBatch10446
import CoreBatch10294
import CoreBatch10377


-- ResidueColumns
section



/-! # Recovering a matrix from a tower of finite permutations

Naturality under the ordinary reduction of vectors suffices. No additivity or
existence of a characteristic-zero representation is assumed.
-/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix PadicInt SinglePlace.BaseChange.LocalComparison.WD
universe v
variable {p : ℕ} [Fact p.Prime] {V : Type v} [DecidableEq V]

namespace ResidueColumns

def reduce {a b : ℕ} (e : a ≤ b) (x : V → ZMod (p^b)) : V → ZMod (p^a) :=
  fun i ↦ ZMod.castHom (pow_dvd_pow p e) _ (x i)

omit [Fact p.Prime] in
theorem single {a b : ℕ} (e : a ≤ b) (j : V) :
    reduce (p:=p) e (Pi.single j 1) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [reduce,Pi.single_eq_same,map_one]
  simp [reduce,Pi.single_eq_of_ne h]

def Compatible (p : ℕ)
    (F : ∀ a : ℕ, 0 < a → Equiv.Perm (V → ZMod (p^a))) : Prop :=
  ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a ≤ b) (x : V → ZMod (p^b)),
    reduce e (F b hb x) = F a ha (reduce e x)

theorem lift [Fintype V] (F : ∀ a : ℕ, 0 < a → Equiv.Perm (V → ZMod (p^a))) (h : Compatible p F) :
    ∃ A : Matrix V V ℤ_[p], ∀ a ha, (toZModPow a).mapMatrix A = Recovered.columns (F a ha) := by
  have entries (i j : V) : ∃ x : ℤ_[p], ∀ a ha,
      toZModPow a x = Recovered.columns (F a ha) i j := by
    let d (a : ℕ) : ZMod (p^a) :=
      if ha : 0 < a then Recovered.columns (F a ha) i j else 0
    have hd (a b : ℕ) (e : a ≤ b) : ZMod.castHom (pow_dvd_pow p e) _ (d b) = d a := by
      by_cases ha : 0 < a
      · have hb := ha.trans_le e
        simp only [d,dif_pos ha,dif_pos hb]
        have eq := h ha hb e (Pi.single j 1)
        rw [single] at eq
        exact congrFun eq i
      have he : a = 0 := by omega
      subst a
      haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    obtain ⟨x,hx⟩ := TameCoordinate.padic_value d hd
    exact ⟨x,fun a ha ↦ (hx a).trans (dif_pos ha)⟩
  choose A hA using entries
  exact ⟨Matrix.of A,fun a ha ↦ Matrix.ext fun i j ↦ hA i j a ha⟩

end ResidueColumns
end BUFM.PositiveBG.Based

end
end


-- CompleteAction
section



/-! # The continuous representation determined by positive torsion levels -/

noncomputable section
namespace BUFM.PositiveBG.Based.ResidueColumns
open Matrix PadicInt SinglePlace.BaseChange.LocalComparison.WD
universe u v
variable {p : ℕ} [Fact p.Prime] {W : Type v} [Fintype W] [DecidableEq W]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

theorem positive_ext {A B : Matrix W W ℤ_[p]}
    (h : ∀ n : ℕ, 0 < n → (toZModPow n).mapMatrix A = (toZModPow n).mapMatrix B) :
    A = B := by
  apply FiniteMonodromy.ext_integral
  intro n
  by_cases hn : 0 < n
  · exact h n hn
  have : n = 0 := by omega
  subst n
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

structure PositiveLevels (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (W : Type v)
    [Fintype W] [DecidableEq W] (p : ℕ) [Fact p.Prime] where
  r : ∀ a : ℕ, 0 < a → Γ →* Matrix W W (ZMod (p^a))
  lc : ∀ a ha i j, IsLocallyConstant fun g ↦ r a ha g i j
  complete : ∀ g, ∃ A : Matrix W W ℤ_[p], ∀ a ha, (toZModPow a).mapMatrix A = r a ha g

namespace PositiveLevels
variable (T : PositiveLevels Γ W p)

def representation : Γ →* Matrix W W ℤ_[p] where
  toFun g := (T.complete g).choose
  map_one' := positive_ext fun n hn ↦ by
    rw [(T.complete 1).choose_spec n hn,map_one,map_one]
  map_mul' g h := positive_ext fun n hn ↦ by
    rw [(T.complete (g*h)).choose_spec n hn,map_mul,map_mul,
      (T.complete g).choose_spec n hn,(T.complete h).choose_spec n hn]

theorem reduction (g : Γ) (a : ℕ) (ha : 0 < a) :
    (toZModPow a).mapMatrix (T.representation g) = T.r a ha g :=
  (T.complete g).choose_spec a ha

theorem continuous (i j : W) : Continuous fun g ↦ T.representation g i j := by
  apply TameCoordinate.continuous_limit
  intro n
  by_cases hn : 0 < n
  · have he : (fun g ↦ toZModPow n (T.representation g i j)) =
        fun g ↦ T.r n hn g i j :=
      funext fun g ↦ congrArg (fun X ↦ X i j) (T.reduction g n hn)
    rw [he]
    exact T.lc n hn i j
  have : n = 0 := by omega
  subst n
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  rw [IsLocallyConstant.iff_eventually_eq]
  exact fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _

end PositiveLevels
end BUFM.PositiveBG.Based.ResidueColumns

end
end


-- FibreTransport
section





/-! # Geometric Galois permutations in a labelled fibre -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.FibrePairs
open Reduction Primes CategoryTheory Filter Matrix Based
open scoped Topology
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m k : ℕ} {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {C : CoverOn U} {W : Type v} [Fintype W] [DecidableEq W]

theorem locally_constant (x : C.fibre ht) :
    IsLocallyConstant fun g : GK H ↦ move g x := by
  letI : Finite (C.fibre ht) := finite_section C ht
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  suffices h : ∀ᶠ k in 𝓝 g, ∀ y : C.fibre ht, move k x = y → y = move g x by
    exact h.mono fun k hk ↦ hk _ rfl
  rw [Filter.eventually_all]
  intro y
  by_cases he : y = move g x
  · exact Eventually.of_forall fun _ _ ↦ he
  have hne : ¬ ∀ z, y z = move g x z := fun h ↦ he (points_equal h)
  obtain ⟨z,hz⟩ := not_forall.mp hne
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (NormSymbol.radical_lc (x z)) g]
    with b hb eq
  exact False.elim (hz ((congrArg (fun y : C.fibre ht ↦ y z) eq.symm).trans hb))

variable (b : (W → ZMod k) ≃ C.fibre ht)

def orbit (g : GK H) := b.symm.permCongr (permutation C ht g)

omit [Fintype W] [DecidableEq W] in
theorem orbit_eq (g : GK H) (x) : b (orbit b g x) = move g (b x) :=
  b.apply_symm_apply _

omit [Fintype W] [DecidableEq W] in
theorem orbit_lc (x) : IsLocallyConstant fun g : GK H ↦ orbit b g x :=
  (locally_constant (b x)).comp b.symm

theorem matrix_orbit (δ : square C ⟶ C)
    (add : ∀ v w, b (v+w) = push δ (pair C (b v) (b w))) (g : GK H) (v) :
    orbit b g v = Recovered.columns (orbit b g) *ᵥ v := by
  have ha (x y : W → ZMod k) : orbit b g (x+y) = orbit b g x + orbit b g y := by
    apply b.injective
    rw [orbit_eq,add,add,orbit_eq,orbit_eq,move_add]
  let f := (AddMonoidHom.mk' (orbit b g) ha).toZModLinearMap k
  have hf (x) : orbit b g x = LinearMap.toMatrix' f *ᵥ x := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  rw [Recovered.columns_of_matrix hf]
  exact hf v

def columns (δ : square C ⟶ C)
    (add : ∀ v w, b (v+w) = push δ (pair C (b v) (b w))) :
    GK H →* Matrix W W (ZMod k) where
  toFun g := Recovered.columns (orbit b g)
  map_one' := Recovered.columns_of_matrix fun v ↦ by
    rw [Matrix.one_mulVec]
    exact b.injective ((orbit_eq b 1 v).trans (one C _))
  map_mul' g h := Recovered.columns_of_matrix fun v ↦ by
    have e : orbit b (g*h) v = orbit b g (orbit b h v) := by
      apply b.injective
      rw [orbit_eq,orbit_eq,orbit_eq,mul]
    rw [e,matrix_orbit b δ add h,matrix_orbit b δ add g,Matrix.mulVec_mulVec]

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.FibrePairs

end
end


-- TraceGrading
section


/-! # A graded linear model for the odd-dimensional trace polynomial

Only a device for evaluating the alternating trace. No assertion comparing cohomology
theories enters this construction.
-/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric.TraceGrading
open Matrix Module
universe v w
set_option maxHeartbeats 2500000

variable {V : Type v} [Fintype V] [DecidableEq V] {E : Type} [Field E] {G : Type w}
    {n : ℕ}

def Index (V : Type v) (n i : ℕ) : Type v :=
  if n = i then V else if Even i then PUnit.{v+1} else PEmpty.{v+1}

instance (i : ℕ) : Fintype (Index V n i) := by
  unfold Index
  split_ifs <;> infer_instance

def beta (V : Type v) (E : Type) [Field E] (n : ℕ) :
    (V → E) ≃ₗ[E] (Index V n n → E) :=
  LinearEquiv.piCongrLeft' E (fun _ : V ↦ E)
    (Equiv.cast (show V = Index V n n by simp [Index]))

theorem different (hn : Odd n) (j : ℕ) : n ≠ 2 * j :=
  fun h ↦ Nat.not_even_iff_odd.mpr hn (h.symm ▸ even_two_mul j)

def single (V : Type v) (hn : Odd n) (j : ℕ) : Index V n (2*j) ≃ PUnit.{v+1} :=
  Equiv.cast (by rw [Index,if_neg (different hn j),if_pos (even_two_mul j)])

def atOne (V : Type v) (hn : Odd n) (j : ℕ) : Index V n (2*j) := (single V hn j).symm PUnit.unit

def letter (R : Matrix V V E) (a : G → Matrix V V E) (n q i : ℕ) (t : Option G) :
    Module.End E (Index V n i → E) :=
  if e : n = i then e ▸ (beta V E n).conj (t.elim R a).mulVecLin
  else ((if t.isSome then (1:E) else q) ^ (i/2)) • 1

def pull (R : Matrix V V E) (a : G → Matrix V V E) (n q i : ℕ) :
    List (Option G) → Module.End E (Index V n i → E)
  | [] => 1
  | t :: l => pull R a n q i l * letter R a n q i t

def up (V : Type v) (E : Type) [Field E] (hn : Odd n) (j : ℕ) :
    (Index V n (2*j) → E) →ₗ[E] (Index V n (2*(j+1)) → E) where
  toFun x _ := x (atOne V hn j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def model (R : Matrix V V E) (a : G → Matrix V V E) (hn : Odd n) (q : ℕ) :
    Pullbacks n q R a where
  H i := Index V n i → E
  pull := pull R a n q
  identity _ := rfl
  comp i u v := by
    induction u with
    | nil => rw [List.nil_append,pull,mul_one]
    | cons t u ih => rw [List.cons_append,pull,ih,pull,mul_assoc]
  beta := beta V E n
  frobenius x := by
    rw [pull,pull,one_mul,letter,dif_pos rfl,LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  symmetry g x := by
    rw [pull,pull,one_mul,letter,dif_pos rfl,LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  power _ _ := 1
  spans j _ := by
    refine ⟨fun h ↦ one_ne_zero (congrFun h (atOne V hn j)),fun x ↦ ⟨x (atOne V hn j),?_⟩⟩
    funext i
    have he : atOne V hn j = i := (single V hn j).injective (Subsingleton.elim _ _)
    rw [Pi.smul_apply,smul_eq_mul,mul_one,he]
  odd i _ hi he := by
    haveI : IsEmpty (Index V n i) := by
      rw [Index,if_neg (Ne.symm he),if_neg (Nat.not_even_iff_odd.mpr hi)]
      infer_instance
    infer_instance
  hyperplane := up V E hn
  step _ _ := rfl
  unit v := by
    induction v with
    | nil => rfl
    | cons t v ih =>
      rw [pull,letter,dif_neg (by simpa using different hn 0),Nat.zero_div,pow_zero,one_smul,
        mul_one,ih]
  degree j _ t x := by
    simp only [pull,one_mul,letter,dif_neg (different hn _),Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      LinearMap.smul_apply,Module.End.one_apply,map_smul,pow_succ',MulAction.mul_smul]

end BUFM.PositiveBG.Hypersurface.Geometric.TraceGrading

end
end


-- PeriodColumns
section



/-! # From a tensor comparison to an invariant matrix of periods -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.RationalPeriods
open Matrix Module TensorProduct BUFM.Periods.Weil.RationalDescent
open scoped TensorProduct
universe u v
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
variable {k : Type v} [Field k] {R ι : Type u} [CommRing R] [Algebra k R] [Fintype ι] [DecidableEq ι]

def coords (k : Type v) [Field k] (R ι : Type u) [CommRing R] [Algebra k R] [Fintype ι] [DecidableEq ι] :
    (R ⊗[k] (ι → k)) ≃ₗ[R] (ι → R) :=
  (TensorProduct.piRight k R R (fun _ : ι ↦ k)).trans
    (LinearEquiv.piCongrRight fun _ : ι ↦ AlgebraTensorModule.rid k R R)

theorem coords_tmul (a : R) (x : ι → k) (j : ι) :
    coords k R ι (a ⊗ₜ[k] x) j = algebraMap k R (x j) * a := by
  change AlgebraTensorModule.rid k R R (a ⊗ₜ[k] x j) = _
  rw [AlgebraTensorModule.rid_tmul,Algebra.smul_def]

section
variable {k : Type} [Field k] [Algebra k R]

theorem coords_action (σ : R →ₐ[k] R) (M : Matrix ι ι k) (x : R ⊗[k] (ι → k)) :
    coords k R ι (operate σ M.mulVecLin x) =
      (algebraMap k R).mapMatrix M *ᵥ (σ ∘ coords k R ι x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [operate_tmul]
    funext i
    simp only [coords_tmul,mulVecLin_apply,Matrix.mulVec,dotProduct,Function.comp_apply,
      map_sum,map_mul,AlgHom.commutes,Finset.sum_mul,mul_assoc]
    rfl
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,← mulVec_add,map_add]
    apply congrArg (fun w ↦ (algebraMap k R).mapMatrix M *ᵥ w)
    exact funext fun i ↦ (map_add σ _ _).symm

end

theorem coords_single (j : ι) : coords k R ι (1 ⊗ₜ[k] Pi.single j 1) = Pi.single j 1 := by
  ext i
  rw [coords_tmul,mul_one]
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same,map_one]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

variable {k : Type} [Field k]
variable {G : Type u} [Group G] {K : Type u} [Field K] (Z : RationalPeriods k G)
  [Algebra K Z.R]

theorem of_tensor_basis (M : G → Matrix ι ι k)
    (e : (Z.R ⊗[K] (ι → K)) ≃ₗ[Z.R] (Z.R ⊗[k] (ι → k)))
    (h : ∀ g x, operate (Z.σ g).toAlgHom (M g).mulVecLin (value e x) = value e x) :
    Z.invariantBasis M := by
  let F := ((coords K Z.R ι).symm.trans e).trans (coords k Z.R ι)
  obtain ⟨U,hU⟩ := Matrix.GeneralLinearGroup.toLin.surjective
    (LinearMap.GeneralLinearGroup.ofLinearEquiv F)
  have hc (j : ι) : U.valᵀ j =
      coords k Z.R ι (value e (Pi.single j 1)) := by
    rw [← Matrix.mulVec_single_one]
    change (Matrix.GeneralLinearGroup.toLin U).val _ = _
    rw [hU]
    change coords k Z.R ι (e ((coords K Z.R ι).symm (Pi.single j 1))) = _
    rw [← coords_single (k:=K) (R:=Z.R),LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨U,fun g ↦ ?_⟩
  ext i j
  have hx := congrArg (coords k Z.R ι) (h g (Pi.single j 1))
  rw [coords_action,← hc] at hx
  exact congrFun hx i

end BUFM.PositiveBG.Crystalline.RationalPeriods
end

end


-- MatchedPeriodRanks
section


/-! # Identifying column indices from the dimensions of a period comparison -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.RationalPeriods
open Matrix Module TensorProduct BUFM.Periods.Weil.RationalDescent
open scoped TensorProduct
universe u v
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
variable {k : Type v} [Field k] {R ι : Type u} [CommRing R] [Algebra k R] [Fintype ι] [DecidableEq ι]

variable {k : Type} [Field k]
variable {G : Type u} [Group G] {K : Type u} [Field K] (Z : RationalPeriods k G)
  [Algebra K Z.R]

variable {W : Type u} [Fintype W]

theorem of_matched_basis (M : G → Matrix ι ι k)
    (e : (Z.R ⊗[K] (W → K)) ≃ₗ[Z.R] (Z.R ⊗[k] (ι → k)))
    (h : ∀ g x, operate (Z.σ g).toAlgHom (M g).mulVecLin (value e x) = value e x) :
    Z.invariantBasis M := by
  have hr := e.finrank_eq
  rw [finrank_baseChange,finrank_baseChange,finrank_pi,finrank_pi] at hr
  let q : (ι → K) ≃ₗ[K] (W → K) := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_pi,finrank_pi]
    exact hr.symm)
  let b := LinearEquiv.baseChange K Z.R _ _ q
  refine Z.of_tensor_basis M (b.trans e) ?_
  intro g x
  exact h g (q x)

end BUFM.PositiveBG.Crystalline.RationalPeriods
end

end
