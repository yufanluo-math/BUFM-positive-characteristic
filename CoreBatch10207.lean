import CoreBatch10139
import CoreBatch00360


-- RedGRegularPair
section


/-! # Two parameters acting regularly modulo a divisor of a scalar -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A : Type u} [CommRing A] {M F G : Type u} [AddCommGroup M]
  [AddCommGroup F] [AddCommGroup G] [Module A M] [Module A F] [Module A G]
  {s : A}

variable {a b : A} {n : ℕ}

def Cancels (J : Ideal A) (s : A) : Prop := ∀ x, s*x ∈ J → x ∈ J

structure Parameters (s a b : A) : Prop where
  ne : a ≠ 0
  ba : Cancels (Ideal.span {a}) b
  sa : Cancels (Ideal.span {a}) s
  sab : Cancels (Ideal.span {a,b}) s

theorem Cancels.power {J : Ideal A} (h : Cancels J s) (n : ℕ) : Cancels J (s^n) := by
  induction n with
  | zero => intro x hx;simp only [pow_zero,one_mul] at hx;exact hx
  | succ n ih =>
    intro x hx
    rw [pow_succ',mul_assoc] at hx
    exact ih _ (h _ hx)

theorem Pair.ux_power (P : Pair s F) (n : ℕ) (v : F) :
    (P.U^n) ((P.X^n) v) = s^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (P.U),pow_succ' (P.X),Module.End.mul_apply,Module.End.mul_apply,P.ux,
      map_smul,ih,smul_smul,pow_succ']

variable [IsDomain A] [Module.Finite A F] [Module.Free A F]

theorem Cancels.one (h : Cancels (Ideal.span {a}) s) {v z : F} (he : s • v = a • z) :
    ∃ w, v = a • w := by
  let e := (Module.finBasis A F).equivFun
  have hc (i) : a ∣ e v i := by
    apply Ideal.mem_span_singleton.mp
    apply h
    exact Ideal.mem_span_singleton.mpr ⟨e z i,congrFun
      ((e.map_smul s v).symm.trans ((congrArg e he).trans (e.map_smul a z))) i⟩
  choose c hc' using hc
  refine ⟨e.symm c,e.injective ?_⟩
  rw [map_smul,e.apply_symm_apply]
  exact funext hc'

theorem Cancels.two (h : Cancels (Ideal.span {a,b}) s) {v y z : F}
    (he : s • v = a • y + b • z) : ∃ w u, v = a • w + b • u := by
  let e := (Module.finBasis A F).equivFun
  have hc (i) : e v i ∈ Ideal.span {a,b} := by
    apply h
    apply Ideal.mem_span_pair.mpr
    refine ⟨e y i,e z i,?_⟩
    rw [mul_comm _ a,mul_comm _ b]
    have hh := congrFun (congrArg e he) i
    rw [map_add,map_smul,map_smul,map_smul] at hh
    exact hh.symm
  choose c d hd using fun i ↦ Ideal.mem_span_pair.mp (hc i)
  refine ⟨e.symm c,e.symm d,e.injective ?_⟩
  rw [map_add,map_smul,map_smul,e.apply_symm_apply,e.apply_symm_apply]
  exact funext fun i ↦ (hd i).symm.trans (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _))

theorem Parameters.one (h : Parameters s a b) (P : Pair s F) {v z : F}
    (he : a • v = (P.X^n) z) : ∃ w, v = (P.X^n) w := by
  have hv := congrArg (fun y ↦ (P.U^n) y) he
  dsimp only at hv
  rw [map_smul,P.ux_power] at hv
  obtain ⟨w,rfl⟩ := (h.sa.power n).one hv.symm
  rw [map_smul] at he
  exact ⟨w,smul_right_injective F h.ne he⟩

theorem Parameters.two (h : Parameters s a b) (P : Pair s F) {v y z : F}
    (he : b • v = a • y + (P.X^n) z) : ∃ w u, v = a • w + (P.X^n) u := by
  have hv := congrArg (fun w ↦ (P.U^n) w) he
  dsimp only at hv
  rw [map_add,map_smul,map_smul,P.ux_power] at hv
  have eq : s^n • z = a • (-((P.U^n) y)) + b • ((P.U^n) v) := by
    rw [smul_neg,hv,neg_add_cancel_left]
  obtain ⟨c,d,rfl⟩ := (h.sab.power n).two eq
  have hd : b • (v - (P.X^n) d) = a • (y+(P.X^n) c) := by
    rw [smul_sub,he,map_add,map_smul,map_smul,← add_assoc,add_sub_cancel_right,smul_add]
  obtain ⟨w,hw⟩ := h.ba.one hd
  exact ⟨w,d,sub_eq_iff_eq_add.mp hw⟩

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGDualPatching
section


/-! # Patching two local sections in a dual module -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A : Type u} [CommRing A] {M F G : Type u} [AddCommGroup M]
  [AddCommGroup F] [AddCommGroup G] [Module A M] [Module A F] [Module A G]
  {s : A}

variable {P : Pair s F} {Q : Pair s M} {U : Pair s G} {f : F →ₗ[A] M} {g : G →ₗ[A] F}

theorem Intertwines.power (h : Intertwines P Q f) (n : ℕ) (v : F) :
    f ((P.X^n) v) = (Q.X^n) (f v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ' Q.X,Module.End.mul_apply,h.x,ih,Module.End.mul_apply]

theorem stabilization [IsNoetherian A M] (h : Intertwines P Q f) :
    ∃ n : ℕ, ∀ v w, f v = (Q.X^(n+1)) w → ∃ z, f v = Q.X (f z) := by
  let W (n : ℕ) := Submodule.comap (Q.X^n) (LinearMap.range f)
  have hs (n) : W n ≤ W (n+1) := by
    rintro y ⟨x,hx⟩
    refine ⟨P.X x,?_⟩
    rw [h.x,hx,pow_succ',Module.End.mul_apply]
  let c : ℕ →o Submodule A M := ⟨W,monotone_nat_of_le_succ hs⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance c
  refine ⟨n,fun v w hv ↦ ?_⟩
  have hw : w ∈ c n := by
    rw [hn _ (Nat.le_succ n)]
    exact ⟨v,hv⟩
  obtain ⟨z,hz⟩ := hw
  exact ⟨z,by rw [hv,hz,pow_succ',Module.End.mul_apply]⟩

variable [IsDomain A] [IsNoetherianRing A]

theorem Pair.patch [Module.Finite A M] (Q : Pair s M) (hs : s ≠ 0) :
    ∃ n : ℕ, ∀ a b, Parameters s a b → ∀ y z w : Dual A M,
      b • y = a • z + (Q.dual.X^(n+1)) w →
      ∃ v u, y = a • v + Q.dual.X u := by
  obtain ⟨F,G,_,_,_,_,_,_,_,_,P,U,α,β,hi,he,hα,hβ⟩ := Q.presentation
  obtain ⟨n,hn⟩ := stabilization hβ
  have zero (x) : β (α x) = 0 := (he _).mpr ⟨x,rfl⟩
  refine ⟨n,fun a b h y z w hw ↦ ?_⟩
  have hy := congrArg α hw
  rw [map_add,map_smul,map_smul,hα.power] at hy
  obtain ⟨v,t,hv⟩ := h.two P hy
  have ht := congrArg β hv
  rw [zero,map_add,map_smul,hβ.power] at ht
  have h' : a • β v = (U.X^(n+1)) (-β t) := by
    rw [map_neg];exact eq_neg_of_add_eq_zero_left ht.symm
  obtain ⟨j,hj⟩ := h.one U h'
  obtain ⟨r,hr⟩ := hn v j hj
  obtain ⟨l,hl⟩ := (he (v-P.X r)).mp (by rw [map_sub,hβ.x,hr,sub_self])
  let d := a • r + (P.X^n) t
  have hd : α (y-a • l) = P.X d := by
    rw [map_sub,map_smul,hl,hv,smul_sub,pow_succ',Module.End.mul_apply]
    unfold d
    rw [map_add,map_smul]
    abel
  have hd' := congrArg β hd
  rw [zero,hβ.x] at hd'
  have hz : β d = 0 := by
    apply smul_right_injective G hs
    change s • β d = s • (0 : G)
    rw [smul_zero,← U.ux,← hd',map_zero]
  obtain ⟨u,hu⟩ := (he _).mp hz
  refine ⟨l,u,?_⟩
  have hl' : y - a • l = Q.dual.X u := hi (by rw [hd,hα.x,hu])
  rw [add_comm];exact sub_eq_iff_eq_add.mp hl'

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGIntegralForms
section


/-! # Integral forms and the order defined by their dual -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open scoped nonZeroDivisors
variable (A R K L : Type u) [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra R L]

def forms : Submodule A (Dual K L) where
  carrier := {φ | ∀ r : R, ∃ a : A, algebraMap A K a = φ (algebraMap R L r)}
  zero_mem' := fun _ ↦ ⟨0,map_zero _⟩
  add_mem' := by
    intro φ ψ hφ hψ r
    obtain ⟨a,ha⟩ := hφ r
    obtain ⟨b,hb⟩ := hψ r
    exact ⟨a+b,by rw [map_add,ha,hb];rfl⟩
  smul_mem' := by
    intro c φ hφ r
    obtain ⟨a,ha⟩ := hφ r
    exact ⟨c*a,by rw [map_mul,ha,LinearMap.smul_apply,Algebra.smul_def]⟩

def move (r : R) : Module.End A (forms A R K L) where
  toFun φ := ⟨φ.val.comp (LinearMap.mulLeft K (algebraMap R L r)),fun y ↦ by
    change ∃ a, algebraMap A K a = φ.val (algebraMap R L r * algebraMap R L y)
    rw [← map_mul];exact φ.property _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bounded : Subring L where
  carrier := {z | ∀ φ : forms A R K L, ∃ a : A, algebraMap A K a = φ.val z}
  zero_mem' := fun φ ↦ ⟨0,by rw [map_zero,map_zero]⟩
  one_mem' := fun φ ↦ by simpa only [map_one] using φ.property (1 : R)
  add_mem' := by
    intro x y hx hy φ
    obtain ⟨a,ha⟩ := hx φ
    obtain ⟨b,hb⟩ := hy φ
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  neg_mem' := by
    intro x hx φ
    obtain ⟨a,ha⟩ := hx φ
    exact ⟨-a,by rw [map_neg,ha,map_neg]⟩
  mul_mem' := by
    intro x y hx hy φ
    let ψ : forms A R K L := ⟨φ.val.comp (LinearMap.mulLeft K x),fun r ↦ by
      change ∃ a, algebraMap A K a = φ.val (x * algebraMap R L r)
      rw [mul_comm]
      exact hx (move A R K L r φ)⟩
    exact hy ψ

def ambientOrder : Subalgebra R L :=
  { bounded A R K L with algebraMap_mem' := fun r φ ↦ φ.property r }

variable [Algebra A R] [Algebra A L] [IsScalarTower A R L] [IsScalarTower A K L]

def operated {x u : R} {s : A} (he : x*u = algebraMap A R s) :
    Pair s (forms A R K L) where
  X := move A R K L x
  U := move A R K L u
  xu := by
    intro φ
    apply Subtype.ext
    ext z
    change φ.val (algebraMap R L u * (algebraMap R L x * z)) = s • φ.val z
    rw [← mul_assoc,← map_mul,mul_comm u,he,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A K L,← Algebra.smul_def,map_smul,smul_eq_mul]
    exact (Algebra.smul_def s _).symm
  ux := by
    intro φ
    apply Subtype.ext
    ext z
    change φ.val (algebraMap R L x * (algebraMap R L u * z)) = s • φ.val z
    rw [← mul_assoc,← map_mul,he,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A K L,← Algebra.smul_def,map_smul,smul_eq_mul]
    exact (Algebra.smul_def s _).symm

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGFormValues
section


/-! # Evaluation in the dual lattice and common denominators -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open scoped nonZeroDivisors
variable {A R K L : Type u} [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra R L]

theorem multiplier (A : Type u) [CommRing A] [Nontrivial A] [IsDomain R]
    [Algebra A R] [Module.Finite A R] {x : R} (hx : x ≠ 0) :
    ∃ s : A, s ≠ 0 ∧ ∃ v : R, x*v = algebraMap A R s := by
  have hn := Ideal.comap_ne_bot_of_integral_mem hx (I:=Ideal.span {x})
    (Ideal.subset_span (Set.mem_singleton _)) (Algebra.IsIntegral.isIntegral (R:=A) x)
  obtain ⟨s,hs,hs'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hs)
  exact ⟨s,hs',v,hv.symm⟩

variable [IsFractionRing A K]

def value (z : ambientOrder A R K L) : Dual A (forms A R K L) where
  toFun φ := (z.property φ).choose
  map_add' φ ψ := by
    apply IsFractionRing.injective A K
    rw [map_add,(z.property φ).choose_spec,(z.property ψ).choose_spec,
      (z.property (φ+ψ)).choose_spec]
    rfl
  map_smul' c φ := by
    apply IsFractionRing.injective A K
    change algebraMap A K (z.property (c • φ)).choose =
      algebraMap A K (c * (z.property φ).choose)
    rw [map_mul,(z.property _).choose_spec,(z.property _).choose_spec]
    exact Algebra.smul_def c _

theorem cast_value (z : ambientOrder A R K L) (φ : forms A R K L) :
    algebraMap A K (value z φ) = φ.val z.val := (z.property φ).choose_spec

theorem value_add (z w : ambientOrder A R K L) :
    value (z+w) = value z + value w := by
  ext φ
  apply IsFractionRing.injective A K
  rw [LinearMap.add_apply,map_add,cast_value,cast_value,cast_value]
  exact map_add _ _ _

theorem value_mul (r : R) (z : ambientOrder A R K L) :
    value (algebraMap R _ r * z) = (move A R K L r).dualMap (value z) := by
  ext φ
  apply IsFractionRing.injective A K
  rw [LinearMap.dualMap_apply,cast_value,cast_value]
  rfl

variable [Algebra A R] [Algebra A L] [IsScalarTower A R L] [IsScalarTower A K L]

def pairing : ambientOrder A R K L →ₗ[A] Dual A (forms A R K L) where
  toFun := value
  map_add' := value_add
  map_smul' a z := by
    ext φ
    apply IsFractionRing.injective A K
    change algebraMap A K (value (a • z) φ) = algebraMap A K (a * value z φ)
    rw [map_mul,cast_value,cast_value]
    change φ.val (a • z.val) = _
    rw [φ.val.map_smul_of_tower,Algebra.smul_def]

variable [IsDomain A] [IsDomain R] [IsFractionRing R L] [Module.Finite A R]

theorem clear (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    [Algebra A L] [Algebra R L] [IsScalarTower A R L] [IsDomain A] [IsDomain R]
    [IsFractionRing R L] [Module.Finite A R] (z : L) :
    ∃ s : A, s ≠ 0 ∧ ∃ r : R, s • z = algebraMap R L r := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=R) z
  obtain ⟨s,hs,v,hv⟩ := multiplier A (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  refine ⟨s,hs,a*v,?_⟩
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply A R L,← hv,map_mul,map_mul]
  have h : algebraMap R L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  field_simp
  ring

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGFormSpanning
section


/-! # Finiteness of the integral forms and clearing denominators on a basis -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open scoped nonZeroDivisors
variable (A R K L : Type u) [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra R L]
variable [Algebra A R] [Algebra A L] [IsScalarTower A R L] [IsScalarTower A K L]
variable [IsDomain A] [IsDomain R] [IsFractionRing A K] [IsFractionRing R L]
    [Module.Finite A R]

theorem finite_forms [IsNoetherianRing A] : Module.Finite A (forms A R K L) := by
  obtain ⟨n,v,hv⟩ := SeriesFibres.generators (A:=A) (M:=R)
  let C := ambientOrder A R K L
  let e : forms A R K L →ₗ[A] (Fin n → A) :=
    LinearMap.pi fun i ↦ value (algebraMap R C (v i))
  apply Module.Finite.of_injective e
  apply (injective_iff_map_eq_zero _).mpr
  intro φ h
  have h₁ (i) : φ.val (algebraMap R L (v i)) = 0 := by
    have he : value (algebraMap R C (v i)) φ = 0 := congrFun h i
    exact (cast_value (algebraMap R C (v i)) φ).symm.trans
      ((congrArg (algebraMap A K) he).trans (map_zero _))
  have h₂ (r : R) : φ.val (algebraMap R L r) = 0 := by
    obtain ⟨c,rfl⟩ := hv r
    rw [map_sum,map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Algebra.smul_def (c i) (v i),map_mul,← IsScalarTower.algebraMap_apply A R L,
      ← Algebra.smul_def,φ.val.map_smul_of_tower,h₁,smul_zero]
  apply Subtype.ext
  ext z
  obtain ⟨s,hs,r,hr⟩ := clear A R z
  have hi : algebraMap A K s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs
  apply mul_left_cancel₀ hi
  change algebraMap A K s * φ.val z = algebraMap A K s * 0
  rw [mul_zero,← Algebra.smul_def,← φ.val.map_smul_of_tower,hr,h₂]

omit [IsDomain R] [IsFractionRing R L] in
theorem clear_dual {ι : Type u} [Finite ι] (v : ι → Dual K L) :
    ∃ s : A, s ≠ 0 ∧ ∀ i, s • v i ∈ forms A R K L := by
  obtain ⟨n,b,hb⟩ := SeriesFibres.generators (A:=A) (M:=R)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰
    (fun p : ι × Fin n ↦ v p.1 (algebraMap R L (b p.2)))
  refine ⟨s.val,mem_nonZeroDivisors_iff_ne_zero.mp s.property,fun i r ↦ ?_⟩
  obtain ⟨c,rfl⟩ := hb r
  have hv (j : Fin n) : ∃ x : A, algebraMap A K x =
      (s.val • v i) (algebraMap R L (b j)) := hs (i,j)
  choose x hx using hv
  refine ⟨∑ j, c j * x j,?_⟩
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def (c j) (b j),map_mul,map_mul,hx,← IsScalarTower.algebraMap_apply A R L,
    ← Algebra.smul_def (c j) (algebraMap R L (b j)),(s.val • v i).map_smul_of_tower,Algebra.smul_def]

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGFormBasis
section


/-! # An integral multiple of a dual basis detects all forms -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open scoped nonZeroDivisors
variable {A R K L : Type u} [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra R L]
variable [Algebra A R] [Algebra A L] [IsScalarTower A R L] [IsScalarTower A K L]
variable [IsDomain A] [IsDomain R] [IsFractionRing A K] [IsFractionRing R L]
    [Module.Finite A R]

def ev (z : L) : forms A R K L →ₗ[A] K where
  toFun φ := φ.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ι : Type u} [Fintype ι] (b : Basis ι K L) {s : A}
    {v : ι → forms A R K L}

omit [IsDomain R] [IsFractionRing R L] [Module.Finite A R] [IsScalarTower A R L]
    [IsScalarTower A K L] [Algebra A R] [Algebra A L] in
theorem tests (hs : s ≠ 0) (hv : ∀ i, (v i).val = s • b.coord i)
    (f g : forms A R K L →ₗ[A] K) (h : ∀ i, f (v i) = g (v i)) : f = g := by
  ext φ
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ (fun i ↦ φ.val (b i))
  have h' (i) : ∃ a : A, algebraMap A K a = t.val • φ.val (b i) := ht i
  choose c hc using h'
  have he : (t.val*s) • φ = ∑ i, c i • v i := by
    apply Subtype.ext
    change (t.val*s) • φ.val = (forms A R K L).subtype (∑ i, c i • v i)
    rw [map_sum,← smul_smul]
    simp only [LinearMap.map_smul,Submodule.subtype_apply,hv]
    rw [smul_comm,← b.sum_dual_apply_smul_coord φ.val,Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,Algebra.smul_def,hc,show algebraMap K K = RingHom.id K from rfl,RingHom.id_apply]
    ring
  have hn : algebraMap A K (t.val*s) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
      (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp t.property) hs)
  apply mul_left_cancel₀ hn
  rw [← Algebra.smul_def,← Algebra.smul_def,← map_smul,← map_smul,he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,map_smul,h]

omit [IsDomain R] [IsFractionRing R L] [Module.Finite A R] [IsScalarTower A R L]
    [IsScalarTower A K L] [Algebra A R] [Algebra A L] [IsDomain A] in
theorem interpolate (hs : s ≠ 0) (hv : ∀ i, (v i).val = s • b.coord i) (c : ι → K) :
    ∃ z : L, ∀ i, (v i).val z = c i := by
  have hn : algebraMap A K s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs
  refine ⟨∑ i, (c i / algebraMap A K s) • b i,fun i ↦ ?_⟩
  rw [hv,LinearMap.smul_apply,Algebra.smul_def,map_sum]
  simp [map_smul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,hn]
  exact mul_div_cancel₀ _ hn

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGLatticeOrder
section


/-! # The dual lattice is a finite domain in the fraction field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open scoped nonZeroDivisors
variable (A R K L : Type u) [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra R L]
variable [Algebra A R] [Algebra A L] [IsScalarTower A R L] [IsScalarTower A K L]
variable [IsDomain A] [IsDomain R] [IsFractionRing A K] [IsFractionRing R L]
    [Module.Finite A R]
variable [FiniteDimensional K L]

omit [IsFractionRing R L] [IsDomain R] in
theorem bijective : Function.Bijective
    (pairing : ambientOrder A R K L →ₗ[A] Dual A (forms A R K L)) := by
  let b := Module.Free.chooseBasis K L
  obtain ⟨s,hs,hv⟩ := clear_dual A R K L b.coord
  let v (i) : forms A R K L := ⟨_,hv i⟩
  have h (i) : (v i).val = s • b.coord i := rfl
  constructor
  · intro y z he
    apply Subtype.ext
    apply b.repr.injective
    ext i
    have eq := congrArg (algebraMap A K) (LinearMap.congr_fun he (v i))
    change algebraMap A K (value y (v i)) = algebraMap A K (value z (v i)) at eq
    rw [cast_value,cast_value,h,LinearMap.smul_apply,LinearMap.smul_apply,
      Algebra.smul_def,Algebra.smul_def] at eq
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs) eq
  · intro w
    obtain ⟨z,hz⟩ := interpolate b hs h (fun i ↦ algebraMap A K (w (v i)))
    have he := tests b hs h (ev z) ((Algebra.linearMap A K).comp w) hz
    have hv (φ : forms A R K L) : algebraMap A K (w φ) = φ.val z :=
      (LinearMap.congr_fun he φ).symm
    let y : ambientOrder A R K L := ⟨z,fun φ ↦ ⟨_,hv φ⟩⟩
    refine ⟨y,?_⟩
    ext φ
    exact IsFractionRing.injective A K ((cast_value y φ).trans (hv φ).symm)

theorem order_finite [IsNoetherianRing A] : Module.Finite R (ambientOrder A R K L) := by
  haveI := finite_forms A R K L
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' A (forms A R K L)
  haveI : Module.Finite A (Dual A (forms A R K L)) :=
    Module.Finite.of_injective q.dualMap (LinearMap.dualMap_injective_of_surjective hq)
  haveI : Module.Finite A (ambientOrder A R K L) :=
    Module.Finite.of_injective pairing (bijective A R K L).injective
  exact Module.Finite.of_restrictScalars_finite A R _

theorem order_local [IsNoetherianRing A] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : IsLocalRing (ambientOrder A R K L) := by
  let C := ambientOrder A R K L
  have hf : (algebraMap R C).Finite :=
    FiniteResidueNormalization.finite_algebraMap_iff.mpr (order_finite A R K L)
  exact (Patch.CompleteAlgebra.complete_finite _ hf).1

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGOrderPatching
section


/-! # Patching modulo a power in a finite local domain -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open scoped nonZeroDivisors
variable (A R K L : Type u) [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra R L]
variable [Algebra A R] [Algebra A L] [IsScalarTower A R L] [IsScalarTower A K L]
variable [IsDomain A] [IsDomain R] [IsFractionRing A K] [IsFractionRing R L]
    [Module.Finite A R]
variable [FiniteDimensional K L]

variable [IsNoetherianRing A]

theorem patch_order {s : A} (hs : s ≠ 0) {x u : R} (he : x*u = algebraMap A R s) :
    let C := ambientOrder A R K L
    let r := algebraMap R C
    ∃ n : ℕ, ∀ a b, Parameters s a b → ∀ y z w : C,
      b • y = a • z + r x ^ (n+1) * w → ∃ v t : C, y = a • v + r x * t := by
  intro C r
  haveI := finite_forms A R K L
  let Q := operated A R K L he
  let e : C →ₗ[A] Dual A (forms A R K L) := pairing
  have hm (w : C) : e (r x * w) = Q.dual.X (e w) := value_mul x w
  have hp (k : ℕ) (w : C) : e (r x ^ k * w) = (Q.dual.X^k) (e w) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_assoc,hm,ih,pow_succ',Module.End.mul_apply]
  obtain ⟨n,hn⟩ := Q.patch hs
  obtain ⟨hi,hj⟩ := bijective A R K L
  refine ⟨n,fun a b h y z w hw ↦ ?_⟩
  have hv := congrArg e hw
  rw [map_add,map_smul,map_smul,hp] at hv
  obtain ⟨V,T,hvt⟩ := hn a b h _ _ _ hv
  obtain ⟨v,rfl⟩ := hj V
  obtain ⟨t,rfl⟩ := hj T
  refine ⟨v,t,hi ?_⟩
  change e y = e (a • v + r x * t)
  rw [map_add,map_smul,hm]
  exact hvt

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGNoSeparation
section


/-! # Two closed blocks cannot be separated above a regular triple -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open scoped nonZeroDivisors
variable (A R K L : Type u) [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra R L]
variable [Algebra A R] [Algebra A L] [IsScalarTower A R L] [IsScalarTower A K L]
variable [IsDomain A] [IsDomain R] [IsFractionRing A K] [IsFractionRing R L]
    [Module.Finite A R]
variable [FiniteDimensional K L]

variable [IsNoetherianRing A] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {I J P Q : Ideal R} [P.IsPrime] [Q.IsPrime]

include K L in
theorem no_separation {x u : R} {s : A} (hs : s ≠ 0)
    (he : x*u = algebraMap A R s) (hx : x ∈ I ⊓ J)
    (hr : I ⊓ J ≤ (Ideal.span {x}).radical)
    (hp : I ≤ P) (hq : J ≤ Q)
    (ht : ∀ t : ℕ, 0 < t → ∃ a b : A, Parameters s a b ∧
      algebraMap A R a ∈ I^t ⊔ J^t ∧ algebraMap A R b ∈ I^t ⊔ J^t ∧
      algebraMap A R a ∉ P ∧ algebraMap A R a ∉ Q) : False := by
  let C := ambientOrder A R K L
  let r := algebraMap R C
  haveI := order_finite A R K L
  haveI := order_local A R K L
  have hi : Function.Injective r := fun _ _ h ↦
    IsFractionRing.injective R L (congrArg Subtype.val h)
  obtain ⟨P',_,hP',heP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal C)
    (by rw [Ideal.comap_bot_of_injective _ hi];exact bot_le)
  obtain ⟨Q',_,hQ',heQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal C)
    (by rw [Ideal.comap_bot_of_injective _ hi];exact bot_le)
  obtain ⟨n,hn⟩ := patch_order A R K L hs he
  have hrad : I*J ≤ (Ideal.span {x^(n+1)}).radical := by
    rw [← Ideal.span_singleton_pow,Ideal.radical_pow _ (Nat.succ_ne_zero _)]
    exact Ideal.mul_le_inf.trans hr
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  let t := m+1
  have hmn : I^t * J^t ≤ Ideal.span {x^(n+1)} := by
    rw [← mul_pow]
    exact (Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm
  obtain ⟨a,b,h,ha,hb,haP,haQ⟩ := ht t (Nat.succ_pos _)
  obtain ⟨a₁,ha₁,a₂,ha₂,h₁⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b₁,hb₁,b₂,hb₂,h₂⟩ := Submodule.mem_sup.mp hb
  have hxy : algebraMap A R b*a₁ - algebraMap A R a*b₁ ∈ Ideal.span {x^(n+1)} := by
    rw [← h₁,← h₂,show (b₁+b₂)*a₁-(a₁+a₂)*b₁ = a₁*b₂-b₁*a₂ by ring]
    exact hmn ((I^t * J^t).sub_mem (Ideal.mul_mem_mul ha₁ hb₂) (Ideal.mul_mem_mul hb₁ ha₂))
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hxy
  have hw' : b • r a₁ = a • r b₁ + r x^(n+1) * r w := by
    rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply A R C,
      IsScalarTower.algebraMap_apply A R C]
    change r _ * r _ = r _ * r _ + _
    rw [← map_pow,← map_mul,← map_mul,← map_mul,← map_add]
    exact congrArg r (by rw [← hw];ring)
  obtain ⟨v,z,hv⟩ := hn a b h _ _ _ hw'
  change r a₁ = a • v + r x * z at hv
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply A R C] at hv
  change r a₁ = r (algebraMap A R a) * v + r x * z at hv
  have hP (y) (hy : y ∈ I) : r y ∈ P' := Ideal.mem_comap.mp (heP.symm ▸ hp hy)
  have hQ (y) (hy : y ∈ J) : r y ∈ Q' := Ideal.mem_comap.mp (heQ.symm ▸ hq hy)
  have h₀ : v ∈ P' := by
    apply (hP'.mem_or_mem (x:=r (algebraMap A R a)) (y:=v) _).resolve_left
    · exact fun ha ↦ haP (heP ▸ (Ideal.mem_comap.mpr ha : _ ∈ Ideal.comap r P'))
    · rw [eq_sub_iff_add_eq.mpr hv.symm]
      exact P'.sub_mem (hP _ (Ideal.pow_le_self (Nat.succ_ne_zero m) ha₁))
        (P'.mul_mem_right _ (hP _ hx.1))
  have h₁' : 1-v ∈ Q' := by
    apply (hQ'.mem_or_mem (x:=r (algebraMap A R a)) (y:=1-v) _).resolve_left
    · exact fun ha ↦ haQ (heQ ▸ (Ideal.mem_comap.mpr ha : _ ∈ Ideal.comap r Q'))
    · have eq : r (algebraMap A R a)*(1-v) = r a₂ + r x*z := by
        rw [mul_sub,mul_one,eq_sub_iff_add_eq.mpr hv.symm,← h₁,map_add]
        ring
      rw [eq]
      exact Q'.add_mem (hQ _ (Ideal.pow_le_self (Nat.succ_ne_zero m) ha₂))
        (Q'.mul_mem_right _ (hQ _ hx.2))
  have hz := (maximalIdeal C).add_mem (le_maximalIdeal hQ'.ne_top h₁')
    (le_maximalIdeal hP'.ne_top h₀)
  rw [sub_add_cancel] at hz
  exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal C).ne_top hz

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGAssociatedBound
section


/-! # A localized depth inequality for a regular sequence -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open FlatCut
open scoped nonZeroDivisors
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
    {I P Q : Ideal A} {x a b s : A} {n k m d : ℕ}


def AtDepth (I : Ideal A) (k : ℕ) : Prop :=
  ∀ P : Ideal A, ∀ [P.IsPrime], I ≤ P → ∀ n : ℕ,
    ((k+n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P) →
      RegularLength (Ideal.map (localMap P) I) n

theorem regular_depth (h : RegularLocal A) : AtDepth (⊥ : Ideal A) 0 := by
  intro P hP _ n hn
  obtain ⟨_,_,m,hd,y,hy⟩ := Syzygy.localization h P
  haveI := IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  rw [Nat.zero_add,hd,Nat.cast_le] at hn
  rw [Ideal.map_bot]
  exact (length_iff_depth.mpr (RegularAscent.depth hd hy)).shorten hn

theorem AtDepth.step (h : AtDepth I k) (hr : RegularMod I x) :
    AtDepth (aug I x) (k+1) := by
  intro P hP he n hn
  haveI := IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x).mpr
    (he in_aug)
  rw [aug,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  rw [show k+1+n=k+(n+1) by omega] at hn
  exact (h P (le_aug.trans he) _ hn).drop (regular_at_prime hr) hm

theorem AtDepth.bound [P.IsPrime] (h : AtDepth I k) (hh : RegularLocal A) (hp : P ∈ associated I) :
    ringKrullDim (Localization.AtPrime P) ≤ k := by
  obtain ⟨_,_,m,hd,y,hy⟩ := Syzygy.localization hh P
  rw [hd,Nat.cast_le]
  by_contra! hk
  exact associated_at_prime (n:=0) hp
    (h P (associated_le hp) 1 (by rw [hd,Nat.cast_le]; omega))

omit [IsNoetherianRing A] in
theorem regular_cancels (h : RegularMod I x) : Cancels I x :=
  fun _ ha ↦ h (mem_colon.mpr (by rwa [mul_comm]))

omit [IsNoetherianRing A] in
theorem regular_ne [IsDomain A] (h : x ≠ 0) : RegularMod ⊥ x := by
  intro t ht
  exact Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (mem_colon.mp ht))).resolve_right h)

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGParametersExist
section


/-! # Prime avoidance produces the two auxiliary parameters -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open FlatCut
open scoped nonZeroDivisors
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
    {I P Q : Ideal A} {x a b s : A} {n k m d : ℕ}

variable {J D : Ideal A}

omit [IsNoetherianRing A] in
theorem pick_in {S : Set (Ideal A)} (hs : S.Finite)
    (hp : ∀ P ∈ S, P.IsPrime ∧ ¬ D ≤ P) :
    ∃ y ∈ D, ∀ P ∈ S, y ∉ P := by
  by_contra he
  have hc : (D : Set A) ⊆ ⋃ U ∈ hs.toFinset, (U : Set A) := by
    intro y hy
    by_contra hu
    refine he ⟨y,hy,fun P h h' ↦ hu ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨P,hs.mem_toFinset.mpr h,h'⟩
  obtain ⟨Q,hQ,hq⟩ := (Ideal.subset_union_prime ⊥ ⊥
    (fun U hu _ _ ↦ (hp U (hs.mem_toFinset.mp hu)).1)).mp hc
  exact (hp Q (hs.mem_toFinset.mp hQ)).2 hq

def High (D : Ideal A) : Prop :=
  ∀ P : Ideal A, ∀ [P.IsPrime], ringKrullDim (Localization.AtPrime P) ≤ (2 : WithBot ℕ∞) →
    ¬ D ≤ P

theorem High.avoids (h : High D) (hh : RegularLocal A) (hi : AtDepth I k)
    (hk : k ≤ 2) (P : Ideal A) (hp : P ∈ associated I) : P.IsPrime ∧ ¬ D ≤ P := by
  haveI := hp.1
  exact ⟨hp.1,h P ((hi.bound hh hp).trans (by exact_mod_cast hk))⟩

theorem parameters [IsDomain A] [P.IsPrime] [Q.IsPrime]
    (hh : RegularLocal A) (hs : s ≠ 0) (h : High D) (hp : ¬ D ≤ P) (hq : ¬ D ≤ Q) :
    ∃ a b : A, Parameters s a b ∧ a ∈ D ∧ b ∈ D ∧ a ∉ P ∧ a ∉ Q := by
  let I := aug ⊥ s
  have hi : AtDepth I 1 := (regular_depth hh).step (regular_ne hs)
  have hf : (insert P (insert Q (associated I))).Finite :=
    ((associated_finite I).insert Q).insert P
  obtain ⟨a,ha,he⟩ := pick_in (D:=D) hf (by
    intro U hu
    rcases hu with rfl|hu
    · exact ⟨inferInstance,hp⟩
    rcases hu with rfl|hu
    · exact ⟨inferInstance,hq⟩
    exact h.avoids hh hi (by decide) U hu)
  have haP := he P (.inl rfl)
  have haQ := he Q (.inr (.inl rfl))
  have hn : a ≠ 0 := fun he ↦ haP (he ▸ zero_mem _)
  have hra : RegularMod I a :=
    regular_of_avoids (fun U hu ↦ he U (.inr (.inr hu)))
  let J := aug ⊥ a
  have hr : RegularMod J s := second_after_swap (regular_ne hs) hra
  have hj : AtDepth J 1 := (regular_depth hh).step (regular_ne hn)
  have hf' := (associated_finite J).union (associated_finite (aug J s))
  obtain ⟨b,hb,he'⟩ := pick_in (D:=D) hf' (by
    intro U hu
    rcases hu with hu|hu
    · exact h.avoids hh hj (by decide) U hu
    · exact h.avoids hh (hj.step hr) le_rfl U hu)
  have hrb : RegularMod J b := regular_of_avoids (fun U hu ↦ he' U (.inl hu))
  have hrb' : RegularMod (aug J s) b := regular_of_avoids (fun U hu ↦ he' U (.inr hu))
  have hr' := second_after_swap hr hrb'
  have heJ : J = Ideal.span {a} := by simp [J,aug]
  rw [heJ] at hr hrb hr'
  rw [aug,← Ideal.span_insert] at hr'
  exact ⟨a,b,⟨hn,regular_cancels hrb,regular_cancels hr,regular_cancels hr'⟩,
    ha,hb,haP,haQ⟩

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGAssociatedChain
section


/-! # Every regular sequence bounds below the dimension above each associated prime -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open FlatCut
open scoped nonZeroDivisors
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {I P Q : Ideal A} {x a b s : A} {n k m d : ℕ}


def killed (P I : Ideal A) : Ideal A := ⨅ a ∈ P, colon I a

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem killed_iff : x ∈ killed P I ↔ P ≤ colon I x := by
  simp only [killed,Submodule.mem_iInf,mem_colon]
  exact ⟨fun h y hy ↦ mem_colon.mpr (by rw [mul_comm];exact h y hy),
    fun y t ht ↦ by rw [mul_comm];exact mem_colon.mp (y ht)⟩

theorem associated_up (hp : P ∈ associated I) (hx : RegularMod I x)
    (hm : x ∈ maximalIdeal A) : ∃ Q ∈ associated (aug I x), P < Q := by
  have hs : ¬ killed P I ≤ aug I x := by
    intro he
    have hg : killed P I ≤ I := by
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (maximalIdeal_le_jacobson (⊥ : Ideal A))
      intro t ht
      obtain ⟨r,hr⟩ := mem_aug.mp (he ht)
      have hd : r ∈ killed P I := by
        apply killed_iff.mpr
        intro b hb
        refine mem_colon.mpr (hx (mem_colon.mpr ?_))
        convert I.sub_mem (mem_colon.mp (killed_iff.mp ht hb)) (I.mul_mem_left b hr) using 1
        ring
      exact Submodule.mem_sup.mpr ⟨_,hr,_,Submodule.smul_mem_smul hm hd,sub_add_cancel _ _⟩
    obtain ⟨_,t,ht,he'⟩ := hp
    exact ht (hg (killed_iff.mpr (ge_of_eq he')))
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hs
  obtain ⟨Q,hQ,hq⟩ := associated_of_not_mem ht'
  refine ⟨Q,hQ,lt_of_le_of_ne ?_ ?_⟩
  · intro r hr
    exact hq (mem_colon.mpr (le_aug (mem_colon.mp (killed_iff.mp ht hr))))
  · exact fun he ↦ avoids_associated hx hp (he.symm ▸ associated_le hQ in_aug)

theorem above_associated (h : RegularLength I n) (hp : P ∈ associated I) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) := by
  induction n generalizing I P with
  | zero =>
    haveI := hp.1
    rw [Nat.cast_zero]
    exact ringKrullDim_nonneg_of_nontrivial
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := h
    obtain ⟨Q,hQ,hq⟩ := associated_up hp ha h.closed
    haveI := hp.1
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (hq.2)
    have hr := ringKrullDim_succ_le_of_surjective _ (Ideal.Quotient.factor_surjective hq.le)
      (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk P x ≠ 0 from
        mt Ideal.Quotient.eq_zero_iff_mem.mp hx')) (by
          rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem];exact hx)
    rw [Nat.cast_succ]
    exact (add_le_add (ih h hQ) (le_refl _)).trans hr

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGDepthFormula
section


/-! # The dimension formula for a local Cohen–Macaulay ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open FlatCut
open scoped nonZeroDivisors
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {I P Q : Ideal A} {x a b s : A} {n k m d : ℕ}


omit [IsLocalRing A] [IsNoetherianRing A] in
theorem localized_decrease [P.IsPrime] (hr : RegularMod I x) :
    ringKrullDim (Localization.AtPrime P ⧸ Ideal.map (localMap P) (aug I x)) + 1 ≤
      ringKrullDim (Localization.AtPrime P ⧸ Ideal.map (localMap P) I) := by
  have hl := Ideal.map_mono (f:=localMap P) (le_aug (I:=I) (a:=x))
  refine ringKrullDim_succ_le_of_surjective _ (Ideal.Quotient.factor_surjective hl)
    (nonzerodivisor (regular_at_prime hr)) ?_
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ in_aug

theorem depth_bound [P.IsPrime] (h : RegularLength I n) (hi : I ≤ P) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) +
      ringKrullDim (Localization.AtPrime P ⧸ Ideal.map (localMap P) I) := by
  induction n generalizing I with
  | zero =>
    have hi' : Ideal.map (localMap P) I ≠ ⊤ :=
      (IsLocalization.map_algebraMap_ne_top_iff_disjoint P.primeCompl
        (Localization.AtPrime P) I).mpr (Set.disjoint_left.mpr (fun _ ht he ↦ ht (hi he)))
    haveI := Ideal.Quotient.nontrivial hi'
    rw [Nat.cast_zero]
    exact add_nonneg ringKrullDim_nonneg_of_nontrivial ringKrullDim_nonneg_of_nontrivial
  | succ n ih =>
    by_cases he : ∃ Q ∈ associated I, P ≤ Q
    · obtain ⟨Q,hQ,hq⟩ := he
      have hi' : Ideal.map (localMap P) I ≠ ⊤ :=
        (IsLocalization.map_algebraMap_ne_top_iff_disjoint P.primeCompl
          (Localization.AtPrime P) I).mpr (Set.disjoint_left.mpr (fun _ ht he ↦ ht (hi he)))
      haveI := Ideal.Quotient.nontrivial hi'
      exact (above_associated h hQ).trans ((ringKrullDim_le_of_surjective _
        (Ideal.Quotient.factor_surjective hq)).trans (le_add_of_nonneg_right
          ringKrullDim_nonneg_of_nontrivial))
    obtain ⟨x,hx,hx'⟩ := pick_in (D:=P) (associated_finite I)
      (fun U hu ↦ ⟨hu.1,fun hr ↦ he ⟨U,hu,hr⟩⟩)
    have hr : RegularMod I x := regular_of_avoids hx'
    have hm := le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hx
    have hi' : aug I x ≤ P := sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    have hu := ih (h.drop hr hm) hi'
    rw [Nat.cast_succ]
    exact (add_le_add hu le_rfl).trans (by
      rw [add_assoc]
      exact add_le_add le_rfl (localized_decrease hr))

theorem cm_formula [P.IsPrime] (h : Deep A d) (hd : ringKrullDim A = d) :
    ringKrullDim A = ringKrullDim (Localization.AtPrime P) + ringKrullDim (A ⧸ P) := by
  have hu := depth_bound (length_iff_depth.mpr h) (P:=P) bot_le
  refine le_antisymm ?_ (_root_.BUFM.Geometry.Parameters.interval P)
  rw [hd,add_comm]
  exact hu.trans (add_le_add le_rfl (ringKrullDim_le_of_surjective _
    (Ideal.Quotient.mk_surjective (I:=Ideal.map (localMap P) ⊥))))

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem reg_formula [P.IsPrime] (h : RegularLocal A) :
    ringKrullDim A = ringKrullDim (Localization.AtPrime P) + ringKrullDim (A ⧸ P) := by
  obtain ⟨_,_,d,hd,y,hy⟩ := h
  exact cm_formula (RegularAscent.depth hd hy) hd

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGMinpolyPrime
section


/-! # The nonzero locus of an integral element over a smaller prime -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Polynomial
variable {A R : Type u} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
  [Algebra A R] [Algebra.IsIntegral A R] {p : Ideal A} [p.IsPrime] {Q : Ideal R} [Q.IsPrime]
  {x : R}


abbrev residueInclusion (p : Ideal A) [p.IsPrime] :
    A →+* FractionRing (A ⧸ p) :=
  (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)

omit [IsDomain A] in
theorem residueInclusion_zero {a : A} : residueInclusion p a = 0 ↔ a ∈ p := by
  rw [residueInclusion,RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]

omit [IsDomain A] [IsDomain R] in
theorem minpoly_not_dvd (hp : p ≤ Q.comap (algebraMap A R)) (hx : x ∉ Q) (n : ℕ) :
    ¬ (minpoly A x).map (residueInclusion p) ∣ X^n := by
  intro hd
  obtain ⟨m,_,he⟩ := (dvd_prime_pow prime_X n).mp hd
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R:=A) x)).map (residueInclusion p)
  have he' := eq_of_monic_of_associated hm (monic_X_pow m) he
  have hq : (minpoly A x).map (Ideal.Quotient.mk p) = X^m := by
    apply Polynomial.map_injective _ (IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p)))
    rw [Polynomial.map_map,Polynomial.map_pow,Polynomial.map_X]
    exact he'
  let q := Ideal.Quotient.mk Q
  let f := q.comp (algebraMap A R)
  have hg : ∀ a ∈ p, f a = 0 := fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hp ha)
  have hq' : (minpoly A x).map f = X^m := by
    rw [← Ideal.Quotient.lift_comp_mk p f hg,← Polynomial.map_map,hq,
      Polynomial.map_pow,Polynomial.map_X]
  have hzero := congrArg (Polynomial.eval (q x)) hq'
  rw [show f = q.comp (algebraMap A R) from rfl,← Polynomial.map_map,Polynomial.eval_map q,
    Polynomial.eval₂_at_apply,Polynomial.eval_map,← Polynomial.aeval_def,minpoly.aeval,map_zero,
    Polynomial.eval_pow,Polynomial.eval_X] at hzero
  exact pow_ne_zero m (show q x ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.mp hx) hzero.symm

omit [IsDomain A] [IsDomain R] in
theorem exists_poly_prime (hp : p ≤ Q.comap (algebraMap A R)) (hx : x ∉ Q) :
    ∃ U : Ideal A[X], U.IsPrime ∧ minpoly A x ∈ U ∧ X ∉ U ∧ Ideal.comap C U = p := by
  let K := FractionRing (A ⧸ p)
  let g := residueInclusion p
  let f := Polynomial.mapRingHom g
  let J : Ideal K[X] := Ideal.span {f (minpoly A x)}
  have hu : Disjoint (J : Set K[X]) (↑(Submonoid.powers (X : K[X])) : Set K[X]) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨n,rfl⟩ := hy'
    exact minpoly_not_dvd hp hx n (Ideal.mem_span_singleton.mp hy)
  obtain ⟨V,hV,hj,hv⟩ := J.exists_le_prime_disjoint (Submonoid.powers X) hu
  refine ⟨V.comap f,inferInstance,hj (Ideal.subset_span (Set.mem_singleton _)),?_,?_⟩
  · change Polynomial.map g X ∉ V
    rw [Polynomial.map_X]
    exact fun hx ↦ Set.disjoint_left.mp hv hx ⟨1,pow_one _⟩
  · ext a
    change Polynomial.map g (C a) ∈ V ↔ a ∈ p
    rw [Polynomial.map_C,← residueInclusion_zero (p:=p)]
    constructor
    · intro ha
      by_contra h
      exact hV.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
        ((isUnit_iff_ne_zero.mpr h).map C))
    · intro ha
      rw [show g a = 0 from ha,map_zero]
      exact zero_mem _

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGGoingDown
section


/-! # Going down for integral domain extensions with normal base -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Polynomial
variable {A R : Type u} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
  [Algebra A R] [Algebra.IsIntegral A R] {p : Ideal A} [p.IsPrime] {Q : Ideal R} [Q.IsPrime]
  {x : R}

variable [NoZeroSMulDivisors A R] [IsIntegrallyClosed A]

theorem exists_avoiding (hp : p ≤ Q.comap (algebraMap A R)) (hx : x ∉ Q) :
    ∃ U : Ideal R, U.IsPrime ∧ x ∉ U ∧ U.comap (algebraMap A R) = p := by
  obtain ⟨V,hV,hf,hn,hv⟩ := exists_poly_prime hp hx
  let φ : A[X] →+* R := (aeval x).toRingHom
  letI := φ.toAlgebra
  have hg : algebraMap A R = φ.comp C := by
    ext a
    exact (aeval_C x a).symm
  haveI : IsScalarTower A A[X] R := IsScalarTower.of_algebraMap_eq' hg
  haveI : Algebra.IsIntegral A[X] R := Algebra.IsIntegral.tower_top A
  have hi : Ideal.comap (algebraMap A[X] R) ⊥ ≤ V := by
    intro y hy
    have h : minpoly A x ∣ y := minpoly.isIntegrallyClosed_dvd
      (Algebra.IsIntegral.isIntegral x) (Ideal.mem_bot.mp (Ideal.mem_comap.mp hy))
    exact V.mem_of_dvd h hf
  obtain ⟨U,_,hU,hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral V (⊥ : Ideal R) hi
  change U.comap φ = V at hu
  refine ⟨U,hU,?_,?_⟩
  · rw [← hu,Ideal.mem_comap] at hn
    exact fun he ↦ hn ((show φ X = x from aeval_X x).symm ▸ he)
  · rw [hg]
    change (U.comap φ).comap C = p
    rw [hu,hv]

theorem go_down (hp : p ≤ Q.comap (algebraMap A R)) :
    ∃ U : Ideal R, U.IsPrime ∧ U ≤ Q ∧ U.comap (algebraMap A R) = p := by
  let f := algebraMap A R
  let S := Q.primeCompl ⊔ p.primeCompl.map f
  have hd : Disjoint (p.map f : Set R) (S : Set R) := by
    apply Set.disjoint_left.mpr
    intro y hy hs
    obtain ⟨x,hx,_,⟨a,ha,rfl⟩,rfl⟩ := Submonoid.mem_sup.mp hs
    obtain ⟨V,hV,hn,hv⟩ := exists_avoiding hp (show x ∉ Q from hx)
    have hle : p.map f ≤ V := Ideal.map_le_iff_le_comap.mpr (le_of_eq hv.symm)
    have ht : a ∈ V.comap f := (hV.mem_or_mem (hle hy)).resolve_left hn
    exact ha (hv ▸ (show a ∈ V.comap (algebraMap A R) from ht))
  obtain ⟨U,hU,hle,hu⟩ := (p.map f).exists_le_prime_disjoint S hd
  refine ⟨U,hU,?_,le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hle)⟩
  · intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hu hx (show x ∈ S from (show Q.primeCompl ≤ S from le_sup_left) hn)
  · intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hu (Ideal.mem_comap.mp ha)
      ((show p.primeCompl.map f ≤ S from le_sup_right) ⟨a,hn,rfl⟩)

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGDomainFormula
section



/-! # The dimension formula for a complete domain with finite residue field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Polynomial
variable {A R : Type u} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
  [Algebra A R] [Algebra.IsIntegral A R] {p : Ideal A} [p.IsPrime] {Q : Ideal R} [Q.IsPrime]
  {x : R}

open BUFM.Incidence.Completion.Dim
open _root_.BUFM.Geometry.Parameters

omit [IsDomain A] [IsDomain R] [p.IsPrime] [Q.IsPrime] in
theorem quotient_dim (hq : Q.comap (algebraMap A R) = p) :
    ringKrullDim (R ⧸ Q) = ringKrullDim (A ⧸ p) := by
  haveI : Q.LiesOver p := ⟨hq.symm⟩
  exact BUFM.integral_dimension (FaithfulSMul.algebraMap_injective _ _)

theorem normal_down [NoZeroSMulDivisors A R] [IsIntegrallyClosed A] :
    RelativeDown (RingHom.id A) (algebraMap A R) := by
  intro x y he z hz
  change x.asIdeal = y.asIdeal.comap (algebraMap A R) at he
  have hl : z.asIdeal ≤ y.asIdeal.comap (algebraMap A R) := (show z.asIdeal ≤ x.asIdeal from hz.le).trans (le_of_eq he)
  obtain ⟨t,ht,ht',he'⟩ := go_down hl
  refine ⟨⟨t,ht⟩,?_,he'.symm⟩
  apply (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
  exact lt_of_le_of_ne ht' (fun heq ↦ hz.ne (PrimeSpectrum.ext (by
    change t = y.asIdeal at heq
    rw [← he',heq,he])))

theorem contraction_bound [IsNoetherianRing R] [NoZeroSMulDivisors A R]
    [IsIntegrallyClosed A] (hq : Q.comap (algebraMap A R) = p) :
    ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Localization.AtPrime Q) := by
  haveI := IsLocalization.isNoetherianRing Q.primeCompl (Localization.AtPrime Q) inferInstance
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=Localization.AtPrime Q)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,Ideal.height_eq_primeHeight,
    IsLocalization.AtPrime.ringKrullDim_eq_height Q,Ideal.height_eq_primeHeight,
    WithBot.coe_le_coe]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,Ideal.height_eq_primeHeight] at hd
  have h : Q.primeHeight = d := by exact_mod_cast hd
  rw [h]
  exact (normal_down (A:=A) (R:=R)).bound d ⟨p,inferInstance⟩ ⟨Q,inferInstance⟩ hq.symm h.le

theorem domain_formula [IsNoetherianRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] :
    ringKrullDim R = ringKrullDim (Localization.AtPrime Q) + ringKrullDim (R ⧸ Q) := by
  obtain ⟨A,_,_,_,_,_,_,f,hr,hi,hf⟩ := SeriesFibres.has_base (R:=R)
  letI := f.toAlgebra
  haveI : Module.Finite A R := hf
  haveI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hi
  haveI := (RegularAscent.normal hr).2.2
  let p := Q.comap f
  refine le_antisymm ?_ (interval Q)
  rw [BUFM.integral_dimension (S:=A) hi,reg_formula (P:=p) hr,
    quotient_dim (Q:=Q) (p:=p) rfl]
  exact add_le_add (contraction_bound (p:=p) (Q:=Q) rfl) le_rfl

end BUFM.Geometry.PrincipalConnected
end

end
