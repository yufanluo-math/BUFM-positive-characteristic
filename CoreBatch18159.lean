import CoreBatch16135
import CoreBatch10466
import CoreBatch16116
import CoreBatch10337
import CoreBatch10112
import CoreBatch10714
import PencilMirrorDigits
import CoreBatch10475
import CoreBatch16112
import CoreBatch00753
import CoreBatch10462
import CoreBatch16133


-- PencilBetti
section


/-! Betti comparison in the basis indexed by all primitive Fermat characters. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open BUFM.Singular.Central.Fourier
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open BUFM.Dwork.Fermat
open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open ProjectiveBetti
open scoped TensorProduct
open Matrix Module Finset

open BUFM.PositiveBG.SinglePlace.Middle

variable {N J V : Type u} [Field N] [Fintype J] {m : ℕ} [NeZero m] {ζ : N}
    [AddCommGroup V] [Module Cplx.{u} V] (Y : Lattice N J m)

theorem betti_coordinates (hz : IsPrimitiveRoot ζ m) :
    ∃ T : (Characters J m → Cplx.{u}) ≃ₗ[Cplx.{u}] (Y.W → Cplx.{u}),
      ∀ z v,
      T (fun t ↦ Diamond.value (label (std.symm.toRingHom.comp Y.j) t.val) z * v t) =
      linear (bettiAt Cplx.{u} (pull Y.action)) z (T v) := by
  let j : N →+* Cplx.{u} := std.symm.toRingHom.comp Y.j
  have hr := (dimensions.iff Y.action j (anchor_primitive hz)).mp Y.ranks
  have hd := label_bijective (α:=J) j (anchor_primitive hz)
  have hm := hr.multiplicities hd Characters.val all_survivors
  obtain ⟨U,L,hU,hL,ha⟩ := hm.matrices (hd.injective.comp (fun _ _ h ↦ Characters.ext h))
  have eU : toLin' U ∘ₗ toLin' L = LinearMap.id := by
    rw [←toLin'_mul,hU,toLin'_one]
  have eL : toLin' L ∘ₗ toLin' U = LinearMap.id := by
    rw [←toLin'_mul,hL,toLin'_one]
  refine ⟨LinearEquiv.ofLinear (toLin' U) (toLin' L) eU eL,?_⟩
  intro z v
  let f := fun t : Characters J m ↦ Diamond.value (label j t.val) z
  change U *ᵥ (fun t ↦ f t * v t) = bettiAt Cplx.{u} (pull Y.action) z *ᵥ (U *ᵥ v)
  rw [Matrix.mulVec_mulVec,ha,←Matrix.mulVec_mulVec]
  exact congrArg (fun x ↦ U *ᵥ x) (funext fun t ↦ (Matrix.mulVec_diagonal f v t).symm)

theorem betti_of_diagonal (hz : IsPrimitiveRoot ζ m)
    (r : (J → rootsOfUnity m N) →* Module.End Cplx.{u} V)
    (U : V ≃ₗ[Cplx.{u}] (Characters J m → Cplx.{u}))
    (hr : ∀ z v t, U (r z v) t =
        Diamond.value (label (std.symm.toRingHom.comp Y.j) t.val) z * U v t) :
    ∃ T : V ≃ₗ[Cplx.{u}] (Y.W → Cplx.{u}),
      ∀ z v, T (r z v) = linear (bettiAt Cplx.{u} (pull Y.action)) z (T v) := by
  obtain ⟨B,hB⟩ := betti_coordinates Y hz
  refine ⟨U.trans B,?_⟩
  intro z v
  simp only [LinearEquiv.trans_apply]
  rw [←hB]
  exact congrArg B (funext (hr z v))

end BUFM.PoleProof
end


end


-- PencilFermatMultiplier
section



/-! Reduction of the multipliers of a Fermat lattice to the fixed-locus counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open ProjectiveBetti
namespace Fermat
variable {J K E F : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] {ζ : K} {p a : ℕ} [Fact p.Prime]
    (Y : Lattice K J m) (hz : IsPrimitiveRoot ζ m)

include hz

theorem reduced_unit (J : Type u) [Fintype J] (hp : ¬ p ∣ m) (a : ℕ) :
    IsUnit (Fintype.card (J → rootsOfUnity m K) : ZMod (p^a)) := by
  rw [Fintype.card_fun,(anchor_primitive hz).card_rootsOfUnity',Nat.cast_pow]
  apply IsUnit.pow
  exact (ZMod.isUnit_iff_coprime m (p^a)).mpr
    ((((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hp).symm.pow_right a)

theorem table :
    Nonempty (Fourier.Table (Fourier.act Cplx.{u} (pull Y.action))
      (fun t : Characters J m ↦ Diamond.value (label (std.symm.toRingHom.comp Y.j) t.val))) := by
  let j : K →+* Cplx.{u} := std.symm.toRingHom.comp Y.j
  have hr := (dimensions.iff Y.action j (anchor_primitive hz)).mp Y.ranks
  have hd := label_bijective (α:=J) j (anchor_primitive hz)
  have hm := hr.multiplicities hd Characters.val all_survivors
  have hi := hd.injective.comp (show Injective (Characters.val (α:=J) (m:=m))
      from fun _ _ h ↦ Characters.ext h)
  obtain ⟨U,L,hU,hL,ha⟩ := hm.matrices hi
  refine ⟨⟨U,L,hU,hL,ha,?_⟩⟩
  intro s t h
  exact hi (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun h g))

theorem at_infinity (hp : ¬ p ∣ m)
    {C : Matrix Y.W Y.W (ZMod (p^a))} (hC : C * C = 1)
    (hc : ∀ g, C * Fourier.act (ZMod (p^a)) (pull Y.action) g =
      Fourier.act (ZMod (p^a)) (pull Y.action) g⁻¹ * C) :
    Cᵀ * (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val * C =
      -(Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val := by
  obtain ⟨B⟩ := table Y hz
  exact Fourier.anti_mod B Y.Q.val (fun g ↦ Y.cup (project J m K g)) Y.skew
    (reduced_unit hz J hp a) hC hc

theorem at_split [IsAlgClosed E] (hp : ¬ p ∣ m)
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (ρ : rootsOfUnity m K ≃* rootsOfUnity m E) (b : ℤ)
    {X : Matrix Y.W Y.W (ZMod (p^a))}
    (hc : ∀ g, Commute X (Fourier.act (ZMod (p^a)) (pull Y.action) g))
    (ht : ∀ g, (X * Fourier.act (ZMod (p^a)) (pull Y.action) g).trace =
      (twisted (Fintype.card F) (change J ρ) b g : ZMod (p^a))) :
    Xᵀ * (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val * X =
      ((Fintype.card F:ZMod (p^a))^(m-2)) • (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val := by
  obtain ⟨B⟩ := table Y hz
  rw [←Nat.cast_pow]
  refine Fourier.similitude_mod B Y.Q.val (fun g ↦ Y.cup (project J m K g))
    (reduced_unit hz J hp a) (fun g ↦ by rw [←map_mul,mul_inv_cancel,map_one])
    _ _ ?_ hc ht
  exact fun i j h ↦ product_label _ _ ho hm hj f d (s:=i) (t:=j) h b

end Fermat
end BUFM.PoleProof
end


end


-- PencilWordMultiplier
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine.SeparateLevels Meridians.ComplexPoints
open Hypersurface GoodPencil Geometric
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open Dwork.Fermat Dwork.Matching PositiveBG.SinglePlace.Middle

namespace Fermat
variable {J K E F G : Type u} [Fintype J] [DecidableEq J] [Field K] [Field E] [Field F]
    {m : ℕ} [NeZero m] {p a : ℕ} [Fact p.Prime] {ζ : K}
    (Y : Lattice K J m) (hz : IsPrimitiveRoot ζ m)
include hz

theorem of_fixed_word [Finite F] [IsAlgClosed E] (hp : ¬ p ∣ m)
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (f : F →+* E) (hE : (m:E) ≠ 0) (d : m ∣ Nat.card F - 1)
    (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    {X : Matrix Y.W Y.W (ZMod (p^a))}
    (hc : ∀ g, Commute X (Fourier.act (ZMod (p^a)) (pull Y.action) g))
    {w : G → Twist J E} {A : G → Matrix Y.W Y.W ℤ}
    (hn : Geometric.normalized true w)
    (ht : FixedWord.formula p a m (Nat.card F) 0 w X A)
    (he : ∀ g, ∃ t, A t = pull Y.action g ∧ w t = Hypersurface.diagonal (change J ρ g)) :
    Xᵀ * (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val * X =
      ((Nat.card F:ZMod (p^a))^(m-2)) • (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val := by
  have hx : (0:E)^m ≠ 1 := by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one
  have hs := jacobian hj hE hx
  have hod : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at d ⊢
  apply at_split Y hz hp ho hm hj f d ρ (∑ j ∈ range (m-2+1), (Nat.card F:ℤ)^j) hc
  intro g
  obtain ⟨t,ha,hw⟩ := he g
  have hP := Twist.diagonal_projective (m:=m) f (0:F)
    (show 0 < 1 by decide) (change J ρ g) (.inl (map_zero _))
  rw [map_zero,←hw] at hP
  have H := (ht.counts hod).test.one hj hs hn t hP
  let eq := Equiv.ofBijective _ ((w t).bijective (m:=m) (q:=Nat.card F) (x:=0))
  rw [ha,Nat.card_congr eq,hw,origin_points] at H
  rw [←Nat.card_eq_fintype_card]
  exact H


attribute [local instance] PositiveBG.CharacterPair.atResidue

theorem of_matching_roots [NumberField K] (hp : ¬ p ∣ m)
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (v : Place K) [v.val.IsMaximal] (hv : v ∉ atPrime K m)
    {X : Matrix Y.W Y.W (ZMod (p^a))}
    (hc : ∀ g, Commute X (Fourier.act (ZMod (p^a)) (pull Y.action) g))
    (ht : FixedWord.formula p a m (Primes.norm v) (0:AlgebraicClosure (residueAt v))
      (Hypersurface.diagonal (m:=m) (I:=J)) X (fun g ↦ pull Y.action
        (matchRoots (Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ g))) :
    Xᵀ * (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val * X =
      ((Primes.norm v:ZMod (p^a))^(m-2)) • (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val := by
  let f := algebraMap (residueAt v) (AlgebraicClosure (residueAt v))
  let r := matchRoots (Orientation.tag_primitive hz hv) (anchor_primitive hz)
  haveI := res_finite v
  apply of_fixed_word Y hz hp ho hm hj f (degree_nonzero f hv)
    (PositiveBG.congruent hz v hv) r.symm hc (fun _ _ ↦ rfl) ht
  exact fun g ↦ ⟨r.symm ∘ g,congrArg (pull Y.action) (funext fun i ↦ r.apply_symm_apply (g i)),rfl⟩

end Fermat
end BUFM.PoleProof
end


end


-- PencilFrob
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open ProjectiveBetti
namespace Fermat
variable {J K E F : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] {ζ : K} {p a : ℕ} [Fact p.Prime]
    (Y : Lattice K J m) (hz : IsPrimitiveRoot ζ m)

variable {R S : Type*} [CommRing R] [CommRing S]
  (hG : IsUnit (Fintype.card (J → rootsOfUnity m K):R))
  (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)

/-- Explicit Fermat endomorphism at a split prime on the full Betti lattice. -/
def fermatEnd (q : ℕ) : Matrix Y.W Y.W R :=
  Fourier.reconstruct hG (pull Y.action) (fun g ↦ middle q (change J ρ g))

theorem fermatEnd_map (hG' : IsUnit (Fintype.card (J → rootsOfUnity m K):S))
    (φ : R →+* S) (q : ℕ) :
    φ.mapMatrix (fermatEnd Y hG ρ q) = fermatEnd Y hG' ρ q :=
  Fourier.map_reconstruct hG hG' φ _ _

theorem fermatEnd_commutes (q : ℕ) (g : J → rootsOfUnity m K) :
    Commute (fermatEnd Y hG ρ q) (Fourier.act R (pull Y.action) g) :=
  Fourier.commutes hG _ (fun x y ↦ by
    show _ * _ = _ * _
    rw [←map_mul,←map_mul,mul_comm]) g

include hz

theorem fermatEnd_unique (q : ℕ) {X : Matrix Y.W Y.W R}
    (hc : ∀ g, Commute X (Fourier.act R (pull Y.action) g))
    (ht : ∀ g, (X * Fourier.act R (pull Y.action) g).trace =
      (middle q (change J ρ g):R)) : fermatEnd Y hG ρ q = X := by
  obtain ⟨B⟩ := table Y hz
  exact Fourier.reconstruct_eq B hG (fun g ↦ by rw [←map_mul,mul_inv_cancel,map_one]) _ hc ht

variable [IsAlgClosed E] (hm : 2 ≤ m) (hj : Fintype.card J = m)
  (f : F →+* E) (d : m ∣ Fintype.card F - 1)
include hm hj f d

theorem fermatEnd_trace (g : J → rootsOfUnity m K) :
    (fermatEnd Y hG ρ (Fintype.card F) * Fourier.act R (pull Y.action) g).trace =
      (middle (Fintype.card F) (change J ρ g):R) := by
  obtain ⟨B⟩ := table Y hz
  let j : K →+* Cplx.{u} := std.symm.toRingHom.comp Y.j
  let c := fun t : J → ZMod m ↦ Diamond.value (label j t)
  have hc : Injective c := fun _ _ h ↦ label_injective j (anchor_primitive hz)
    (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun h g))
  have hd : Fintype.card (J → ZMod m) = Fintype.card (J → rootsOfUnity m K) := by
    rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,(anchor_primitive hz).card_rootsOfUnity']
  exact Fourier.reconstruct_trace hG Characters.val
    (fun _ _ h ↦ Characters.ext h) B hc hd _
    (fun s hs ↦ off_label f d j ρ hm hj (mt (all_survivors s).mp hs)) g

theorem fermatEnd_sim (ho : Odd m) :
    (fermatEnd Y hG ρ (Fintype.card F))ᵀ * (Int.castRingHom R).mapMatrix Y.Q.val *
      fermatEnd Y hG ρ (Fintype.card F) =
        ((Fintype.card F:R)^(m-2)) • (Int.castRingHom R).mapMatrix Y.Q.val := by
  obtain ⟨B⟩ := table Y hz
  rw [←Nat.cast_pow]
  refine Fourier.reconstruct_sim hG B Y.Q.val (fun g ↦ Y.cup (project J m K g)) _ _ ?_
  exact fun i j h ↦ product_label _ _ ho hm hj f d (s:=i) (t:=j) h (ambient m (Fintype.card F))

theorem fermatEnd_isUnit (ho : Odd m) (hq : IsUnit (Fintype.card F:R)) :
    IsUnit (fermatEnd Y hG ρ (Fintype.card F)) :=
  Fourier.isUnit_of_sim (hq.pow _) (Y.Q.isUnit.map (Int.castRingHom R).mapMatrix)
    (fermatEnd_sim Y hz hG ρ hm hj f d ho)

end Fermat
end BUFM.PoleProof
end


end


-- PencilJacobiFourier
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
variable {J K E F L : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] [Field L]
    {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] →+* L} (e : F ≃+* ZMod p)
    (j : K →+* L) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
/-- The split Fermat scalar, computed entirely by projective equalizer counts. -/
def scalar (q : ℕ) (s : Characters J m) : L :=
  Fourier.coeff (fun g ↦ (middle q (change J ρ g) : L)) (Diamond.value (label j s.val))
    / Fintype.card (J → rootsOfUnity m K)

include e
theorem split_slope [IsAlgClosed E] [IsAlgClosed L] [CharZero L]
    (hf : Injective f) (r : F →+* E) (d : m ∣ Fintype.card F - 1)
    (ho : Odd m) (hm : 1 < m) (hj : Fintype.card J = m) :
    ∃ u : (ZMod m)ˣ, ∀ (s : Characters J m) (k : ℕ),
      (∑ i, (u.val * s.val i).val) = m*(k+1) →
      ∃ z : ℤ_[p]ˣ, scalar j ρ p s = (p:L)^k * f z.val := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (hj.symm ▸ NeZero.pos m)
  obtain ⟨ψ,hψ⟩ := exists_primitive F L
  have hβ := faithful j ρ
  obtain ⟨u,hu⟩ := rotate e r d hf hβ
  have hp : Fintype.card F = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  refine ⟨u⁻¹,?_⟩
  intro s k hs
  obtain ⟨z,hz⟩ := hu.weight (orbit_distinct r d hβ) (hp ▸ d) hm ho hψ s.prop.1 hs
  have H := gauss_coeff r d _ hβ s.prop.1 s.prop.2 hψ (kappa_value j ρ s.val) (ambient m p)
  rw [hp,hj,ho.neg_one_pow, hz] at H
  change (p:L) * Fourier.coeff (fun g ↦ (middle p (change J ρ g) : L))
    (Diamond.value (label j s.val)) = _ at H
  have hc : (Fintype.card (J → rootsOfUnity m K) : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hp' : (p:L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨z,?_⟩
  rw [scalar,div_eq_iff hc]
  apply mul_left_cancel₀ hp'
  rw [H]
  ring


end Jacobi
end BUFM.PoleProof
end


end


-- PencilMirrorSlope
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace MirrorArithmetic
variable {J K E F L : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] [Field L]
    {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] →+* L} (e : F ≃+* ZMod p)
    (j : K →+* L) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
open BUFM.PositiveBG BUFM.PositiveBG.RealCohomology.IntegralPencil
variable {n : ℕ}
def markedTuple (ho : Odd m) (he : Even n) (hd : n+2 < m)
    (a : J ≃ Fin m) (i : Fin n) : Characters J m where
  val l := RealLabels.exponents n (a l) + RealLabels.shift m i
  prop := ⟨fun _ ↦ survives ho he hd _ _, (Equiv.sum_comp a (fun l ↦
    RealLabels.exponents n l + RealLabels.shift m i)).trans (RealLabels.total _ _)⟩

include e in
theorem spectrum [IsAlgClosed E] [IsAlgClosed L] [CharZero L]
    (hf : Injective f) (r : F →+* E) (d : m ∣ Fintype.card F - 1)
    (ho : Odd m) (he : Even n) (hd : n+2 < m) (a : J ≃ Fin m) :
    ∃ c : Equiv.Perm (Fin n), ∀ i, ∃ z : ℤ_[p]ˣ,
      Jacobi.scalar j ρ p (markedTuple ho he hd a i) =
        (p:L)^(Mirror.width m n + (c i).val) * f z.val := by
  obtain ⟨u,hu⟩ := Jacobi.split_slope (J:=J) e j ρ hf r d ho (by omega)
    ((Fintype.card_congr a).trans (Fintype.card_fin m))
  obtain ⟨c,hc⟩ := sequence ho he hd u
  refine ⟨c,fun i ↦ hu _ _ ?_⟩
  rw [← hc i]
  exact Fintype.sum_equiv a _ _ (fun _ ↦ rfl)

include e in
theorem rational_spectrum [IsAlgClosed E] [IsAlgClosed L] [CharZero L]
    (b : ℚ_[p] →+* L) (r : F →+* E) (d : m ∣ Fintype.card F - 1)
    (ho : Odd m) (he : Even n) (hd : n+2 < m) (a : J ≃ Fin m) :
    ∃ (c : Equiv.Perm (Fin n)) (z : Fin n → ℤ_[p]ˣ), ∀ i,
      Jacobi.scalar j ρ p (markedTuple ho he hd a (c i)) =
        b (algebraMap ℤ_[p] ℚ_[p] (z i).val * (p:ℚ_[p])^(Mirror.width m n + i.val)) := by
  let g := b.comp (algebraMap ℤ_[p] ℚ_[p])
  have hg : Injective g := b.injective.comp (IsFractionRing.injective _ _)
  obtain ⟨c,hc⟩ := spectrum e j ρ hg r d ho he hd a
  choose z hz using hc
  refine ⟨c.symm,z ∘ c.symm,fun i ↦ ?_⟩
  rw [hz,c.apply_symm_apply,_root_.map_mul,_root_.map_pow,_root_.map_natCast,mul_comm]
  rfl


end MirrorArithmetic
end BUFM.PoleProof
end


end


-- PencilSpectrumLine
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Finset
namespace Fourier
variable {G W R : Type*} [CommGroup G] [Fintype G] [Fintype W]
    [Field R] (hG : IsUnit (Fintype.card G:R))
    (A : G → Matrix W W ℤ) (t : G → ℤ)
    {x : W → R} {χ : G →* R}

theorem reconstructed_line (h : ∀ g, act R A g *ᵥ x = χ g • x) :
    reconstruct hG A t *ᵥ x =
      (coeff (fun g ↦ (t g:R)) χ / (Fintype.card G:R)) • x := by
  apply hG.smul_left_cancel.mp
  rw [← smul_mulVec_assoc,rescale,map_recover,smul_smul,mul_div_cancel₀ _ hG.ne_zero]
  have ha (U : G → Matrix W W R) : (∑ g, U g) *ᵥ x = ∑ g, U g *ᵥ x := by
    funext l
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    rw [Finset.sum_comm]
  rw [recover,ha,coeff,Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change ((t g:R) • act R A g⁻¹) *ᵥ x = _
  rw [smul_mulVec_assoc,h,smul_smul]
end Fourier

end BUFM.PoleProof
end


end


-- PencilJFourier
section



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

def Compatible : Prop :=
  ∀ x : 𝓞 K, x^m = 1 → ∀ z : rootsOfUnity m B, z.val.val = f (red v x) →
    j ((ρ.symm z).val.val) = τ x

theorem orbit_eq (h : Regular m (red v)) (ha : Compatible v f j ρ τ) :
    orbit f h.divides (Fermat.kappa j ρ) = h.char (τ.toRingHom.comp (inc K)) := by
  apply AddChar.ext
  intro b
  apply MulChar.ext
  intro y
  let z := tag f h.divides y
  have hz : (z⁻¹).val.val = f (red v (h.lift y)) := by
    rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, tag_val, inv_inv, h.image, map_pow]
  have ht := ha _ (h.root_lift y) _ hz
  rw [map_inv] at ht
  rw [h.eval]
  change single f h.divides (Fermat.kappa j ρ) b y.val = _
  rw [single_unit]
  change Fermat.kappa j ρ (z^b.val) = _
  rw [map_pow]
  exact congrArg (· ^ b.val) ht

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

variable [IsAlgClosed B] [IsAlgClosed Ω]

theorem gauss_number (h : Regular m (red v)) (ha : Compatible v f j ρ τ)
    (ho : Odd m) (hj : Fintype.card J = m) (s : Characters J m) :
    (Fintype.card (kappa v):Ω) *
      Fourier.coeff (fun g => (middle (Fintype.card (kappa v)) (Fermat.change J ρ g) : Ω))
        (Diamond.value (label j s.val)) =
      (Fintype.card (J → rootsOfUnity m M):Ω) * τ (h.N s.val) := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (hj.symm ▸ NeZero.pos m)
  obtain ⟨ψ,hψ⟩ := primitive_exists (E:=Ω) v
  have he := gauss_coeff f h.divides (Fermat.change J ρ) (faithful j ρ)
    s.prop.1 s.prop.2 hψ (kappa_value j ρ s.val) (ambient m (Fintype.card (kappa v)))
  rw [orbit_eq v f j ρ τ h ha,hj,ho.neg_one_pow,neg_one_mul,neg_mul_neg,
    ←numerator _ s.prop.2 hψ,←h.eval_N] at he
  exact he

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open Fourier Matrix
variable {E : Type u} [Field E] [CharZero E] {R : Type*} [CommRing R]
   {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
   {G : Type w} [CommGroup G] [Fintype G] {A : G → Matrix W W ℤ} {c : I → G →* E}
   (B : Table (act E A) c)

include B in
theorem cancel_columns {X Y : Matrix W W E} (h : X * B.U = Y * B.U) : X = Y := by
  have he := congrArg (· * B.L) h
  simpa only [Matrix.mul_assoc,B.ul,Matrix.mul_one] using he

include B in
theorem project_total :
    (∑ i, recover (act E A) (c i)) = (Fintype.card G:E) • (1:Matrix W W E) := by
  apply cancel_columns B
  rw [Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul]
  ext i j
  simp only [Matrix.sum_apply,B.recovered,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    coeff,orthogonal B.sep,←Finset.mul_sum]
  simp [mul_comm]

include B in
theorem project_coeff (t : G → E) (i : I) :
    recover (act E A) t * recover (act E A) (c i) =
      coeff t (c i) • recover (act E A) (c i) := by
  apply cancel_columns B
  rw [Matrix.mul_assoc,Matrix.smul_mul,B.recovered,← Matrix.mul_assoc,B.recovered]
  ext a b
  simp only [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  rw [show coeff (c i) (c b) = _ from orthogonal B.sep i b]
  by_cases h : i = b
  · subst b
    ring
  rw [if_neg h,mul_zero,mul_zero,mul_zero]

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open Fourier Matrix
variable {E : Type u} [Field E] [CharZero E] {R : Type*} [CommRing R]
   {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
   {G : Type w} [CommGroup G] [Fintype G] {A : G → Matrix W W ℤ} {c : I → G →* E}
   (B : Table (act E A) c)

def scalarOf (χ : G →* E) (g : G) : 𝓞 E :=
  ⟨χ g,IsIntegral.of_pow (Fintype.card_pos (α:=G)) (by rw [←map_pow,pow_card_eq_one,map_one];exact isIntegral_one)⟩

def project (A : G → Matrix W W ℤ) (χ : G →* E) : Matrix W W (𝓞 E) :=
  recover (act (𝓞 E) A) (scalarOf χ)

theorem map_act (π : 𝓞 E →+* R) (g : G) :
    π.mapMatrix (act (𝓞 E) A g) = act R A g := by
  rw [act,act,←RingHom.comp_apply,RingHom.mapMatrix_comp]
  congr 2
  exact Subsingleton.elim _ _

theorem map_project (A : G → Matrix W W ℤ) (χ : G →* E) :
    (inc E).mapMatrix (project A χ) = recover (act E A) χ := by
  rw [project,map_recover]
  simp only [map_act]
  rfl

include B in
theorem project_sum : (∑ i,project A (c i)) = (Fintype.card G:𝓞 E) • (1:Matrix W W (𝓞 E)) := by
  apply (show Injective (inc E).mapMatrix from
    Matrix.map_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E))
  rw [map_sum,Fourier.map_smul,map_one,map_natCast]
  simp only [map_project]
  exact project_total B

include B in
theorem projected (t : G → ℤ) (i : I) (q : ℕ) (y : 𝓞 E)
    (h : (q:E) * coeff (fun g => (t g:E)) (c i) = (Fintype.card G:E) * y) :
    (q:𝓞 E) • ((Int.castRingHom (𝓞 E)).mapMatrix (recover A t) * project A (c i)) =
      ((Fintype.card G:𝓞 E) * y) • project A (c i) := by
  apply (show Injective (inc E).mapMatrix from
    Matrix.map_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E))
  rw [Fourier.map_smul,Fourier.map_smul,map_mul,map_mul,map_natCast,map_natCast,
    ←RingHom.comp_apply (inc E).mapMatrix,RingHom.mapMatrix_comp,
    show (inc E).comp (Int.castRingHom _) = Int.castRingHom E from Subsingleton.elim _ _,
    map_recover,map_project]
  change (q:E) • (recover (act E A) (fun g => (t g:E)) * recover (act E A) (c i)) = _
  rw [project_coeff B,smul_smul,h]

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open Fourier Matrix
variable {E : Type u} [Field E] [CharZero E] {R : Type*} [CommRing R]
   {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
   {G : Type w} [CommGroup G] [Fintype G] {A : G → Matrix W W ℤ} {c : I → G →* E}
   (B : Table (act E A) c)

variable {n : ℕ} [CharP R n] (π : 𝓞 E →+* R)

def Spectral (A : G → Matrix W W ℤ) (c : I → G →* E)
    (π : 𝓞 E →+* R) (X : Matrix W W (ZMod n)) (d : I → Rˣ) : Prop :=
  ∀ i, (ZMod.castHom (dvd_refl n) R).mapMatrix X * π.mapMatrix (project A (c i)) =
    (d i).val • π.mapMatrix (project A (c i))

include B in
theorem spectral_unique (hG : IsUnit (Fintype.card G:R))
    {X Y : Matrix W W (ZMod n)} {d : I → Rˣ}
    (h : Spectral A c π X d) (k : Spectral A c π Y d) : X = Y := by
  let f := ZMod.castHom (dvd_refl n) R
  have he : f.mapMatrix X * π.mapMatrix (∑ i, project A (c i)) =
      f.mapMatrix Y * π.mapMatrix (∑ i, project A (c i)) := by
    rw [map_sum,Matrix.mul_sum,Matrix.mul_sum]
    exact sum_congr rfl fun i _ => (h i).trans (k i).symm
  rw [project_sum B,Fourier.map_smul,map_natCast,map_one,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_one] at he
  have hf : Injective (f.mapMatrix (m:=W)) := Matrix.map_injective (ZMod.castHom_injective R)
  exact hf (hG.smul_left_cancel.mp he)

theorem spectral_one : Spectral A c π (1:Matrix W W (ZMod n)) 1 := by
  intro i
  rw [map_one,Matrix.one_mul,Pi.one_apply,Units.val_one,one_smul]

theorem Spectral.mul {X Y : Matrix W W (ZMod n)} {d e : I → Rˣ}
    (h : Spectral A c π X d) (k : Spectral A c π Y e) : Spectral A c π (X*Y) (d*e) := by
  intro i
  rw [map_mul,Matrix.mul_assoc,k i,Matrix.mul_smul,h i,smul_smul,Pi.mul_apply,Units.val_mul,mul_comm]

include B in
theorem spectral_reconstruct (hG : IsUnit (Fintype.card G:ZMod n)) (t : G → ℤ)
    (q : ℕ) (hq : IsUnit (q:R)) (y : I → 𝓞 E)
    (h : ∀ i, (q:E) * coeff (fun g => (t g:E)) (c i) = (Fintype.card G:E) * y i)
    (d : I → Rˣ) (hd : ∀ i, (d i).val * (q:R) = π (y i)) :
    Spectral A c π (reconstruct hG A t) d := by
  let f := ZMod.castHom (dvd_refl n) R
  have hu : IsUnit (Fintype.card G:R) := by simpa only [map_natCast] using hG.map f
  intro i
  have he := congrArg π.mapMatrix (projected B t i q (y i) (h i))
  rw [Fourier.map_smul,Fourier.map_smul,map_mul,map_mul,map_natCast,map_natCast,←hd i,
    ←RingHom.comp_apply π.mapMatrix,RingHom.mapMatrix_comp,
    show π.comp (Int.castRingHom _) = Int.castRingHom R from Subsingleton.elim _ _,
    ← rescale hu,Matrix.smul_mul,smul_smul,mul_comm (q:R),←smul_smul,←smul_smul] at he
  rw [map_reconstruct hG hu f]
  apply hq.smul_left_cancel.mp
  rw [smul_smul,mul_comm]
  exact hu.smul_left_cancel.mp he

end General
end Jacobi
end BUFM.PoleProof
end




end


-- PencilResidue
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine.SeparateLevels Meridians.ComplexPoints
open Hypersurface GoodPencil Geometric
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open Dwork.Fermat Dwork.Matching PositiveBG.SinglePlace.Middle

namespace Fermat
open IntegralLine
variable {L K : Type u} [Field L] [Field K]
    {m : ℕ} [NeZero m] {ζ : K}
    (z : Frobenius L) (φ : K →+* AlgebraicClosure L)

def reduce : AInt L →+* Mirror.geometric z :=
  (Mirror.up z).comp (Ideal.Quotient.mk z.w)

def liftRoot (x : rootsOfUnity m K) : AInt L := by
  have he : φ x.val.val ^ m = 1 := by
    rw [← map_pow,← Units.val_pow_eq_pow_val,x.property,Units.val_one,map_one]
  exact ⟨φ x.val.val,IsIntegral.of_pow (NeZero.pos m) (he.symm ▸ isIntegral_one)⟩

def redHom : rootsOfUnity m K →* rootsOfUnity m (Mirror.geometric z) where
  toFun := SeparateLevels.atResidue z φ
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change reduce z (liftRoot φ (1:rootsOfUnity m K)) = 1
    rw [show liftRoot φ (1:rootsOfUnity m K) = 1 from Subtype.ext (map_one φ),map_one]
  map_mul' x y := by
    apply Subtype.ext
    apply Units.ext
    change reduce z (liftRoot φ (x*y)) = reduce z (liftRoot φ x) * reduce z (liftRoot φ y)
    rw [show liftRoot φ (x*y) = liftRoot φ x * liftRoot φ y from Subtype.ext (map_mul φ _ _),map_mul]

variable [NumberField L] (hz : IsPrimitiveRoot ζ m) (hv : z.v ∉ atPrime L m)

include hv in
theorem reduced_generator (hz : IsPrimitiveRoot ζ m) :
    IsPrimitiveRoot (reduce z (Orientation.unitRoot (hz.map_of_injective φ.injective))) m := by
  haveI := res_max z.v
  exact Primes.reduce_primitive (reduce z) (degree_nonzero (Mirror.down z) hv)
    (Orientation.unit_primitive _)

include hz hv in
theorem red_bijective :
    Bijective (redHom (m:=m) z φ) := by
  have h := reduced_generator z φ hv hz
  rw [Fintype.bijective_iff_surjective_and_card,hz.card_rootsOfUnity,h.card_rootsOfUnity]
  refine ⟨?_,rfl⟩
  intro x
  have hx : x.val.val^m = 1 := by
    rw [←Units.val_pow_eq_pow_val,x.property,Units.val_one]
  obtain ⟨i,_,hi⟩ := h.eq_pow_of_pow_eq_one hx
  let t : rootsOfUnity m K := ⟨anchor hz,(anchor_primitive hz).pow_eq_one⟩
  refine ⟨t^i,?_⟩
  rw [map_pow]
  apply Subtype.ext
  apply Units.ext
  exact hi

include hz hv φ in
theorem norm_condition (hf : fixesRoots m z.φ⁻¹) : m ∣ Primes.norm z.v - 1 := by
  haveI := res_max z.v
  haveI := res_finite z.v
  let x := Orientation.unitRoot (hz.map_of_injective φ.injective)
  have hx : IsPrimitiveRoot (reduce z x) m := reduced_generator z φ hv hz
  have he : actOn z.φ (x : AlgebraicClosure L) = x := by
    have hh := hf (φ ζ) (hz.map_of_injective φ.injective).pow_eq_one
    exact (congrArg (actOn z.φ) hh).symm.trans ((actOn z.φ).apply_symm_apply _)
  obtain ⟨y,hy,h⟩ := z.frob.2 x
  have ey : (x:AInt L) - x^(Primes.norm z.v) = y := by
    apply Subtype.ext
    change (x : AlgebraicClosure L) - (x:AlgebraicClosure L) ^ _ = _
    rw [h]
    exact congrArg (· - (x:AlgebraicClosure L) ^ Primes.norm z.v) he.symm
  have hp : reduce z x = (reduce z x)^Primes.norm z.v := by
    rw [←map_pow]
    apply congrArg (Mirror.up z)
    exact Ideal.Quotient.eq.mpr (ey.symm ▸ hy)
  have hn : 1 ≤ Primes.norm z.v := Nat.card_pos (α:=residueAt z.v)
  apply hx.dvd_of_pow_eq_one
  apply mul_right_cancel₀ (hx.ne_zero (NeZero.ne m))
  rw [←pow_succ,Nat.sub_add_cancel hn,one_mul,hp.symm]

end Fermat

end BUFM.PoleProof
end


end


-- PencilFullWord
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine.SeparateLevels Meridians.ComplexPoints
open Hypersurface GoodPencil Geometric
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open Dwork.Fermat Dwork.Matching PositiveBG.SinglePlace.Middle

namespace Fermat
variable {J K E F G : Type u} [Fintype J]  [Field K] [Field E] [Field F]
    {m : ℕ} [NeZero m] {p a : ℕ} [Fact p.Prime] {ζ : K}
    (Y : Lattice K J m) (hz : IsPrimitiveRoot ζ m)
include hz

variable {L : Type u} [Field L] [NumberField L]

theorem of_residue_action (hp : ¬ p ∣ m)
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (φ : K →+* AlgebraicClosure L) (z : Frobenius L)
    (hv : z.v ∉ atPrime L m) (hf : fixesRoots m z.φ⁻¹)
    {X : Matrix Y.W Y.W (ZMod (p^a))}
    (hc : ∀ g, Commute X (Fourier.act (ZMod (p^a)) (pull Y.action) g))
    (ht : FixedWord.formula p a m (Primes.norm z.v) 0 (residueAction z φ) X (pull Y.action)) :
    Xᵀ * (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val * X =
      ((Primes.norm z.v:ZMod (p^a))^(m-2)) • (Int.castRingHom (ZMod (p^a))).mapMatrix Y.Q.val := by
  haveI := res_max z.v
  haveI := res_finite z.v
  letI := Ideal.Quotient.field z.v.val
  let r := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ hz hv)
  exact of_fixed_word Y hz hp ho hm hj (Mirror.down z) (degree_nonzero (Mirror.down z) hv)
    (norm_condition z φ hz hv hf) r hc (fun _ _ ↦ rfl) ht (fun g ↦ ⟨g,rfl,rfl⟩)

end Fermat
end BUFM.PoleProof
end


end


-- PencilSymmetry
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open ProjectiveBetti
namespace Fermat
variable {J K E F : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] {ζ : K} {p a : ℕ} [Fact p.Prime]
    (Y : Lattice K J m) (hz : IsPrimitiveRoot ζ m)

theorem permutation_lines [IsAlgClosed E] (f : F →+* E)
    (d : m ∣ Fintype.card F - 1) (s : Equiv.Perm J) (z : J → rootsOfUnity m E) :
    Nat.card (FixedLine (Fintype.card F) (z ∘ s)) =
      Nat.card (FixedLine (Fintype.card F) z) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Fintype.one_lt_card (α:=F)))
  apply Nat.add_right_cancel (m:=1)
  rw [←projective_count f d,←projective_count f d]
  symm
  unfold countAffine
  refine Fintype.sum_equiv (Equiv.arrowCongr s.symm (Equiv.refl F)) _ _ fun y ↦ ?_
  have hy : ∑ i, y (s i) = ∑ i, y i := Equiv.sum_comp s y
  have ht := Equiv.prod_comp s (fun i ↦ multiplicity (tag f d) (z i) (y i))
  change _ = if ∑ i, y (s i) = 0 then ∏ i, multiplicity (tag f d) (z (s i)) (y (s i)) else 0
  rw [hy,ht]

include hz in
theorem commute_permutation [IsAlgClosed E] (hp : ¬ p ∣ m)
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (ρ : rootsOfUnity m K ≃* rootsOfUnity m E) (b : ℤ)
    {X : Matrix Y.W Y.W (ZMod (p^a))}
    (hc : ∀ g, Commute X (Fourier.act (ZMod (p^a)) (pull Y.action) g))
    (ht : ∀ g, (X * Fourier.act (ZMod (p^a)) (pull Y.action) g).trace =
      (twisted (Fintype.card F) (change J ρ) b g : ZMod (p^a)))
    (s : Equiv.Perm J) (P : Matrix Y.W Y.W ℤ)
    (hs : ∀ g, pull Y.action g * P = P * pull Y.action (g ∘ s)) :
    Commute X ((Int.castRingHom (ZMod (p^a))).mapMatrix P) := by
  let t := twisted (Fintype.card F) (change J ρ) b
  have he (g : J → rootsOfUnity m K) : t (g ∘ s) = t g :=
    congrArg (fun x : ℕ ↦ b - (x:ℤ)) (permutation_lines f d s (change J ρ g))
  have hc' : Fourier.recover (pull Y.action) t * P = P * Fourier.recover (pull Y.action) t := by
    rw [Fourier.recover,Matrix.sum_mul,Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr s.symm (Equiv.refl _)) _ _ fun g ↦ ?_
    change t g • pull Y.action g⁻¹ * P = P * (t (g ∘ s) • pull Y.action (g ∘ s)⁻¹)
    rw [Matrix.smul_mul,Matrix.mul_smul,hs,he]
    rfl
  obtain ⟨B⟩ := table Y hz
  have h := congrArg (Int.castRingHom (ZMod (p^a))).mapMatrix hc'
  rw [map_mul,map_mul,Fourier.recover_mod B (fun g ↦ by rw [←map_mul,mul_inv_cancel,map_one])
    hc t ht,Matrix.smul_mul,Matrix.mul_smul] at h
  exact (reduced_unit hz J hp a).smul_left_cancel.mp h


open BUFM.PositiveBG
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Hypersurface GoodPencil Geometric
open Reduction Primes
variable {L : Type u} [Field L] [NumberField L]

include hz in
theorem permutation_split (hp : ¬ p ∣ m)
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (φ : K →+* AlgebraicClosure L) (z : Frobenius L)
    (hv : z.v ∉ atPrime L m) (hf : fixesRoots m z.φ⁻¹)
    {X : Matrix Y.W Y.W (ZMod (p^a))}
    (hc : ∀ g, Commute X (Fourier.act (ZMod (p^a)) (pull Y.action) g))
    (ht : FixedWord.formula p a m (Primes.norm z.v) 0 (residueAction z φ) X (pull Y.action))
    (s : Equiv.Perm J) (P : Matrix Y.W Y.W ℤ)
    (hs : ∀ g, pull Y.action g * P = P * pull Y.action (g ∘ s)) :
    Commute X ((Int.castRingHom (ZMod (p^a))).mapMatrix P) := by
  haveI := res_max z.v
  haveI := res_finite z.v
  letI := Ideal.Quotient.field z.v.val
  letI := Fintype.ofFinite (residueAt z.v)
  let r := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ hz hv)
  have hd : m ∣ Fintype.card (residueAt z.v) - 1 := by
    rw [←Nat.card_eq_fintype_card]
    exact norm_condition z φ hz hv hf
  refine commute_permutation Y hz hp (Mirror.down z) hd r
    (∑ j ∈ range (m-2+1),(Primes.norm z.v:ℤ)^j) hc ?_ s P hs
  intro g
  have hx : (0:Mirror.geometric z)^m ≠ 1 := by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one
  have hsm := jacobian hj (degree_nonzero (Mirror.down z) hv) hx
  have hod : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hP := Twist.diagonal_projective (m:=m) (Mirror.down z) (0:residueAt z.v)
    (show 0 < 1 by decide) (change J r g) (.inl (map_zero _))
  rw [map_zero] at hP
  have H := (ht.counts hod).test.one hj hsm (fun _ _ ↦ rfl) g hP
  let w := Hypersurface.diagonal (change J r g)
  let eq := Equiv.ofBijective _ (w.bijective (m:=m) (q:=Nat.card (residueAt z.v)) (x:=0))
  rw [←Nat.card_eq_fintype_card,twisted]
  rw [←origin_points,←Nat.card_congr eq]
  exact H

end Fermat
end BUFM.PoleProof
end


end


-- PencilDensity
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
variable {W K L J : Type u} [Fintype W] [DecidableEq W] [Field K] [Field L] [NumberField L]
    {m : ℕ} [NeZero m] {p a : ℕ} [Fact p.Prime]
    {β : AlgebraicClosure L →+* ℂ} {V : Compass.Integral m W}
    (T : Level β V p a)

theorem propagate (E : Chebotarev L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite) {τ : GK L} (hτ : realOn β τ)
    {P : GK L → Prop} (hc : IsClosed {g | P g}) (hm : ∀ g h, P g → P h → P (g*h))
    (hi : P τ) (hs : ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m →
      fixesRoots m z.φ⁻¹ → P z.φ⁻¹) (g : GK L) : P g := by
  obtain ⟨hop,hcov⟩ := hh.cover (τ:=τ) (β:=β) hτ
  have hu (x : GK L) (hx : fixesRoots m x) : P x := by
    by_contra hn
    obtain ⟨z,hz,hg,he⟩ := E.geometric ((atPrime_finite L p).union hf)
      (hop.inter hc.isOpen_compl) ⟨x,hx,hn⟩
    exact he (hs z (fun h ↦ hz (.inl h)) (fun h ↦ hz (.inr h)) hg)
  rcases hcov g with hg|hg
  · exact hu g hg
  simpa only [mul_inv_cancel_left] using hm τ _ hi (hu _ hg)

theorem origin_one (v : W → ZMod (p^a)) : T.origin 1 v = v :=
  T.zero.injective ((T.zero_move 1 v).trans (FibrePairs.one _ _))

theorem origin_mul (g h : GK L) (v : W → ZMod (p^a)) :
    T.origin (g*h) v = T.origin g (T.origin h v) := by
  apply T.zero.injective
  rw [T.zero_move,T.zero_move,T.zero_move,FibrePairs.mul]

theorem origin_lc : IsLocallyConstant T.origin := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  refine Filter.Eventually.mono (p:=fun k ↦ ∀ v, T.origin k v = T.origin g v) ?_
    (fun _ hk ↦ Equiv.ext hk)
  exact Filter.eventually_all.mpr fun v ↦
    (IsLocallyConstant.iff_eventually_eq _).mp (FibrePairs.orbit_lc T.zero v) g

theorem columns_mul (g h : GK L) (hg : T.linear g) (hh : T.linear h) :
    T.columns (g*h) = T.columns g * T.columns h := by
  apply Based.Recovered.columns_of_matrix
  intro v
  rw [origin_mul,hh v,hg,mulVec_mulVec]

theorem linear_extend (E : Chebotarev L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite) {τ : GK L} (hτ : realOn β τ)
    (hi : T.linear τ) (hs : ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m →
      fixesRoots m z.φ⁻¹ → T.linear z.φ⁻¹) : ∀ g, T.linear g := by
  refine propagate E hh hf hτ ?_ ?_ hi hs
  · have h := ((origin_lc T).comp (fun σ ↦ ∀ v, σ v = Based.Recovered.columns σ *ᵥ v)).isClosed_fiber True
    simpa only [eq_iff_iff,iff_true] using h
  · intro g h hg hh v
    rw [columns_mul T g h hg hh,origin_mul,hh v,hg,mulVec_mulVec]

def sim (B : Matrix W W ℤ) (g : GK L) : Prop :=
  (T.columns g)ᵀ * (Int.castRingHom (ZMod (p^a))).mapMatrix B * T.columns g =
    (toZModPow a (cupFactor L m p g)) • (Int.castRingHom (ZMod (p^a))).mapMatrix B

theorem sim_extend (E : Chebotarev L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite) {τ : GK L} (hτ : realOn β τ)
    (hlin : ∀ g, T.linear g) {B : Matrix W W ℤ} (hi : sim T B τ)
    (hs : ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m →
      fixesRoots m z.φ⁻¹ → sim T B z.φ⁻¹) : ∀ g, sim T B g := by
  refine propagate E hh hf hτ ?_ ?_ hi hs
  · let b := (Int.castRingHom (ZMod (p^a))).mapMatrix B
    have h₁ : IsLocallyConstant T.columns := (origin_lc T).comp Based.Recovered.columns
    have h₂ : IsLocallyConstant (toZModPow a ∘ cupFactor L m p) :=
      (CharacterPair.digits a).comp_continuous cupFactor.continuous
    have h := ((h₁.prodMk h₂).comp (fun x ↦ x.1ᵀ * b * x.1 = x.2 • b)).isClosed_fiber True
    simpa only [eq_iff_iff,iff_true] using h
  · intro g h hg hh
    unfold sim at hg hh ⊢
    rw [columns_mul T g h (hlin _) (hlin _),Matrix.transpose_mul,
      ← Matrix.mul_assoc _ (T.columns g) (T.columns h),
      Matrix.mul_assoc (T.columns h)ᵀ (T.columns g)ᵀ,
      Matrix.mul_assoc (T.columns h)ᵀ _ (T.columns g),hg,
      Matrix.mul_smul,Matrix.smul_mul,hh,smul_smul,map_mul,map_mul]


theorem real_lift {τ : GK L} (hτ : realOn β τ) :
    RealLift (β.comp (algebraMap L _)) τ := ⟨⟨β,fun _ ↦ rfl,hτ⟩⟩

theorem at_real_factor {τ : GK L} (hτ : realOn β τ) (hm : 2 ≤ m) (ho : Odd m) :
    toZModPow a (cupFactor L m p τ) = -1 := by
  have hτ' : epsilon L p τ = -1 := Units.ext ((real_lift hτ).cyclo p)
  have he : (2:ℤ)-m = -((m-2 : ℕ) : ℤ) := by omega
  have hodd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  change toZModPow a (epsilon L p τ ^ ((2:ℤ)-m)).val = _
  rw [hτ',he,_root_.zpow_neg,_root_.zpow_natCast,hodd.neg_one_pow,_root_.inv_neg,inv_one,
    Units.val_neg,Units.val_one,map_neg,map_one]

theorem frob_factor (z : Frobenius L) (hv : z.v ∉ atPrime L p) (hm : 2 ≤ m) :
    toZModPow a (cupFactor L m p z.φ⁻¹) = (Primes.norm z.v : ZMod (p^a))^(m-2) := by
  have he : (2:ℤ)-m = -((m-2 : ℕ) : ℤ) := by omega
  change toZModPow a (epsilon L p z.φ⁻¹ ^ ((2:ℤ)-m)).val = _
  rw [map_inv,he,_root_.zpow_neg,_root_.inv_zpow,inv_inv,_root_.zpow_natCast,Units.val_pow_eq_pow_val,
    Primes.frobenius_law L p z (below_ne.mpr hv),map_pow,map_natCast]

theorem inter {g : GK L} (hl : T.linear g)
    {A B : Matrix W W ℤ}
    (hc : ∀ v, T.origin g ((Int.castRingHom _).mapMatrix A *ᵥ v) =
      (Int.castRingHom _).mapMatrix B *ᵥ T.origin g v) :
    T.columns g * (Int.castRingHom _).mapMatrix A =
      (Int.castRingHom _).mapMatrix B * T.columns g := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←hl _,←hl _]
  apply hc

theorem commute {φ : K →+* AlgebraicClosure L}
    {A : (J → rootsOfUnity m K) → Matrix W W ℤ}
    (hd : T.restrictedOperators (labelledRoot φ) A)
    {g : GK L} (hl : T.linear g) (hf : fixesRoots m g) (t) :
    Commute (T.columns g) ((Int.castRingHom _).mapMatrix (A t)) := by
  apply inter T hl
  apply T.covariance hd
  intro i
  apply hf
  unfold labelledRoot
  rw [← map_pow,←Units.val_pow_eq_pow_val,(t i).property,Units.val_one,map_one]

theorem reverse {φ : K →+* AlgebraicClosure L}
    {A : (J → rootsOfUnity m K) → Matrix W W ℤ}
    (hd : T.restrictedOperators (labelledRoot φ) A)
    {τ : GK L} (hl : T.linear τ) (hτ : realOn β τ) (t) :
    T.columns τ * (Int.castRingHom _).mapMatrix (A t) =
      (Int.castRingHom _).mapMatrix (A t⁻¹) * T.columns τ := by
  apply inter T hl
  apply T.covariance hd
  intro i
  change actOn τ (φ (t i).val.val) = φ ((t i).val⁻¹).val
  apply β.injective
  rw [hτ,Units.val_inv_eq_inv_val,map_inv₀,map_inv₀]
  apply eq_inv_of_mul_eq_one_left
  apply RealLift.circle (NeZero.ne m)
  rw [←map_pow,←map_pow,←Units.val_pow_eq_pow_val,(t i).property,Units.val_one,map_one,map_one]

theorem square {τ : GK L} (hl : T.linear τ) (hτ : realOn β τ) :
    T.columns τ * T.columns τ = 1 := by
  rw [←columns_mul T τ τ hl hl,(real_lift hτ).square]
  exact Based.Recovered.columns_of_matrix fun v ↦ (origin_one T v).trans (one_mulVec v).symm

end Fermat
end BUFM.PoleProof
end


end


-- PencilMiddle
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
variable {W K L J : Type u} [Fintype W] [DecidableEq W] [Field K] [Field L] [NumberField L]
    {m : ℕ} [NeZero m] {p a : ℕ} [Fact p.Prime]
    {β : AlgebraicClosure L →+* ℂ} {V : Compass.Integral m W}
open BUFM.Singular
open BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    {B₀ : (W → ℤ) ≃+ H Y d} {D₀ : Poincare Y d}
    (T : BettiLevel β V B₀ D₀ p a) (ho : Odd (d+1))

theorem linear_infinity {c : C(Y,Y)} (h : T.atReal c) {τ : GK L} (hτ : realOn β τ) :
    (T.level ho).linear τ := by
  intro v
  rw [(T.infinity ho h).columns_eq _ hτ]
  apply (T.level ho).zero.injective
  apply points_equal
  intro b
  apply β.injective
  rw [Level.zero_eval,hτ]
  have hc := h (marking (p^a) B₀ D₀ ho v) b
  rw [pull_marking] at hc
  exact hc.symm

theorem linear_add {g : GK L}
    (ha : ∀ v w, (T.level ho).origin g (v+w) =
      (T.level ho).origin g v + (T.level ho).origin g w) : (T.level ho).linear g := by
  let f := (AddMonoidHom.mk' ((T.level ho).origin g) ha).toZModLinearMap (p^a)
  have hf (v) : (T.level ho).origin g v = LinearMap.toMatrix' f *ᵥ v := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  intro v
  unfold Level.columns
  rw [Based.Recovered.columns_of_matrix hf]
  exact hf v

theorem linear_pairing
    (hlin : ∀ g, (T.level ho).linear g)
    (hs : ∀ g, let X := (T.level ho).columns g
               let B := (Int.castRingHom (ZMod (p^a))).mapMatrix
                 ((D₀.lattice ho).intersection.gram B₀)
               Xᵀ * B * X = toZModPow a (cupFactor L m p g) • B) :
    T.pairing := by
  intro g x y
  obtain ⟨v,rfl⟩ := (marking (p^a) B₀ D₀ ho).surjective x
  obtain ⟨w,rfl⟩ := (marking (p^a) B₀ D₀ ho).surjective y
  rw [←T.transport ho,←T.transport ho,cup_gram,cup_gram,hlin,hlin,
    ←vecMul_transpose,←dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
  have hs' := hs g
  dsimp only at hs'
  rw [hs',smul_mulVec_assoc,dotProduct_smul]
  rfl

end Fermat
end BUFM.PoleProof
end


end


-- PencilConjugation
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
variable {W K L J : Type u} [Fintype W] [DecidableEq W] [Field K] [Field L] [NumberField L]
    {m : ℕ} [NeZero m] {p a : ℕ} [Fact p.Prime]
    {β : AlgebraicClosure L →+* ℂ} {V : Compass.Integral m W}
open BUFM.Singular
open BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {α : Type u} [Fintype J] [Fintype α]
    (O : Central.Orientation m J)
    {B₁ : (W → ℤ) ≃+ H (Fibre m J) (m-3)}
    (T : BettiLevel β V B₁ O.P p a)
    (e : J ≃ α) (φ : K →+* AlgebraicClosure L)

theorem composite {X : Type u} {R : Type v} [TopologicalSpace X] [AddCommGroup R]
    (n : ℕ) (f h : C(X,X)) (x : WithValues.Coh R X n) :
    WithValues.pullCoh n (h.comp f) x =
      WithValues.pullCoh n f (WithValues.pullCoh n h x) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective
    (WithValues.coboundary (X:=X) (R:=R) n).range x
  apply congrArg (WithValues.cls n)
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro y
  exact congrArg c.val (chains_comp f h y)

theorem conj_line (x : Cone m J) : conjugation m J (line x) = line (conjugateCone x) := rfl

theorem conjugate_transform (c d : Root m J) (s : Equiv.Perm J)
    (he : ∀ i, c.val i = conj (d.val i)) :
    (transform c s).comp (conjugation m J) =
      (conjugation m J).comp (transform d s) := by
  ext x
  induction x using Quot.inductionOn with
  | _ x =>
    change (transform c s) (conjugation m J (line x)) = conjugation m J ((transform d s) (line x))
    rw [conj_line,transform_line,transform_line,conj_line]
    apply congrArg line
    apply Subtype.ext
    funext i
    change c.val i * conj (coord x (s i)) = conj (d.val i * coord x (s i))
    rw [he,map_mul]

theorem conjugate_diagonal {τ : GK L} (hτ : realOn β τ)
    {z w : α → rootsOfUnity m K}
    (hz : ∀ i, actOn τ (labelledRoot φ z i) = labelledRoot φ w i) :
    (BettiLevel.diagonalMap e (β.comp φ) z).comp (conjugation m J) =
      (conjugation m J).comp (BettiLevel.diagonalMap e (β.comp φ) w) := by
  apply conjugate_transform
  intro i
  change β (labelledRoot φ z (e i)) = star (β (labelledRoot φ w (e i)))
  rw [←hz,hτ,star_star]

theorem conjugate_symmetry (s : Equiv.Perm J) :
    (symmetryMap m s).comp (conjugation m J) =
      (conjugation m J).comp (symmetryMap m s) := by
  let b : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
  exact conjugate_transform b b s (fun _ ↦ (map_one _).symm)

theorem real_action {τ : GK L} (hτ : realOn β τ) (hr : T.atReal (conjugation m J))
    (x : WithValues.Coh (ZMod (p^a)) (Fibre m J) (m-3)) :
    T.action τ x = WithValues.pullCoh _ (conjugation m J) x := by
  apply T.comparison.injective
  apply points_equal
  intro b
  apply β.injective
  rw [BettiLevel.action,Equiv.apply_symm_apply,hr]
  exact hτ _

theorem real_functorial {τ : GK L} (hτ : realOn β τ) (hr : T.atReal (conjugation m J))
    {f h : C(Fibre m J,Fibre m J)}
    (he : f.comp (conjugation m J) = (conjugation m J).comp h)
    (x : WithValues.Coh (ZMod (p^a)) (Fibre m J) (m-3)) :
    T.action τ (WithValues.pullCoh _ f x) = WithValues.pullCoh _ h (T.action τ x) := by
  rw [real_action O T hτ hr,real_action O T hτ hr,←composite,←composite,he]


theorem action_mul (g h : GK L) (x) :
    T.action (g*h) x = T.action g (T.action h x) := by
  rw [BettiLevel.action,BettiLevel.action,BettiLevel.action,Equiv.apply_symm_apply,FibrePairs.mul]

theorem action_lc (x) : IsLocallyConstant (fun g ↦ T.action g x) :=
  (FibrePairs.locally_constant (T.comparison x)).comp T.comparison.symm

theorem functorial_of_split {G : Type u} {I : Type v}
    (ξ : G → I → AlgebraicClosure L) (f : G → C(Fibre m J,Fibre m J))
    (E : Chebotarev L) (hh : atMostTwo L m) (hf : (atPrime L m).Finite)
    (hr : T.atReal (conjugation m J)) {τ : GK L} (hτ : realOn β τ)
    (hi : Injective ξ)
    (hfix : ∀ g : GK L, fixesRoots m g → ∀ z i, actOn g (ξ z i) = ξ z i)
    (hreal : ∀ z w, (∀ i, actOn τ (ξ z i) = ξ w i) →
      (f z).comp (conjugation m J) = (conjugation m J).comp (f w))
    (hs : ∀ y : Frobenius L, y.v ∉ atPrime L p → y.v ∉ atPrime L m →
      fixesRoots m y.φ⁻¹ → ∀ z x, T.action y.φ⁻¹ (WithValues.pullCoh _ (f z) x) =
        WithValues.pullCoh _ (f z) (T.action y.φ⁻¹ x)) : T.functorial ξ f := by
  obtain ⟨hop,hcov⟩ := hh.cover (τ:=τ) (β:=β) hτ
  intro g z w h x
  let F := WithValues.pullCoh (R:=ZMod (p^a)) (m-3) (f z)
  have hu (k : GK L) (hk : fixesRoots m k) : T.action k (F x) = F (T.action k x) := by
    have hc := (action_lc O T (F x)).prodMk (action_lc O T x)
    have hh := hc.isOpen_fiber (T.action k (F x), T.action k x)
    obtain ⟨y,hy,hy',he⟩ := E.geometric ((atPrime_finite L p).union hf)
      (hop.inter hh) ⟨k,hk,rfl⟩
    have eq := hs y (fun t ↦ hy (.inl t)) (fun t ↦ hy (.inr t)) hy' z x
    exact ((congrArg Prod.fst he).symm.trans eq).trans (congrArg F (congrArg Prod.snd he))
  rcases hcov g with hg | hg
  · rw [show w = z from hi (funext fun i ↦ (h i).symm.trans (hfix g hg z i))]
    exact hu _ hg
  · have h' (i : I) : actOn τ (ξ z i) = ξ w i := by
      rw [←hfix _ hg z i]
      change actOn (τ * (τ⁻¹*g)) (ξ z i) = _
      rw [mul_inv_cancel_left]
      exact h i
    have eq := real_functorial O T hτ hr (hreal z w h') (T.action (τ⁻¹*g) x)
    rw [← hu _ hg,←action_mul,←action_mul,mul_inv_cancel_left] at eq
    exact eq

theorem functorial_of_matrix (ho : Odd (m-3+1)) {g : GK L}
    (hl : (T.level ho).linear g) {f : C(Fibre m J,Fibre m J)}
    (hc : Commute ((T.level ho).columns g) ((Int.castRingHom (ZMod (p^a))).mapMatrix
        (cohomologyMatrix B₁ O.P f))) (x) :
    T.action g (WithValues.pullCoh _ f x) = WithValues.pullCoh _ f (T.action g x) := by
  obtain ⟨v,rfl⟩ := (marking (p^a) B₁ O.P ho).surjective x
  rw [←T.transport ho,pull_marking,pull_marking,←T.transport ho,
      hl,hl,mulVec_mulVec,mulVec_mulVec,hc.eq]


theorem functorial_diagonal (ho : Odd (m-3+1))
    (E : Chebotarev L) (hh : atMostTwo L m) (hf : (atPrime L m).Finite)
    (hr : T.atReal (conjugation m J)) {τ : GK L} (hτ : realOn β τ)
    (hl : ∀ g, (T.level ho).linear g)
    (hc : ∀ y : Frobenius L, y.v ∉ atPrime L p → y.v ∉ atPrime L m →
      fixesRoots m y.φ⁻¹ → ∀ z, Commute ((T.level ho).columns y.φ⁻¹)
        ((Int.castRingHom (ZMod (p^a))).mapMatrix
          (pull (projectiveAction B₁ (β.comp φ) e) z))) :
    T.functorial (labelledRoot φ) (BettiLevel.diagonalMap e (β.comp φ)) := by
  refine functorial_of_split O T _ _ E hh hf hr hτ (labelled_inj φ)
    ?_ (fun _ _ h ↦ conjugate_diagonal e φ hτ h) ?_
  · intro g hg z i
    apply hg
    unfold labelledRoot
    rw [←map_pow,←Units.val_pow_eq_pow_val,(z i).property,Units.val_one,map_one]
  intro y hp hv hy z
  apply functorial_of_matrix O T ho (hl _)
  have h := hc y hp hv hy z
  rw [projectiveAction_apply] at h
  rw [BettiLevel.diagonalMap,O.pull_matrix]
  exact h

theorem functorial_reversal (ho : Odd (m-3+1))
    (E : Chebotarev L) (hh : atMostTwo L m) (hf : (atPrime L m).Finite)
    (hr : T.atReal (conjugation m J)) {τ : GK L} (hτ : realOn β τ)
    (hl : ∀ g, (T.level ho).linear g)
    (s : Equiv.Perm J) (hs : ∀ i, s (s i) = i)
    (hc : ∀ y : Frobenius L, y.v ∉ atPrime L p → y.v ∉ atPrime L m →
      fixesRoots m y.φ⁻¹ → Commute ((T.level ho).columns y.φ⁻¹)
        ((Int.castRingHom (ZMod (p^a))).mapMatrix (reverseMatrix B₁ s))) :
    BettiLevel.reversed O T s := by
  unfold BettiLevel.reversed
  refine functorial_of_split O T _ _ E hh hf hr hτ (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ i ↦ i.elim) (fun _ _ _ ↦ conjugate_symmetry s) ?_
  intro y hp hv hy _
  apply functorial_of_matrix O T ho (hl _)
  let b : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
  have hi : Singular.Fermat.inverse b s = b :=
    Subtype.ext (funext fun _ ↦ inv_one)
  have he : s.symm = s :=
    Equiv.ext (fun i ↦ s.injective ((s.apply_symm_apply i).trans (hs _).symm))
  have h : cohomologyMatrix B₁ O.P (symmetryMap m s) = reverseMatrix B₁ s := by
    change cohomologyMatrix _ _ (transform b s) = _
    rw [O.pull_matrix,hi,he]
    rfl
  rw [h]
  exact hc y hp hv hy

end Fermat
end BUFM.PoleProof
end


end
