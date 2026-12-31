import EvenSpecialization

/-! # Split Fermat characters and crystalline specialization for the odd pencils -/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}
    {β : AlgebraicClosure K →+* ℂ}
    (O : Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O p) (o : Odd (D.m-3+1))
    (hp : ¬p ∣ D.m) (h : Fermat.oddExplicit Q hz O Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) (hs : D.m ∣ p-1)

variable {z : Primes.Frobenius K} (hv : Primes.below z.v = p)
    (y : Position (localPoint z hv))
include hr hn d hp h in
theorem odd_lines :
    let j := y.C.i.comp Q.subfield.toRingHom
    let a := (Section.splitData_exists ((cs y.i.e).comp (down p).toRingHom) j hs hz).choose
    root_lines Y.projective hv y hs (cs y.i.e) j a
      (fun g => rationalize (c.stalk (startPath (selfView K) D.m)) g.val) := by
  intro j a
  have H : FieldView.Rigidity.Constants Q (selfView K) Q := fun x => Q.e.apply_symm_apply _
  obtain ⟨V,hV⟩ := constants_view (selfView K) Q Q H
  obtain ⟨w,t,hw,hb,hq,hd,hdc,hφ⟩ := lifted_decomp Q hr hn d hz (oddDegree D) hs hv
  have hw₀ : Primes.below w.v = p := by
    have hv₀ : Primes.below (Reduction.below K w.v) = p := by rw [hb,hv]
    have hmem := (not_iff_not.mp Primes.below_ne).mp hv₀
    apply (not_iff_not.mp Primes.below_ne).mpr
    change algebraMap (𝓞 K) (𝓞 N) (p:𝓞 K) ∈ w.v.val at hmem
    rwa [map_natCast] at hmem
  obtain ⟨E,hE,h₀,hc',hi,hτ,hT,hR,hA,A,hA'⟩ := coefficient_field.{u} p
  obtain ⟨P⟩ := AdicPlace.exists_place p E
  letI := (coeff (algebraMap ℤ_[p] E)).toAlgebra
  let σ : Hodge.TateFixed.A p →ₐ[ℚ_[p]] E := IsAlgClosed.lift

  obtain ⟨hσ,hP⟩ := contracted_chart Q (selfView K) Q H y P σ.toRingHom σ.commutes hw
  let i := σ.toRingHom.comp y.i.e.toRingHom
  let τ := (i.comp j).toRatAlgHom
  have hg : goodAfter hz Y.projective (RingHom.id _)
      (rationalize (c.stalk (startPath Q D.m))) := good_at_start Q O Y T₀ o hp h c
  have eq : (fun g : decomp z.w => rationalize (c.stalk (startPath (selfView K) D.m)) g.val) =
      (fun g => rationalize (c.stalk (startPath Q D.m)) (V.emb (t g).val)) := by
    funext g
    refine congrArg ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m:=Y.W))
      (two_starts (selfView K) Q c _ _ ?_)
    rw [←hV,hd]
  rw [eq]
  exact between_fields hz Y.projective (RingHom.id _) _ hv y hs (cs y.i.e) j a
    Q hw₀ t hw hq hd hdc hφ V
    (rational_continuous (continuous_matrix (c.continuous (startPath Q D.m)))) hg D.odd
    (slot_count (Matching.admissible D e).injective) (oddDegree D) (odd_conductor D)
    τ i hσ (fun _ => rfl) (Section.splitData_exists _ j hs hz).choose_spec A hA' P hP

end Local
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}

open Matching AtCoefficient
variable {O : Type u} [CommRing O] [IsDomain O] {ξ : Oˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O →+* ℚ_[p]) (hd : Injective d₀)
    (hs : D.m ∣ p-1) (b : ℚ_[p] →+* E) (j : N →+* E)

def wanted (e : ι ≃ Index D.r) (x : symmetry (labels D e) N) :=
  d₀ (BUFM.Dwork.DualPair.Integral.Diagonal.select (labels D e) O (matchGroup _ hz hx x)).val

include hd in
theorem picks {w : (ZMod D.m)ˣ} (hw : j ζ = b (d₀ ξ.val) ^ w.val.val)
    (t : Characters (Slots (labels D e)) D.m)
    (h : ∀ g : symmetry (labels D e) N, label_p b j hs t g.val = wanted hz hx d₀ e g) :
    ∃ i : ι, t = Ground.permute w ((admissible D e).row i) := by
  obtain ⟨u,rfl⟩ := (Ground.permute w).surjective t
  letI : Nonempty ι := ⟨oddIndex e⟩
  let f := b.comp d₀
  have hf : Injective f := b.injective.comp hd
  have hη := (IsPrimitiveRoot.coe_units_iff.mpr hx).map_of_injective hf
  have he : coordinate (labels D e) O u.val = BUFM.Dwork.DualPair.Integral.Diagonal.select (labels D e) O := by
    apply MonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := (matchGroup _ hz hx).surjective x
    apply Units.ext
    apply hf
    rw [Ground.coordinate_value (j:=j) hz hx hη hw]
    change _ = b (wanted hz hx d₀ e z)
    rw [← h z, send_label]
    exact congrArg j (BUFM.Dwork.DualPair.Integral.Diagonal.eval (RingHom.id N) _ z)
  obtain ⟨i,hi⟩ := (extends_iff (admissible D e) hf hx u).mp he
  exact ⟨i,congrArg _ hi.symm⟩

end Local
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}

open Matching AtCoefficient
variable {O : Type u} [CommRing O] [IsDomain O] {ξ : Oˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O →+* ℚ_[p]) (hd : Injective d₀)
    (hs : D.m ∣ p-1) (b : ℚ_[p] →+* E) (j : N →+* E)

include hd in
theorem unique_selected
    (t u : Characters (Slots (labels D e)) D.m)
    (ht : ∀ g : symmetry (labels D e) N, label_p b j hs t g.val = wanted hz hx d₀ e g)
    (hu : ∀ g : symmetry (labels D e) N, label_p b j hs u g.val = wanted hz hx d₀ e g)
    (he : (Ground.index t).toNat = (Ground.index u).toNat) : t = u := by
  have hc := slot_count (admissible D e).injective
  have hi := index_nonnegative hc t
  have hk := index_nonnegative hc u
  have heq : Ground.index t = Ground.index u := by omega
  have hω := hz.map_of_injective j.injective
  have hη := (IsPrimitiveRoot.coe_units_iff.mpr hx).map_of_injective
    (show Injective (b.comp d₀) from b.injective.comp hd)
  obtain ⟨w,hw⟩ := Ground.primitive_scaling hω hη
  obtain ⟨i,rfl⟩ := picks hz hx d₀ hd hs b j hw t ht
  obtain ⟨k,rfl⟩ := picks hz hx d₀ hd hs b j hw u hu
  have a (i : ι) := first_degree_eq (admissible D e) i hω hη hw (Ground.degree hη hw _)
  obtain ⟨π,hπ⟩ := full_interval (filtrationIndex w) (sum_labels e) (admissible D e).injective D.odd
  rw [a,a,katz_labels,katz_labels,hπ,hπ,add_right_inj] at heq
  rw [π.injective (Fin.ext (Int.ofNat_injective heq))]

end Local
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open DiscPath
namespace CharacterProjection
variable {G : Type v} [CommGroup G] [Fintype G]
   {W J : Type u} [Fintype W] [DecidableEq W] [Fintype J]
   {F : Type w} [Field F] (a : G →* Matrix W W ℤ) (χ : G →* F)
def average : Matrix W W F :=
  (Fintype.card G : F)⁻¹ • ∑ g : G, χ g⁻¹ • Fourier.act F a g

theorem acts (g : G) : Fourier.act F a g * average a χ = χ g • average a χ := by
  rw [average,Matrix.mul_smul,smul_comm _ (Fintype.card G : F)⁻¹]
  congr 1
  rw [Matrix.mul_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h ↦ ?_)
  simp only [Equiv.coe_mulLeft,Matrix.mul_smul,smul_smul,Fourier.act,← map_mul]
  rw [_root_.mul_inv_rev,mul_left_comm g h⁻¹,mul_inv_cancel,mul_one]

theorem central {M : Matrix W W F} (hc : ∀ g, Commute M (Fourier.act F a g)) :
    Commute (average a χ) M := by
  show _ * M = M * _
  rw [average,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  simp_rw [Matrix.smul_mul,Matrix.mul_smul,fun g => (hc g).eq]

end CharacterProjection

end Local
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open DiscPath
namespace CharacterProjection
variable {G : Type v} [CommGroup G] [Fintype G]
   {W J : Type u} [Fintype W] [DecidableEq W] [Fintype J]
   {F : Type w} [Field F] (a : G →* Matrix W W ℤ) (χ : G →* F)

theorem evaluate {L : Type*} [Field L] [CharZero L] (f : F →+* L)
    (B : Matrix W J L)
    (h : ∀ g, Fourier.act L a g * B = f (χ g) • B) :
    f.mapMatrix (average a χ) * B = B := by
  have h1 (g : G) : f.mapMatrix (Fourier.act F a g) = Fourier.act L a g := by
    ext i j
    simp [Fourier.act]
  have h2 (b : F) (A : Matrix W W F) : f.mapMatrix (b • A) = f b • f.mapMatrix A := by
    ext i j
    simp [smul_eq_mul]
  rw [average,h2,map_sum,Matrix.smul_mul,
     Matrix.sum_mul]
  simp_rw [h2,h1,Matrix.smul_mul,h,smul_smul,
     ← map_mul,inv_mul_cancel,map_one,one_smul]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul L,smul_smul,
    map_inv₀,map_natCast,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul]

end CharacterProjection

end Local
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open DiscPath
namespace CharacterProjection
variable {G : Type v} [CommGroup G] [Fintype G]
   {W J : Type u} [Fintype W] [DecidableEq W] [Fintype J]
   {F : Type w} [Field F] (a : G →* Matrix W W ℤ) (χ : G →* F)

variable [DecidableEq J] (b : J → G →* F)
    (X : Matrix W J F) (Z : Matrix J W F)
    (hx : X * Z = 1) (hz : Z * X = 1)
    (he : ∀ g, Fourier.act F a g * X = X * Matrix.diagonal (fun i => b i g))

include hx hz he in
theorem rows (i k : J) (h : (Z * average a χ * X) i k ≠ 0) :
    ∀ g, b i g = χ g := by
  intro g
  let d := Matrix.diagonal (fun i => b i g)
  have H : d * Z = Z * Fourier.act F a g := by
    calc
      _ = Z * (X * d) * Z := by rw [← Matrix.mul_assoc,hz,one_mul]
      _ = _ := by dsimp only [d]; rw [← he, Matrix.mul_assoc,Matrix.mul_assoc,hx,mul_one]
  apply mul_right_cancel₀ h
  rw [← Matrix.diagonal_mul (fun i => b i g) _ i k]
  have hh : d * (Z * average a χ * X) = χ g • (Z * average a χ * X) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,H,Matrix.mul_assoc Z,acts,
      Matrix.mul_smul,Matrix.smul_mul]
  exact congrFun (congrFun hh i) k

end CharacterProjection

end Local
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}

open Matching AtCoefficient
variable {O : Type u} [CommRing O] [IsDomain O] {ξ : Oˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O →+* ℚ_[p]) (hd : Injective d₀)
    (hs : D.m ∣ p-1) (b : ℚ_[p] →+* E) (j : N →+* E)

open CharacterProjection
variable (Y : ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)

def wantedCharacter (e : ι ≃ Index D.r) : symmetry (labels D e) N →* ℚ_[p] where
  toFun := wanted hz hx d₀ e
  map_one' := by simp [wanted]
  map_mul' := by simp [wanted]

def family_action : symmetry (labels D e) N →* Matrix Y.W Y.W ℤ :=
  (ProjectiveBetti.pull Y.action).comp (symmetry _ _).subtype

def odd_projector : Matrix Y.W Y.W ℚ_[p] :=
  average (family_action Y) (wantedCharacter hz hx d₀ e)

include hd in
theorem odd_minors
    (T : Fourier.Table (Fourier.act ℚ_[p] (ProjectiveBetti.pull Y.action)) (label_p b j hs)) :
    Label.minors (fun i => (Ground.index i).toNat) (T.L * odd_projector hz hx d₀ Y * T.U) := by
  let a := (symmetry (labels D e) N).subtype
  have h := rows (family_action Y) (wantedCharacter hz hx d₀ e)
    (fun i => (label_p b j hs i).comp a) T.U T.L T.ul T.lu (fun g => T.eigen g.val)
  intro i k hik x y
  by_cases h₀ : ∀ l, (T.L * odd_projector hz hx d₀ Y * T.U) i l = 0
  · rw [h₀,h₀,zero_mul,mul_zero]
  by_cases h₁ : ∀ l, (T.L * odd_projector hz hx d₀ Y * T.U) k l = 0
  · rw [h₁,h₁,mul_zero,zero_mul]
  obtain ⟨u,hu⟩ := not_forall.mp h₀
  obtain ⟨v,hv⟩ := not_forall.mp h₁
  rw [unique_selected hz hx d₀ hd hs b j i k (h i u hu) (h k v hv) hik]

end Local
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}
    {β : AlgebraicClosure K →+* ℂ}
    (O : Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O p) (o : Odd (D.m-3+1))
    (hp : ¬p ∣ D.m) (h : Fermat.oddExplicit Q hz O Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) (hs : D.m ∣ p-1)

open Matching AtCoefficient CharacterProjection
variable {O' : Type u} [CommRing O'] [IsDomain O'] {ξ : O'ˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O' →+* ℚ_[p]) (hd : Injective d₀)

include hr hn d hp h hd hs in
theorem zero_odd :
    AtCrystal.crystalline_zero (c.stalk (startPath (selfView K) D.m))
      (odd_projector hz hx d₀ Y.projective)
      (Characters (Slots (labels D e)) D.m) := by
  intro z hv
  let y := position (localPoint z hv)
  let b := cs y.i.e
  let j := y.C.i.comp Q.subfield.toRingHom
  let a := (Section.splitData_exists (b.comp (down p).toRingHom) j hs hz).choose
  obtain ⟨T⟩ := rational_table hz Y.projective b j hs
  let n := fun i : Characters (Slots (labels D e)) D.m => (Ground.index i).toNat
  refine ⟨T.U,T.L,n,T.ul,T.lu,odd_minors hz hx d₀ hd hs b j Y.projective T,?_⟩
  choose r ψ hψ hφ hT using odd_lines Q hr hn d hz O Y T₀ o hp h c hs hv y T
  have hweight := Archimedean.pure_split j b a y.i.e.toRingHom hs
    (slot_count (admissible D e).injective) (n:=n) (a:=r) hφ
  exact Archimedean.from_unramified y hweight (fun i => ⟨ψ i,hψ i,hT i⟩)

end Local
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}
    {β : AlgebraicClosure K →+* ℂ}
    (O : Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O p) (o : Odd (D.m-3+1))
    (hp : ¬p ∣ D.m) (h : Fermat.oddExplicit Q hz O Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) (hs : D.m ∣ p-1)

open Matching AtCoefficient CharacterProjection
variable {O' : Type u} [CommRing O'] [IsDomain O'] {ξ : O'ˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O' →+* ℚ_[p]) (hd : Injective d₀)

open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open Specialization.RadicalCover.Generic.Splitting
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open SinglePlace.Potential Label AbovePrime
variable (u' : ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).OneTurn)
  (hv : X₀.Acts ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).circleMatrix)

open AtCrystal TowerAction
variable (M : Frobenii) {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)

include u' in
theorem odd_central (i : ZMod D.m) :
    Commute (odd_projector hz hx d₀ Y.projective)
      ((Int.castRingHom ℚ_[p]).mapMatrix
        (((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).circleMatrix i)) := by
  apply CharacterProjection.central
  intro g
  exact (show Commute _ _ from u'.central i g).map (Int.castRingHom ℚ_[p]).mapMatrix

end Local
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}
    {β : AlgebraicClosure K →+* ℂ}
    (O : Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O p) (o : Odd (D.m-3+1))
    (hp : ¬p ∣ D.m) (h : Fermat.oddExplicit Q hz O Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) (hs : D.m ∣ p-1)

open Matching AtCoefficient CharacterProjection
variable {O' : Type u} [CommRing O'] [IsDomain O'] {ξ : O'ˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O' →+* ℚ_[p]) (hd : Injective d₀)

open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open Specialization.RadicalCover.Generic.Splitting
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open SinglePlace.Potential Label AbovePrime
variable (u' : ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).OneTurn)
  (hv : X₀.Acts ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).circleMatrix)

open AtCrystal TowerAction
variable (M : Frobenii) {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)

include hr hn d hp h hs hd u' hv in
theorem odd_specialize :
    let R := odd_projector hz hx d₀ Y.projective
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
      {t : H} {ht : t^D.m ≠ 1} {u₀ : FieldView K H}, Close p N t →
      ∀ (η : Between u₀ t ht) (r : GK H →* GL J V.D),
        on_stalk κ R (c.stalk η) r → good_stalk κ M r := by
  exact TowerAction.crystalline_specialize (J:=J) M c (Compass.analytic β D.m)
    (oddDegree D) hv κ _ (odd_central hz Y hx d₀ u') (origin_entries c)
    (zero_odd Q hr hn d hz O Y T₀ o hp h c hs hx d₀ hd)

include hr hn d hp h hs hd u' hv in
theorem odd_specialize_over :
    let R := odd_projector hz hx d₀ Y.projective
    ∃ N : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra K H]
      [Field F] [NumberField F] [Algebra H F] [Algebra K F] [IsScalarTower K H F]
      {t : H} {ht : t^D.m ≠ 1} {u₀ : FieldView K H}, Close p N t →
      ∀ (η : Between u₀ t ht) (Z : FieldView H F) (r : GK F →* GL J V.D),
        on_stalk κ R ((c.stalk η).comp Z.emb) r → good_stalk κ M r := by
  exact TowerAction.crystalline_specialize_over (J:=J) M c (Compass.analytic β D.m)
    (oddDegree D) hv κ _ (odd_central hz Y hx d₀ u') (origin_entries c)
    (zero_odd Q hr hn d hz O Y T₀ o hp h c hs hx d₀ hd)

end Local
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open HodgeColumn DiscPath
open MirrorArithmetic RealCohomology RealCohomology.Sheaf PrimeAction RealCohomology.Untwisted
open Dwork.Correction SinglePlace.Middle Dwork
open SinglePlace.Hodge.TateFixed
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 600000
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] (Q : FieldView K N)
    (hr : RealBase K) (hn : Nonreal N) (d : finrank K N = 2)
    {D : Numbers} {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : ι ≃ Index D.r}
    {β : AlgebraicClosure K →+* ℂ}
    (O : Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O p) (o : Odd (D.m-3+1))
    (hp : ¬p ∣ D.m) (h : Fermat.oddExplicit Q hz O Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) (hs : D.m ∣ p-1)

open Matching AtCoefficient CharacterProjection
variable {O' : Type u} [CommRing O'] [IsDomain O'] {ξ : O'ˣ} (hx : IsPrimitiveRoot ξ D.m)
    (d₀ : O' →+* ℚ_[p]) (hd : Injective d₀)

open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
open Specialization.RadicalCover.Generic.Splitting
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open SinglePlace.Potential Label AbovePrime
variable (u' : ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).OneTurn)
  (hv : X₀.Acts ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).circleMatrix)

open AtCrystal TowerAction
variable (M : Frobenii) {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)

theorem odd_embedding {H : Type u} [Field H]
    (s : GK H →* Matrix Y.projective.W Y.projective.W ℤ_[p]) (r : GK H →* GL J V.D)
    (B : Matrix Y.projective.W J (Closure V.D)) (hi : Function.Injective B.mulVec)
    (ha : ∀ g, Fourier.act (Closure V.D) (family_action Y.projective) g * B =
      closureScalar κ (wanted hz hx d₀ e g) • B)
    (hb : ∀ g, B * (scalarExtension (Coefficient.base V) r g).val =
       ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ)).mapMatrix (s g) * B) :
    TowerAction.on_stalk κ (odd_projector hz hx d₀ Y.projective) s r := by
  exact ⟨B,hi,CharacterProjection.evaluate _ (wantedCharacter hz hx d₀ e) _ B ha,hb⟩

end Local
end Jacobi
end BUFM.PoleProof
end



