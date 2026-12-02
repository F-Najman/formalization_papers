import Theorem13bSpecialization

/-! # The general subgroup density bound on the arithmetic quotient model -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime IsLocalRing Theorem12FullLevel IgusaTameAction
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def fibreLift {U X S : Scheme} (b : U ⟶ S) (f : X ⟶ S)
    (a : X ⟶ X) (ha : a ≫ f = f) : pullback b f ⟶ pullback b f :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a) (by rw [Category.assoc, ha, pullback.condition])

private def fibreIso {U X S : Scheme} (b : U ⟶ S) (f : X ⟶ S)
    (a : X ≅ X) (ha : a.hom ≫ f = f) : pullback b f ≅ pullback b f where
  hom := fibreLift b f a.hom ha
  inv := fibreLift b f a.inv (by rw [← ha, a.inv_hom_id_assoc]; exact ha.symm)
  hom_inv_id := by apply pullback.hom_ext <;> simp [fibreLift, Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [fibreLift, Category.assoc]

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hl : 4 ≤ N) (hg : ¬ p ∣ N)
  (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G) (hdet : G.map Matrix.GeneralLinearGroup.det = ⊤)
local notation "R" => DVR p
local notation "κ" => ResidueField (DVR p)
local notation "Ω" => AlgebraicClosure (ResidueField (DVR p))
local notation "f" => arithmeticXGStructure N p G hg hl

include hs hdet

/-- On the actual arithmetic compactification the required geometric agreement
set exists at every prime away from the level. -/
theorem arithmeticXG_agreement :
    ∃ (A : Finset {z : Spec (.of Ω) ⟶ Theorem11.primeGeometricFibre p f //
      z ≫ Theorem11.primeGeometricStructure p f = 𝟙 _})
      (τ : Theorem11.primeGeometricFibre p f ≅ Theorem11.primeGeometricFibre p f),
      ((p : ℚ)-1) * G.index / 12 ≤ A.card ∧
      τ.hom ≫ Theorem11.primeGeometricStructure p f = Theorem11.primeGeometricStructure p f ∧
      ∀ x ∈ A, x.val ≫ τ.hom = x.val ≫ Theorem11.primeFrobenius p 2 f := by
  classical
  let _ : CharP κ p := charP_of_injective_ringHom («f» := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
  let _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap κ Ω).injective p
  have hn : (N : Ω) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff Ω p N)).mpr hg
  have : NeZero (N : Ω) := ⟨hn⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  let ζ := Additive.ofMul hw.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Ωˣ) N := by
    apply IsPrimitiveRoot.coe_units_iff.mp
    change IsPrimitiveRoot (((hw.toRootsOfUnity : rootsOfUnity N Ω) : Ωˣ) : Ω) N
    rwa [hw.val_toRootsOfUnity_coe]
  let b := SectionFive.residueExtensionBase («R» := R) («k» := κ)
  let hk := primeResidueLevel N p hg
  let h3 := (by decide : 3 ≤ 4).trans hl
  let π := coarseStructure hk h3 G
  let v := coarseToArithmetic N p G hg hl b hk
  let i : coarseOpen hk h3 G ⟶ pullback b f := pullback.lift π v (coarseToArithmetic_over N p G hg hl b hk).symm
  let u := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)
  let a := arithmeticXGDiamond N p G hg hl u
  let τ := fibreIso b f a (arithmeticXGDiamond_over N p G hg hl u)
  have hc : (coarseDiamond hk h3 G u).hom ≫ π = π := by
    let _ : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
    apply InvariantQuotient.hom_ext (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hk h3 G))
    change coarseProjection hk h3 G ≫ scalarMap hk h3 G u ≫ _ = _
    rw [coarseProjection_scalarMap_assoc, coarseProjection_structure, schemeIso_over]
  apply exists_coarse_agreement_of_scalar (Spec.algebraMap κ Ω) hk hn h3 G ζ hζ
    (Theorem11.primeResidue_card p) hg hs hdet (Theorem11.primeResidueStructure p f) i
    (pullback.lift_fst ..) τ (pullback.lift_fst ..)
  · apply pullback.hom_ext
    · change (i ≫ τ.hom) ≫ pullback.fst b f = ((coarseDiamond hk h3 G u).hom ≫ i) ≫ pullback.fst b f
      simp only [Category.assoc, τ, fibreIso, fibreLift, pullback.lift_fst, i]
      exact hc.symm
    · change (i ≫ τ.hom) ≫ pullback.snd b f = ((coarseDiamond hk h3 G u).hom ≫ i) ≫ pullback.snd b f
      simp only [Category.assoc, τ, fibreIso, fibreLift, pullback.lift_snd, pullback.lift_snd_assoc, i]
      exact coarseToArithmetic_diamond N p G hg hl b hk u
  · intro x y he
    apply coarseToArithmetic_separates N p G hg hl b hk (Spec.algebraMap κ Ω) hn ζ hζ
    simpa only [Category.assoc, i, pullback.lift_snd] using congrArg (· ≫ pullback.snd b f) he

/-- The arithmetic density estimate from the two remaining good-reduction properties. -/
theorem density_bound_of_arithmeticXG_good
    [SmoothOfRelativeDimension 1 (arithmeticXGStructure N p G hg hl)]
    [GeometricallyIntegral (arithmeticXGStructure N p G hg hl)]
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  have := arithmeticXG_proper N p G hg hl
  obtain ⟨A,t,hA,ht,ha⟩ := arithmeticXG_agreement N p G hl hg hs hdet
  have h := Theorem11.theorem11 p 2 f (by decide) A t ht ha d hinf
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)] at h
  have h' : (A.card : ℚ) ≤ (d : ℚ) * ((p : ℚ)+1)^2 := by
    exact_mod_cast (div_le_iff₀ (by positivity)).mp h
  have h'' := hA.trans h'
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

#print axioms arithmeticXG_agreement
#print axioms density_bound_of_arithmeticXG_good
end
end Theorem13
