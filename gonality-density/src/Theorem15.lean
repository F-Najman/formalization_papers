import Theorem15Degree
import SporadicCompactification

/-!
# Degree bounds and distinct j-invariants in Theorem 1.5

For the explicit sextic point, this file constructs the closed points on the
actual rational open modular curves. The residue degree bound holds without a
complex-multiplication hypothesis. The proof of non-CM for 1225.b2 gives the
distinct geometric j-invariants for the same points.
-/

namespace GonalityIsogenyClass

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open GonalityTwoPowerOrbit SporadicIsogenyDescent IntermediateField
open AlgebraicGeometry CategoryTheory Limits
open scoped WeierstrassCurve

noncomputable section

private theorem j_eq_of_curve_eq {F : Type*} [Field F] {A B : WeierstrassCurve F}
    [A.IsElliptic] [B.IsElliptic] (h : A = B) : A.j = B.j := by
  subst B
  rfl

/-- A degree-bounded closed modular point and one of its geometric j-values. -/
def HasBoundedLevelPoint (Ω : Type) [Field Ω] (k : ℕ) (j : Ω) : Prop :=
  let N := 37 * 2 ^ (k + 1)
  ∃ (y : rationalYOne N) (f : Spec (.of Ω) ⟶ rationalYOne N),
    IsClosed ({y} : Set (rationalYOne N)) ∧
    (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)).residueDegree y ≤ 6 * 3 * 4 ^ k ∧
    f (IsLocalRing.closedPoint Ω) = y ∧ rationalYOneJValue f = j

/-- Descend the actual marked Vélu quotient and bound the residue degree of the
associated point of rational Y₁. -/
theorem hasBoundedLevelPoint_geometricVeluCurve
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero K] [CharZero Ω] [IsSepClosed Ω] [DecidableEq K] [DecidableEq Ω]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point)
    (hP : addOrderOf P = 37) (hK : Module.finrank ℚ K = 6)
    {k : ℕ} (T : (W⁄Ω).toAffine.Point) (hT : addOrderOf T = 2 ^ (k + 1)) :
    HasBoundedLevelPoint Ω k (geometricVeluCurve W T hT).j := by
  let C := cyclicSubgroupOfExactOrder T hT
  let H := affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C
  let L := fixedField H
  let : DecidableEq L := Classical.decEq L
  have : IsScalarTower ℚ K Ω := IsScalarTower.rat
  obtain ⟨V, hVell, ψ, Q, hV, hψ, hQ, hoQ⟩ := exists_descended_velu_stage W T hT
  let q := geometricDualGenerator ψ Q hQ hoQ
  let J := relativeGeometricKernelGeneratorStabilizer H (Hom.ofIsogeny ψ.dual)
    (2 ^ (k + 1)) q
  let M := fixedField J
  have hqfix : ∀ σ ∈ J, Point.map σ.toAlgHom Q = Q := by
    intro σ hσ
    have hh := relativeGeometricKernelGeneratorStabilizer_fixes H (Hom.ofIsogeny ψ.dual)
      (2 ^ (k + 1)) q σ hσ
    simpa only [q, geometricDualGenerator_val] using hh
  obtain ⟨hLfin, hMfin, hM⟩ := rational_degree_le_of_descended_dual_generator W k C ψ hψ q hK
  let P₀ : (W⁄L).toAffine.Point := P.mapAlong (algebraMap K L) (algebraMap K L).injective
  let P₁ : ((W⁄L)⁄Ω).toAffine.Point := P₀.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective
  have hp₁ : addOrderOf P₁ = 37 := (addOrderOf_mapAlong_field P₀ _).trans
    ((addOrderOf_mapAlong_field P _).trans hP)
  have horder := order_isogenyPoint_add (ψ.map (algebraMap L Ω))
    ((degree_map ψ _).trans hψ) hp₁ hoQ
  have hN : 4 ≤ 37 * 2 ^ (k + 1) := by
    have hp : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  obtain ⟨r, f, g, hr, hord, hf, hg, hzero, hmark, hc, hd⟩ :=
    exists_marked_rationalYOne_over_fixedField (W⁄L) V ψ P₀ Q J hqfix hN horder
  let γ := Spec.map (CommRingCat.ofHom (algebraMap M Ω)) ≫ f
  refine ⟨f (IsLocalRing.closedPoint M), γ, hc, hd.trans hM, ?_, ?_⟩
  · change f ((Spec.map (CommRingCat.ofHom (algebraMap M Ω))) (IsLocalRing.closedPoint Ω)) = _
    congr 1
    exact Subsingleton.elim _ _
  · calc
      rationalYOneJValue γ = ((V⁄M).map (algebraMap M Ω)).j :=
        rationalYOneJValue_eq_of_classifying_after_baseChange _ (V⁄M) f g hg hzero
      _ = (geometricVeluCurve W T hT).j :=
        j_eq_of_curve_eq ((V.baseChange_baseChange (A := M) Ω).trans hV)

open XOne37Sextic

local instance : DecidableEq Sextic := Classical.decEq Sextic
local instance : DecidableEq SexticClosure := Classical.decEq SexticClosure

/-- A j-value in the geometric isogeny class of the rational curve 1225.b2. -/
def IsIn1225b2IsogenyClass (a : SexticClosure) : Prop :=
  ∃ (V : WeierstrassCurve SexticClosure) (_ : V.IsElliptic),
    V.j = a ∧ Nonempty (Isogeny (rationalCurve1225b2.map
      (algebraMap ℚ SexticClosure)).toAffine V.toAffine)

/-- The curve 1225.b2 used to start the sextic isogeny tower is non-CM. -/
theorem rationalCurve1225b2_nonCM : ¬rationalCurve1225b2.HasGeometricCM := by
  have h : ∀ (_ : NajmanNonCM1225b2.rationalCurve.IsElliptic),
      ¬NajmanNonCM1225b2.rationalCurve.HasGeometricCM := fun _ ↦
    NajmanNonCM1225b2.rationalCurve_not_hasGeometricCM
  rw [← rationalCurve1225b2_eq_certificate_model] at h
  exact h inferInstance

/-- The explicit degree-six point gives closed modular points with bounded
residue degrees on every positive 2-power lift. Their geometric j-invariants
lie in the geometric isogeny class of 1225.b2 and are pairwise distinct. -/
theorem theorem15_level_points :
    ∃ a : ℕ → SexticClosure, (∀ k, HasBoundedLevelPoint SexticClosure k (a k)) ∧
      (∀ k, IsIn1225b2IsogenyClass (a k)) ∧
      Function.Injective a ∧ (∀ k, a k ≠ -9317) := by
  let W := curve.baseChange SexticClosure
  obtain ⟨T, hT, hstep⟩ := exists_compatible_twoPowerPoints W
  let V (k : ℕ) := geometricVeluCurve curve (T k) (hT k)
  let φ (k : ℕ) := geometricVeluIsogeny curve (T k) (hT k)
  let a (k : ℕ) : SexticClosure := (V k).j
  refine ⟨a, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact hasBoundedLevelPoint_geometricVeluCurve curve point point_order degree_sextic
      (T k) (hT k)
  · obtain ⟨χ⟩ := sexticCurve_geometric_isogeny_from_rational_model
    exact ⟨V k, inferInstance, rfl, ⟨(φ k).comp χ⟩⟩
  · have hW : ¬W.HasGeometricCM := sexticCurve_nonCM_of_rational_model rationalCurve1225b2_nonCM
    obtain ⟨hj₀, hja⟩ := distinct_j_of_nested_twoPower_quotients hW
      (fun k ↦ show (V k).IsElliptic from inferInstance) φ hstep
      (fun k ↦ degree_geometricVeluIsogeny curve (T k) (hT k))
      (fun k ↦ ker_geometricVeluIsogeny curve (T k) (hT k))
    have hj : W.j = -9317 := by
      change (curve.map (algebraMap Sextic SexticClosure)).j = _
      rw [WeierstrassCurve.map_j, curve_j]
      simp only [map_neg, map_ofNat]
    exact ⟨hja, fun k hk ↦ hj₀ k (hj.trans hk.symm)⟩

/-- The degree bound is already unconditional for actual rational modular
points, independent of distinctness and the density theorem. -/
theorem theorem15_closed_points (k : ℕ) :
    let N := 37 * 2 ^ (k + 1)
    ∃ y : rationalYOne N, IsClosed ({y} : Set (rationalYOne N)) ∧
      (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)).residueDegree y ≤ 6 * 3 * 4 ^ k := by
  obtain ⟨a, ha, -, -⟩ := theorem15_level_points
  obtain ⟨y, -, hc, hd, -⟩ := ha k
  exact ⟨y, hc, hd⟩

/-- The density lower bound at the auxiliary prime 3 supplies sporadicity for
the same degree-bounded points. -/
theorem theorem15_sporadic_level_points_of_density
    (hDensity : ∀ k, let N := 37 * 2 ^ (k + 1)
      SporadicLifts.DensityBound (prod.fst : rationalYOne N ⟶ Spec (.of ℚ))
        (684 * (3 * 4 ^ k)) 96) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ k, a k ≠ -9317) ∧
      (∀ k, IsIn1225b2IsogenyClass (a k)) ∧ ∀ k, let N := 37 * 2 ^ (k + 1)
        ∃ (y : rationalYOne N) (f : Spec (.of SexticClosure) ⟶ rationalYOne N),
          SporadicLifts.IsSporadic (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)) y ∧
          f (IsLocalRing.closedPoint SexticClosure) = y ∧ rationalYOneJValue f = a k := by
  obtain ⟨a, ha, hisog, hdistinct, hstart⟩ := theorem15_level_points
  exact ⟨a, hdistinct, hstart, hisog, fun k ↦ by
    obtain ⟨y, f, hc, hd, hf, hj⟩ := ha k
    refine ⟨y, f, SporadicLifts.isSporadic_of_densityBound _ (hDensity k) hc ?_, hf, hj⟩
    have h := degree_lt_density_bound_at_three k _ hd
    omega⟩

/-- For a family of compactified models with the given modular open immersions,
the density bound on the ambient models makes the constructed points sporadic there. -/
theorem theorem15_sporadic_on_compactifications
    (X : ℕ → Scheme.{0}) (g : ∀ k, X k ⟶ Spec (.of ℚ))
    (i : ∀ k, rationalYOne (37 * 2 ^ (k + 1)) ⟶ X k)
    (hOpen : ∀ k, IsOpenImmersion (i k))
    (hFiniteType : ∀ k, LocallyOfFiniteType (g k))
    (hComm : ∀ k, i k ≫ g k = prod.fst)
    (hDensity : ∀ k, SporadicLifts.DensityBound (g k) (684 * (3 * 4 ^ k)) 96) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ k, a k ≠ -9317) ∧
      (∀ k, IsIn1225b2IsogenyClass (a k)) ∧ ∀ k, let N := 37 * 2 ^ (k + 1)
        ∃ (y : rationalYOne N) (f : Spec (.of SexticClosure) ⟶ rationalYOne N),
          SporadicLifts.IsSporadic (g k) (i k y) ∧
          (g k).residueDegree (i k y) ≤ 6 * 3 * 4 ^ k ∧
          f (IsLocalRing.closedPoint SexticClosure) = y ∧ rationalYOneJValue f = a k := by
  obtain ⟨a, ha, hisog, hdistinct, hstart⟩ := theorem15_level_points
  refine ⟨a, hdistinct, hstart, hisog, fun k ↦ ?_⟩
  obtain ⟨y, f, hc, hd, hf, hj⟩ := ha k
  let := hOpen k
  let := hFiniteType k
  let := LocallyOfFiniteType.jacobsonSpace (g k)
  have hc' : IsClosed ({i k y} : Set (X k)) :=
    (SporadicCompactification.isClosed_singleton_openImmersion_iff (i k) y).mpr hc
  have hd' : (g k).residueDegree (i k y) ≤ 6 * 3 * 4 ^ k := by
    rw [← SporadicCompactification.residueDegree_comp_openImmersion (g k) (i k) y, hComm]
    exact hd
  refine ⟨y, f, SporadicLifts.isSporadic_of_densityBound _ (hDensity k) hc' ?_, hd', hf, hj⟩
  have h := degree_lt_density_bound_at_three k _ hd'
  omega

#print axioms theorem15_sporadic_on_compactifications
#print axioms rationalCurve1225b2_nonCM
#print axioms theorem15_sporadic_level_points_of_density
#print axioms hasBoundedLevelPoint_geometricVeluCurve
#print axioms theorem15_level_points
#print axioms theorem15_closed_points

end

end GonalityIsogenyClass
