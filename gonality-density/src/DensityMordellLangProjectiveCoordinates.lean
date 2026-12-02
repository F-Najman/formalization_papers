import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Coordinates of rational points of polynomial projective space -/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace HomogeneousLocalization

namespace GonalityDensity

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {ι : Type u}

local notation "PGrad" => MvPolynomial.homogeneousSubmodule ι k
local notation "PProj" => Proj PGrad

private theorem variable_mem_projectiveDegreeOne (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι k) ∈ PGrad 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k i)

private theorem map_irrelevant_eval_eq_top (v : ι → k) (hv : v ≠ 0) :
    (HomogeneousIdeal.irrelevant PGrad).toIdeal.map (MvPolynomial.eval v) = ⊤ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hx : (MvPolynomial.X i : MvPolynomial ι k) ∈ (HomogeneousIdeal.irrelevant PGrad).toIdeal := by
    rw [MvPolynomial.irrelevant_eq_span_X]
    exact Ideal.subset_span (Set.mem_range_self i)
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (MvPolynomial.eval v) hx) ?_
  simpa using isUnit_iff_ne_zero.mpr hi

/-- A nonzero projective vector gives the associated morphism from the spectrum of the field. -/
def polynomialProjectivePoint (v : ι → k) (hv : v ≠ 0) :
    Spec (.of k) ⟶ PProj :=
  Proj.fromOfGlobalSections PGrad ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (MvPolynomial.eval v))
    (by rw [← Ideal.map_map, map_irrelevant_eval_eq_top v hv, Ideal.map_top])

set_option backward.isDefEq.respectTransparency false in
/-- Rescaling a nonzero vector by a nonzero scalar preserves the scheme point. -/
theorem polynomialProjectivePoint_smul (v : ι → k) (hv : v ≠ 0) (c : k) (hc : c ≠ 0)
    (hcv : c • v ≠ 0) : polynomialProjectivePoint (c • v) hcv = polynomialProjectivePoint v hv := by
  let ψ := (Scheme.ΓSpecIso (.of k)).inv.hom
  let u := Units.map ψ.toMonoidHom (Units.mk0 c hc)
  have h n (f : MvPolynomial ι k) (hf : f ∈ PGrad n) :
      (ψ.comp (MvPolynomial.eval (c • v))) f = (u : Γ(Spec (.of k), ⊤)) ^ n *
        (ψ.comp (MvPolynomial.eval v)) f := by
    change ψ (MvPolynomial.eval (c • v) f) = _
    rw [(MvPolynomial.mem_homogeneousSubmodule _ _).mp hf |>.eval_smul]
    simp [u, map_mul]
  exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling PGrad _ _ u h
    (by rw [← Ideal.map_map, map_irrelevant_eval_eq_top v hv, Ideal.map_top])

set_option backward.isDefEq.respectTransparency false in
/-- Equal projective classes give equal rational scheme points. -/
theorem polynomialProjectivePoint_eq_of_projectivization_eq
    {v w : ι → k} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : Projectivization.mk k v hv = Projectivization.mk k w hw) :
    polynomialProjectivePoint v hv = polynomialProjectivePoint w hw := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k v w hv hw).mp h
  have hc₀ : c ≠ (0 : k) := by
    intro he
    exact hv (by simp [← hc, he])
  subst v
  exact polynomialProjectivePoint_smul w hw c hc₀ hv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Every rational point of polynomial projective space is represented by a nonzero
coordinate vector, normalized to one in a chart containing the point. -/
theorem exists_polynomialProjectivePoint_of_hom
    (p : Spec (.of k) ⟶ PProj) (hp : p ≫ Proj.toSpecCoeff PGrad = 𝟙 _) :
    ∃ (v : ι → k) (hv : v ≠ 0), polynomialProjectivePoint v hv = p := by
  let u := p (IsLocalRing.closedPoint k)
  have hTop := Proj.iSup_basicOpen_eq_top PGrad (MvPolynomial.X : ι → MvPolynomial ι k)
    (MvPolynomial.irrelevant_eq_span_X ι k).le
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hTop.ge (show u ∈ (⊤ : (Proj PGrad).Opens) from trivial))
  let j := Proj.awayι PGrad (MvPolynomial.X i) (variable_mem_projectiveDegreeOne i) one_pos
  have hj : IsOpenImmersion j := inferInstance
  have hRange : Set.range p ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint k)]
    change u ∈ j.opensRange
    rw [Proj.opensRange_awayι]
    exact hi
  let q := IsOpenImmersion.lift j p hRange
  have hq : q ≫ j = p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective q
  have hφk : φ.hom.comp (algebraMap k (Away PGrad (MvPolynomial.X i))) = RingHom.id k := by
    have h : Spec.map φ ≫ Spec.algebraMap k (Away PGrad (MvPolynomial.X i)) = 𝟙 _ := by
      have hJ : j ≫ Proj.toSpecCoeff PGrad = Spec.algebraMap k (Away PGrad (MvPolynomial.X i)) :=
        Proj.awayι_toSpecCoeff PGrad (variable_mem_projectiveDegreeOne i) one_pos
      rw [hφ, ← hJ, ← Category.assoc, hq, hp]
    rw [← Spec.map_comp, ← Spec.map_id] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let r := TauCeti.MvPolynomial.awayXRatio (R := k) i
  let v := fun b ↦ φ.hom (r b)
  have hvi : v i = 1 := by simp [v, r, TauCeti.MvPolynomial.awayXRatio_self]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (hvi.symm.trans (congrFun h i))
  have hEvalOne : MvPolynomial.eval v (MvPolynomial.X i) = 1 := by simpa using hvi
  have hEval : φ.hom.comp (MvPolynomial.aeval r).toRingHom = MvPolynomial.eval v := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, MvPolynomial.eval_C]
      exact DFunLike.congr_fun hφk a
    · intro j
      simp [v]
  have hGen : Function.Surjective (MvPolynomial.aeval r) :=
    MvPolynomial.aeval_surjective_iff_adjoin_range_eq_top.mpr (TauCeti.MvPolynomial.adjoin_range_awayXRatio i)
  let ψ := Away.lift PGrad (MvPolynomial.eval v) (hEvalOne ▸ isUnit_one)
  have hψ : ψ = φ.hom := by
    apply RingHom.ext
    intro y
    obtain ⟨q, rfl⟩ := hGen y
    exact (DFunLike.congr_fun ((MvPolynomial.eval v).lift_comp_aeval_awayXRatio i hEvalOne) q).trans
      (DFunLike.congr_fun hEval q).symm
  refine ⟨v, hv, ?_⟩
  unfold polynomialProjectivePoint
  rw [Proj.fromOfGlobalSections_Spec_eq_awayLift (MvPolynomial.eval v)
    (map_irrelevant_eval_eq_top v hv) one_pos (variable_mem_projectiveDegreeOne i) (hEvalOne ▸ isUnit_one)]
  change Spec.map (CommRingCat.ofHom ψ) ≫ j = p
  rw [hψ, CommRingCat.ofHom_hom, hφ, hq]

set_option backward.isDefEq.respectTransparency false in
theorem polynomialProjectivePoint_mem_basicOpen_iff (v : ι → k) (hv : v ≠ 0) (i : ι) :
    polynomialProjectivePoint v hv (IsLocalRing.closedPoint k) ∈
      Proj.basicOpen PGrad (MvPolynomial.X i) ↔ v i ≠ 0 := by
  change IsLocalRing.closedPoint k ∈
    (polynomialProjectivePoint v hv ⁻¹ᵁ Proj.basicOpen PGrad (MvPolynomial.X i)) ↔ _
  unfold polynomialProjectivePoint
  rw [Proj.fromOfGlobalSections_preimage_basicOpen PGrad _ _ one_pos
    (variable_mem_projectiveDegreeOne i)]
  simp only [RingHom.comp_apply, MvPolynomial.eval_X]
  by_cases h : v i = 0
  · simp [h]
  · rw [Scheme.basicOpen_of_isUnit _ ((isUnit_iff_ne_zero.mpr h).map
      (Scheme.ΓSpecIso (.of k)).inv.hom)]
    simp [h]

set_option backward.isDefEq.respectTransparency false in
/-- The projective scheme point determines the ordinary projective class of its vector. -/
theorem polynomialProjectivePoint_eq_iff_projectivization_eq
    {v w : ι → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    polynomialProjectivePoint v hv = polynomialProjectivePoint w hw ↔
      Projectivization.mk k v hv = Projectivization.mk k w hw := by
  refine ⟨fun h ↦ ?_, polynomialProjectivePoint_eq_of_projectivization_eq hv hw⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hvi : v i ≠ 0 := hi
  have hwi : w i ≠ 0 := by
    apply (polynomialProjectivePoint_mem_basicOpen_iff w hw i).mp
    rw [← h]
    exact (polynomialProjectivePoint_mem_basicOpen_iff v hv i).mpr hvi
  have hvU : IsUnit (MvPolynomial.eval v (MvPolynomial.X i)) :=
    isUnit_iff_ne_zero.mpr (by simpa using hvi)
  have hwU : IsUnit (MvPolynomial.eval w (MvPolynomial.X i)) :=
    isUnit_iff_ne_zero.mpr (by simpa using hwi)
  unfold polynomialProjectivePoint at h
  rw [Proj.fromOfGlobalSections_Spec_eq_awayLift (MvPolynomial.eval v)
      (map_irrelevant_eval_eq_top v hv) one_pos (variable_mem_projectiveDegreeOne i) hvU,
    Proj.fromOfGlobalSections_Spec_eq_awayLift (MvPolynomial.eval w)
      (map_irrelevant_eval_eq_top w hw) one_pos (variable_mem_projectiveDegreeOne i) hwU] at h
  obtain ⟨c, hc⟩ := (Proj.SpecMap_awayLift_awayι_eq_iff (MvPolynomial.eval v)
    (MvPolynomial.eval w) (variable_mem_projectiveDegreeOne i) hvU hwU).mp h
  symm
  apply (Projectivization.mk_eq_mk_iff' k w v hw hv).mpr
  refine ⟨(c : k), funext fun j ↦ ?_⟩
  simpa using (hc 1 (MvPolynomial.X j) (variable_mem_projectiveDegreeOne j)).symm

set_option backward.isDefEq.respectTransparency false in
/-- An injective family of rational points on a scheme embedded in polynomial projective space
admits nonzero coordinate vectors with injective projective classes. -/
theorem exists_polynomialProjectiveCoordinates_of_embedding
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (i : X ⟶ PProj) [Mono i]
    (hi : i ≫ Proj.toSpecCoeff PGrad = f) {T : Type*}
    (p : T → (Spec (.of k) ⟶ X)) (hp : ∀ t, p t ≫ f = 𝟙 _)
    (hInjective : Function.Injective p) :
    ∃ (v : T → ι → k) (hv : ∀ t, v t ≠ 0),
      (∀ t, polynomialProjectivePoint (v t) (hv t) = p t ≫ i) ∧
        Function.Injective (fun t ↦ Projectivization.mk k (v t) (hv t)) := by
  classical
  have h (t : T) : (p t ≫ i) ≫ Proj.toSpecCoeff PGrad = 𝟙 _ := by
    rw [Category.assoc, hi, hp]
  choose v hv he using fun t ↦ exists_polynomialProjectivePoint_of_hom (p t ≫ i) (h t)
  refine ⟨v, hv, he, fun a b hab ↦ ?_⟩
  apply hInjective
  apply (cancel_mono i).mp
  rw [← he a, ← he b]
  exact polynomialProjectivePoint_eq_of_projectivization_eq (hv a) (hv b) hab

#print axioms polynomialProjectivePoint_eq_iff_projectivization_eq
#print axioms exists_polynomialProjectiveCoordinates_of_embedding

#print axioms polynomialProjectivePoint_eq_of_projectivization_eq
#print axioms exists_polynomialProjectivePoint_of_hom

end
end GonalityDensity
