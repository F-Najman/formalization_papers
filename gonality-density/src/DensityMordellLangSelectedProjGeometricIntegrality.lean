import DensityMordellLangSelectedChartSmoothPoint
import DensityMordellLangSelectedOriginalProjectiveJetOrCut
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient

/-! # The good selected chart on the actual projective model -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A proper homogeneous cut through a rational point has positive degree. -/
theorem homogeneous_degree_pos_of_eval_zero_and_not_mem {k α : Type*} [Field k]
    (I : Ideal (MvPolynomial α k)) (x : α → k) {T : MvPolynomial α k} {d : ℕ}
    (hT : T.IsHomogeneous d) (hT' : T ∉ I) (hvan : eval x T = 0) : 0 < d := by
  by_contra! h
  have hd : d = 0 := Nat.eq_zero_of_le_zero h
  have hdeg : T.totalDegree = 0 := hd ▸ hT.totalDegree_le |> Nat.eq_zero_of_le_zero
  have hc := (totalDegree_eq_zero_iff_eq_C (p := T)).mp hdeg
  rw [hc,eval_C] at hvan
  exact hT' (by rw [hc,hvan,map_zero]; exact I.zero_mem)

/-- The algebra induced by the finite linear projection is the same coefficient
map as that obtained by restricting the canonical structural morphism of Proj. -/
theorem projectionChart_awayι_toSpecCoeff
    {k α : Type u} [Field k] [CharZero k] [Fintype α]
    (I : HomogeneousIdeal (homogeneousSubmodule α k)) {n : ℕ}
    (M : Fin (n+1) → α → k) (i : Fin (n+1)) :
    let H := I.quotientGrading
    let g := gradedPolynomialProjection I M
    let f := g (normalizedProjectionDenominator i 1)
    let hf : f ∈ H 1 := g.map_mem ((isHomogeneous_X k i).C_mul (1:k)⁻¹)
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    Proj.awayι H f hf Nat.one_pos ≫ Proj.toSpecCoeff H = Spec.algebraMap k A := by
  intro H g f hf A ρ
  rw [Proj.awayι_toSpecCoeff]
  change Spec.map (CommRingCat.ofHom (algebraMap k (Away H f))) =
    Spec.map (CommRingCat.ofHom (ρ.comp MvPolynomial.C))
  congr 2
  ext a
  change (algebraMap k (Away H f) a).val = (ρ (C a)).val
  rw [projectionChartCoordinateHom_C_eq_readCone]
  change (algebraMap k (Away H f) a).val = (coneToProjectiveChart H hf (g (C a))).val
  have ha : g (C a) ∈ H 0 := g.map_mem (isHomogeneous_C _ _)
  rw [coneToProjectiveChart_apply_homogeneous H hf _ ha]
  rw [HomogeneousLocalization.val_algebraMap, Away.val_mk]
  change algebraMap k (Localization.Away f) a = Localization.mk (g (C a)) 1
  rw [Localization.mk_one_eq_algebraMap, IsScalarTower.algebraMap_apply k
      (MvPolynomial α k ⧸ I.toIdeal)]
  have he : g (C a) = algebraMap k (MvPolynomial α k ⧸ I.toIdeal) a := by
    change Ideal.Quotient.mkₐ k I.toIdeal (projectionPullback M (C a)) = _
    simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
  rw [he]

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- The good derivative chart certifies geometric integrality of the actual
Proj of the selected homogeneous prime. -/
theorem geometricallyIntegral_selected_projection_proj
    {k α : Type u} [Field k] [CharZero k] [Fintype α]
    (I : HomogeneousIdeal (homogeneousSubmodule α k)) [I.toIdeal.IsPrime] {n : ℕ}
    (M : Fin (n+1) → α → k) (i : Fin (n+1)) :
    let H := I.quotientGrading
    let g := gradedPolynomialProjection I M
    let f := g (normalizedProjectionDenominator i 1)
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    f ≠ 0 → ρ.Finite →
    ∀ (a : A) (χ : A →ₐ[k] k), χ a ≠ 0 →
    Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away a) →
    GeometricallyIntegral (Proj.toSpecCoeff H) := by
  intro H g f A ρ hf hρ a χ hχ hEt
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  letI : SMul k A := (ρ.comp MvPolynomial.C).toAlgebra.toSMul
  letI : SMul (MvPolynomial (Fin n) k) A := ρ.toAlgebra.toSMul
  letI : IsScalarTower k (MvPolynomial (Fin n) k) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (MvPolynomial (Fin n) k) A := RingHom.finite_algebraMap.mp hρ
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin n) k)) inferInstance
  let : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hf' : f ∈ H 1 := g.map_mem ((isHomogeneous_X k i).C_mul (1:k)⁻¹)
  have hI : HomogeneousIdeal.irrelevant H ≠ ⊥ := by
    intro ht
    have hh := HomogeneousIdeal.mem_irrelevant_of_mem H Nat.one_pos hf'
    rw [ht] at hh
    exact hf hh
  have hInt : IsIntegral (Proj H) := Proj.isIntegral_of_isDomain H hI
  let X := Over.mk (Proj.toSpecCoeff H)
  have : IsIntegral X.left := hInt
  have : LocallyOfFiniteType X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Proj.toSpecCoeff H))
  exact geometricallyIntegral_of_formallyEtaleAway_chart a χ hχ hEt X
    (Proj.awayι H f hf' Nat.one_pos) (projectionChart_awayι_toSpecCoeff I M i)

#print axioms homogeneous_degree_pos_of_eval_zero_and_not_mem
#print axioms projectionChart_awayι_toSpecCoeff
#print axioms geometricallyIntegral_selected_projection_proj

end GonalityDensity
