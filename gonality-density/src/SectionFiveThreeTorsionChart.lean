import ModularAffineJFinite

/-! # A finite affine j-chart for the family y² + axy + y = x³ -/

open AlgebraicGeometry CategoryTheory Polynomial
open TauCeti TauCeti.AlgebraicGeometry
namespace SectionFive.ThreeTorsionChart
noncomputable section

variable (R : Type) [CommRing R]

/-- Relation over R[j] for the coefficient a of the Weierstrass equation. -/
def relation : R[X][X] :=
  (X ^ 4 - 24 * X)^3 - C (X : R[X]) * (X^3 - 27)

theorem monic_relation : (relation R).Monic := by
  unfold relation
  monicity!

theorem natDegree_relation [Nontrivial R] : (relation R).natDegree = 12 := by
  unfold relation
  compute_degree!

abbrev Chart := AdjoinRoot (relation R)
abbrev coordinate : Chart R := AdjoinRoot.root _
abbrev jCoordinate : Chart R := algebraMap R[X] (Chart R) X

theorem finite_chart : Module.Finite R[X] (Chart R) := (monic_relation R).finite_adjoinRoot

theorem chart_rank [Nontrivial R] : Module.finrank R[X] (Chart R) = 12 := by
  rw [← natDegree_relation R]
  exact (AdjoinRoot.isAdjoinRootMonic _ (monic_relation R)).finrank

def equation : WeierstrassCurve (Chart R) := ⟨coordinate R, 0, 1, 0, 0⟩

theorem discriminant : (equation R).Δ = coordinate R ^ 3 - 27 := by
  simp [equation, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem c_four : (equation R).c₄ = coordinate R^4 - 24*coordinate R := by
  simp [equation, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

private theorem j_relation : (equation R).c₄ ^ 3 = jCoordinate R * (equation R).Δ := by
  have H : aeval (coordinate R) (relation R) = 0 := AdjoinRoot.eval₂_root _
  simp only [relation, map_sub, map_pow, map_mul, map_ofNat, aeval_X, aeval_C] at H
  rw [discriminant, c_four]
  exact sub_eq_zero.mp H

/-- The discriminant divides 3⁶ in the finite cover ring. -/
theorem discriminant_dvd : (equation R).Δ ∣ (3 : Chart R)^6 := by
  let δ := (equation R).Δ
  refine ⟨jCoordinate R - (δ^3 + 36*δ^2 + 270*δ + 756), ?_⟩
  have hr := j_relation R
  dsimp only [δ]
  rw [discriminant, c_four] at hr
  rw [discriminant]
  linear_combination hr

theorem elliptic (h3 : IsUnit (3 : R)) : (equation R).IsElliptic := by
  have hu : IsUnit (3 : Chart R) := by simpa only [map_ofNat] using h3.map (algebraMap R (Chart R))
  exact ⟨isUnit_of_dvd_unit (discriminant_dvd R) (hu.pow 6)⟩

theorem equation_j [h : (equation R).IsElliptic] : (equation R).j = jCoordinate R := by
  rw [WeierstrassCurve.j, j_relation, mul_comm (jCoordinate R), ← WeierstrassCurve.coe_Δ']
  rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The j-map of this smooth family is finite and surjective in every characteristic
in which three is invertible, including characteristic two. -/
theorem j_map_finite_surjective [Nontrivial R] [(equation R).IsElliptic] :
    let l := Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap R (Chart R)) (equation R).j))
    IsFinite l ∧ Surjective l := by
  have H : eval₂RingHom (algebraMap R (Chart R)) (equation R).j = algebraMap R[X] (Chart R) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [coe_eval₂RingHom, eval₂_C]
      exact IsScalarTower.algebraMap_apply R R[X] (Chart R) r
    · rw [coe_eval₂RingHom, eval₂_X, equation_j]
  dsimp only
  rw [H]
  have hfin := RingHom.finite_algebraMap.mpr (finite_chart R)
  have hinj : Function.Injective (algebraMap R[X] (Chart R)) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_relation R)
      (by rw [degree_eq_natDegree (monic_relation R).ne_zero, natDegree_relation]; decide)
  exact ⟨(IsFinite.SpecMap_iff _).mpr hfin,
    ⟨(RingHom.finite_iff_isIntegral_and_finiteType.mp hfin).1.comap_surjective hinj⟩⟩

#print axioms chart_rank
#print axioms elliptic
#print axioms equation_j
#print axioms j_map_finite_surjective

end
end SectionFive.ThreeTorsionChart
