import DensityMordellLangCriticalLayerMultiplication
import TauCeti.Data.Finsupp.MapDomain

/-! # The centre of a homogeneous projection supplies the generic leading layer -/

namespace GonalityDensity

open MvPolynomial Finset

variable {k K σ ι : Type*} [Field k] [Field K] [Fintype ι] {r : ℕ}
    [Algebra (MvPolynomial (Fin r) k) K]

/-- Restrict a homogeneous cut to the centre of the projection. -/
noncomputable def homogeneousProjectionCenterCut
    (F : MvPolynomial (σ ⊕ Fin r) k) : MvPolynomial σ k :=
  map constantCoeff (sumAlgEquiv k σ (Fin r) F)

private theorem homogeneousProjection_splitCoeff (F : MvPolynomial (σ ⊕ Fin r) k)
    (a : σ →₀ ℕ) (u : Fin r →₀ ℕ) :
    ((sumAlgEquiv k σ (Fin r) F).coeff a).coeff u = F.coeff (a.sumElim u) := by
  change ((AddMonoidAlgebra.domCongr k k Finsupp.sumFinsuppAddEquivProdFinsupp F).coeff (a,u)) = _
  rw [AddMonoidAlgebra.coeff_domCongr]
  rfl

private theorem homogeneousProjection_degree_sumElim (a : σ →₀ ℕ) (u : Fin r →₀ ℕ) :
    (a.sumElim u).degree = a.degree + u.degree := by
  simp only [Finsupp.degree_eq_weight_one, Finsupp.sumElim_eq_add, map_add, Finsupp.weight_mapDomain]
  rfl

private theorem homogeneousProjection_splitCoeff_degree {F : MvPolynomial (σ ⊕ Fin r) k}
    {d : ℕ} (hF : F.IsHomogeneous d) {a : σ →₀ ℕ} {u : Fin r →₀ ℕ}
    (h : ((sumAlgEquiv k σ (Fin r) F).coeff a).coeff u ≠ 0) : a.degree + u.degree = d := by
  rw [homogeneousProjection_splitCoeff] at h
  rw [← homogeneousProjection_degree_sumElim, Finsupp.degree_eq_weight_one]
  exact hF h

/-- Restriction to the centre preserves homogeneity of the original cut. -/
theorem homogeneousProjectionCenterCut_isHomogeneous
    {F : MvPolynomial (σ ⊕ Fin r) k} {d : ℕ} (hF : F.IsHomogeneous d) :
    (homogeneousProjectionCenterCut F).IsHomogeneous d := by
  intro a ha
  rw [homogeneousProjectionCenterCut, coeff_map] at ha
  have ha' : ((sumAlgEquiv k σ (Fin r) F).coeff a).coeff 0 ≠ 0 := ha
  change a.weight (fun _ ↦ 1) = d
  rw [← Finsupp.degree_eq_weight_one]
  simpa using homogeneousProjection_splitCoeff_degree hF ha'

/-- The extension to the parameter function field preserves the ordinary
degree cap of each original homogeneous cut. -/
theorem totalDegree_parameterFibreEquation_le_of_Homogeneous
    {F : MvPolynomial (σ ⊕ Fin r) k} {d : ℕ} (hF : F.IsHomogeneous d) :
    (parameterFibreEquation (K := K) F).totalDegree ≤ d := by
  apply Finset.sup_le
  intro a ha
  have hc := MvPolynomial.mem_support_iff.mp ha
  rw [parameterFibreEquation, coeff_map] at hc
  have hh : (sumAlgEquiv k σ (Fin r) F).coeff a ≠ 0 := by
    intro hz
    exact hc (by rw [hz,map_zero])
  obtain ⟨u,hu⟩ := MvPolynomial.support_nonempty.mpr hh
  have h := homogeneousProjection_splitCoeff_degree hF (MvPolynomial.mem_support_iff.mp hu)
  change a.degree ≤ d
  omega

/-- The degree-(d) fibre part of a degree-(d) homogeneous equation is
exactly its parameter-zero restriction, extended to the generic field. -/
theorem homogeneousComponent_parameterFibreEquation_eq_center
    {F : MvPolynomial (σ ⊕ Fin r) k} {d : ℕ} (hF : F.IsHomogeneous d) :
    homogeneousComponent d (parameterFibreEquation (K := K) F) =
      map ((algebraMap (MvPolynomial (Fin r) k) K).comp MvPolynomial.C)
        (homogeneousProjectionCenterCut F) := by
  classical
  ext a
  rw [coeff_homogeneousComponent, parameterFibreEquation, coeff_map,
    homogeneousProjectionCenterCut, coeff_map, coeff_map]
  change (if a.degree = d then _ else _) = _
  split_ifs with ha
  · have hh : (sumAlgEquiv k σ (Fin r) F).coeff a =
        C (((sumAlgEquiv k σ (Fin r) F).coeff a).coeff 0) := by
      ext u
      rw [coeff_C]
      split_ifs with hu
      · rw [hu]
      · by_contra hn
        have h := homogeneousProjection_splitCoeff_degree hF hn
        have hzero : u.degree = 0 := by omega
        exact hu ((Finsupp.degree_eq_zero_iff u).mp hzero).symm
    rw [RingHom.comp_apply]
    exact congrArg (algebraMap (MvPolynomial (Fin r) k) K) hh
  · have hh : ((sumAlgEquiv k σ (Fin r) F).coeff a).coeff 0 = 0 := by
      by_contra hn
      have h := homogeneousProjection_splitCoeff_degree hF hn
      simpa using ha h
    change 0 = algebraMap (MvPolynomial (Fin r) k) K
      (C (((sumAlgEquiv k σ (Fin r) F).coeff a).coeff 0))
    rw [hh,map_zero,map_zero]

omit [Fintype ι] in
/-- A spanning centre degree gives the full leading layer over the parameter
field. The assertion is independent of specialization of the parameters. -/
theorem homogeneousProjection_genericLayer_of_center
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) (d : ι → ℕ) (D : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (d i))
    (hcenter : ∀ p : MvPolynomial σ k, p.IsHomogeneous D →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))) :
    ∀ p : MvPolynomial σ K, p.IsHomogeneous D →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (d i)
        (parameterFibreEquation (K := K) (F i)))) := by
  classical
  intro p hp
  let c := (algebraMap (MvPolynomial (Fin r) k) K).comp MvPolynomial.C
  let J := Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))
  let I := Ideal.span (Set.range (fun i ↦ homogeneousComponent (d i)
        (parameterFibreEquation (K := K) (F i))))
  have hI : Ideal.map (map c) J = I := by
    rw [show J = _ from rfl, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    exact (homogeneousComponent_parameterFibreEquation_eq_center (K := K) (hF i)).symm
  rw [p.as_sum]
  apply I.sum_mem
  intro u hu
  have hU : u.degree = D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hu)
  have hc : monomial u (1 : k) ∈ J := hcenter _ (isHomogeneous_monomial _ hU)
  have hm := Ideal.mem_map_of_mem (map c) hc
  rw [hI, map_monomial, map_one] at hm
  simpa only [C_mul_monomial, mul_one] using I.mul_mem_left (C (p.coeff u)) hm

end GonalityDensity

#print axioms GonalityDensity.homogeneousComponent_parameterFibreEquation_eq_center
#print axioms GonalityDensity.homogeneousProjection_genericLayer_of_center
