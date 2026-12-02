import DensityMordellLangActualProjectionChartInput
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! # Proper homogeneous closure of a cut in the actual chart -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An affine equation that is nonzero on the actual finite chart and
vanishes at its chosen point cuts out a proper closed subscheme of the whole
projective cone. The homogeneous equation has the same coefficient height. -/
theorem exists_homogeneous_cut_of_actual_chart_equation
    {k R σ : Type u} [Field k] [NumberField k] [CommRing R] [IsDomain R]
    [Algebra k R] [Fintype σ] {n : ℕ} (H : ℕ → Submodule k R) [GradedAlgebra H]
    (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
    (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H)
    (i : Fin (n+1)) (hp : Function.Surjective p)
    (hpC : ∀ a : k, p (C a) = g (C a))
    (hzero : p (X none) = g (X i))
    (hsucc : ∀ j : Fin n, p (X (some (Sum.inr j))) = g (X (i.succAbove j)))
    (eval : R →+* k) (hconst : ∀ a : k, eval (g (C a)) = a)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i 1))))
    (G : MvPolynomial (σ ⊕ Fin n) k) :
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates H g p i
    let φ := projectionChartPointAlgHom g i 1 one_ne_zero eval hconst hu
    let v := aeval (Sum.elim y (etaleCoordinate (k := k))) G
    v ≠ 0 → φ v = 0 →
    ∃ (T : MvPolynomial (Option (σ ⊕ Fin n)) k)
      (Z : Scheme.{u}) (j : Z ⟶ Proj H),
      T.IsHomogeneous (G.totalDegree+1) ∧ T.totalDegree ≤ G.totalDegree+1 ∧
      T.logHeight = G.logHeight ∧ IsClosedImmersion j ∧
      Set.range j = (Proj.basicOpen H (p T) : Set (Proj H))ᶜ ∧
      Set.range j ≠ Set.univ ∧
      Proj.awayι H _ ((g.map_mem
          ((isHomogeneous_X k i).C_mul (1 : k)⁻¹))) Nat.one_pos
        (PrimeSpectrum.comap φ.toRingHom (IsLocalRing.closedPoint k)) ∈ Set.range j := by
  classical
  intro A ρ y φ v hv hv0
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  let D := G.totalDegree + 1
  let f := g (normalizedProjectionDenominator i 1)
  have hf : f ∈ H 1 := g.map_mem ((isHomogeneous_X k i).C_mul (1 : k)⁻¹)
  let m := Fintype.card (σ ⊕ Fin n)
  let e : (σ ⊕ Fin n) ≃ Fin m := Fintype.equivFin _
  let E : Option (σ ⊕ Fin n) ≃ Fin (m+1) :=
    (Equiv.optionCongr e).trans (_root_.finSuccEquiv m).symm
  obtain ⟨Q,hQ,hQG⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin (m+1))
    (p := MvPolynomial.rename e G) (N := D)
    ((totalDegree_rename_le e G).trans (Nat.le_succ _))
  let T : MvPolynomial (Option (σ ⊕ Fin n)) k := MvPolynomial.rename E.symm Q
  have hT : T.IsHomogeneous D :=
    (IsHomogeneous.rename_isHomogeneous_iff E.symm.injective).mpr hQ
  have hcomp : (MvPolynomial.rename (R := k) e).toRingHom.comp
      (projectionDenominatorSpecialization 1) =
      (TauCeti.dehomogenize (R := k) (0 : Fin (m+1))).toRingHom.comp
        (MvPolynomial.rename E).toRingHom := by
    rw [projectionDenominatorSpecialization_eq_aeval, map_one]
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [TauCeti.dehomogenize]
    · intro i
      cases i with
      | none => simp [E]
      | some a => simp [E]
  have hTG : projectionDenominatorSpecialization 1 T = G := by
    apply MvPolynomial.rename_injective _ e.injective
    refine (DFunLike.congr_fun hcomp T).trans ?_
    change TauCeti.dehomogenize _ (MvPolynomial.rename E (MvPolynomial.rename E.symm Q)) = _
    rwa [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  have hht : T.logHeight = G.logHeight :=
    (logHeight_projectionDenominatorSpecialization_one hT).symm.trans
      (congrArg logHeight hTG)
  have ha : p T ∈ H D := p.map_mem hT
  have hlocal : Away.isLocalizationElem hf ha = v := by
    calc
      _ = projectionChartReadCone g i 1 (p T) := by
        rw [projectionChartReadCone, coneToProjectiveChart_apply_homogeneous H hf _ ha]
        simp only [Away.isLocalizationElem, pow_one]
      _ = _ := by
        have h := (projectionChart_generation_and_specialized_cuts H g p i hp hpC hzero hsucc).2 T
        rw [hTG] at h
        exact h.symm
  let W := Proj.basicOpen H (p T)
  let a := Proj.awayι H f hf Nat.one_pos
  have hpre : a ⁻¹ᵁ W = PrimeSpectrum.basicOpen v := by
    have he := Proj.awayι_preimage_basicOpen (𝒜 := H) hf Nat.one_pos ha
      (Nat.succ_pos G.totalDegree)
    exact he.trans (congrArg PrimeSpectrum.basicOpen hlocal)
  let V : TopologicalSpace.Closeds (Proj H) := ⟨(W : Set (Proj H))ᶜ, W.2.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V
  have hI : Set.range I.subschemeι = (W : Set (Proj H))ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hdomain : IsDomain A := isDomain_projectionSourceChart g i 1 (fun h => hu.ne_zero (by rw [h,map_zero]))
  have hproper : Set.range I.subschemeι ≠ Set.univ := by
    let x : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
    have hx : x ∈ (PrimeSpectrum.basicOpen v : Set (PrimeSpectrum A)) := by
      exact hv
    have hx' : a x ∈ W := by
      change x ∈ a ⁻¹ᵁ W
      rw [hpre]
      exact hx
    intro he
    have hh : a x ∈ Set.range I.subschemeι := he ▸ Set.mem_univ _
    exact (hI ▸ hh) hx'
  refine ⟨T,_,I.subschemeι,hT,hT.totalDegree_le,hht,inferInstance,hI,hproper,?_⟩
  rw [hI]
  change PrimeSpectrum.comap φ.toRingHom (IsLocalRing.closedPoint k) ∉ a ⁻¹ᵁ W
  rw [hpre]
  exact fun h => h (by change φ v ∈ (IsLocalRing.closedPoint k).asIdeal; rw [hv0]; exact Ideal.zero_mem _)

#print axioms exists_homogeneous_cut_of_actual_chart_equation

end GonalityDensity
