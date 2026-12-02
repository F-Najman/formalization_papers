import DensityMordellLangGraphComponentCorrespondence
import DensityMordellLangGraphCenter
import DensityMordellLangUniformCenterFreeNormalization
import DensityMordellLangProjectiveHeightSelectedRows
import DensityMordellLangPureCutConeDimensions

/-! # Exact monomial tests on components in their original projective coordinates -/

namespace GonalityDensity

open MvPolynomial Finset Height Matrix

set_option maxHeartbeats 850000 in
/-- Uniform row heights for exact tests on the original homogeneous component.
The normalization, graph fibre and its selected residue field are all
constructed from the cutting equations. Word lengths may grow arbitrarily. -/
theorem exists_uniform_original_cone_word_test {k σ ι : Type*}
    [Field k] [NumberField k] [Fintype σ] [Fintype ι] (r D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ι → MvPolynomial σ k,
      (∀ i, ∃ d ≤ D, (F i).IsHomogeneous d) →
      let I := Ideal.span (Set.range F)
      ringKrullDim (MvPolynomial σ k ⧸ I) = r →
      ∀ p : Ideal (MvPolynomial σ k), ∀ [p.IsPrime], I ≤ p →
      ringKrullDim (MvPolynomial σ k ⧸ p) = r →
      ∀ {J : Type*} [Fintype J] (w : J → List σ) (s : ℕ), (∀ j, (w j).length = s) →
      ∃ (m : Type) (_ : Fintype m) (M : Matrix m J k),
        (∀ l, logHeightAff (M.row l) ≤ (s+2)*C*(1+∑ i, (F i).logHeight)) ∧
        ∀ c : J → k, M *ᵥ c = 0 ↔
          (∑ j, c j • ((w j).map (X : σ → MvPolynomial σ k)).prod) ∈ p := by
  classical
  obtain ⟨B,hNorm⟩ := exists_uniform_centerFree_normalization_by_degree_cap
    (k:=k) (σ:=σ) (ι:=ι) D r
  obtain ⟨C,hC,hRows⟩ := exists_uniform_homogeneous_selected_rows_of_projective_cut_height
    (k:=k) (σ:=σ) (ι:=ι ⊕ Fin r) (r:=r) (max D 1)
  let Z := Fin r → σ → Fin (B+1)
  let L (a : Z) := projectionLinearForm (fun i j ↦ ((a i j).val : k))
  let extra (a : Z) := ∑ j : Fin r, (rename (τ:=σ ⊕ Fin r) Sum.inl (L a j) - X (Sum.inr j : σ ⊕ Fin r)).logHeight
  obtain ⟨T,hT⟩ := Finite.bddAbove_range extra
  let V := max 0 T
  have hV : 0 ≤ V := le_max_left _ _
  refine ⟨C*(1+V),mul_nonneg hC (by linarith),?_⟩
  intro F hF I hdim p _ hp hpd J _ w s hw
  obtain ⟨a,ha,hfin,_,hcenter⟩ := hNorm F hF (fun e ↦ (inferInstance : p.IsPrime).ne_top (top_unique (e ▸ hp))) hdim
  let z : Z := fun i j ↦ ⟨a i j,Nat.lt_succ_of_le (ha i j)⟩
  let l := L z
  let G := projectionGraphCuts F l
  let H := ∑ i, (F i).logHeight
  have hH : 0 ≤ H := sum_nonneg fun i _ ↦ MvPolynomial.logHeight_nonneg _
  have hGH : ∑ i, (G i).logHeight ≤ H+V := by
    rw [Fintype.sum_sum_type]
    have hF' (i : ι) : (G (.inl i)).logHeight = (F i).logHeight :=
      logHeight_rename _ Sum.inl_injective
    simp only [hF']
    exact add_le_add (le_rfl : H ≤ H) ((hT (Set.mem_range_self z)).trans (le_max_right _ _))
  choose d hd hf using hF
  let e : ι ⊕ Fin r → ℕ := Sum.elim d (fun _ ↦ 1)
  have he (i) : e i ≤ max D 1  := by
    cases i with
    | inl t => exact (hd t).trans (le_max_left _ _)
    | inr _ => exact le_max_right _ _
  have hl (i : Fin r) : (l i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro b _
    exact (isHomogeneous_X k b).C_mul _
  have hc : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      (Ideal.span (Set.range (fun j ↦ homogeneousProjectionCenterCut (G j)))).radical := by
    rw [projectionGraphCut_center]
    exact hcenter
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  let E := Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K:=K) (G j)))
  let A := MvPolynomial σ K ⧸ E
  let g := ((Ideal.Quotient.mkₐ k I).comp (aeval l)).toRingHom
  let f := (Ideal.Quotient.factor hp).comp g
  have hf' : f.Finite := (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hp)).comp hfin
  have hR : ringKrullDim R = r := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
    simp
  let : FiniteRingKrullDim R := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hR
  let : Module.Finite K A := moduleFinite_projectionGraphCuts F l hdim.le
  obtain ⟨q,hq⟩ := exists_graph_generic_component F l p hp
    (RingHom.injective_of_isIntegral_of_ringKrullDim_le f hf'.to_isIntegral (by rw [hR,hpd]))
  let w' (j : J) := (w j).map (Sum.inl : σ → σ ⊕ Fin r)
  obtain ⟨m,hm,M,hM,hEq⟩ := hRows e he G (projectionGraphCuts_homogeneous F l d hf hl)
    hc q w' s (fun j ↦ by simpa [w'] using hw j)
  let ψ : MvPolynomial σ k →ₐ[k] A := ((Ideal.Quotient.mkₐ K E).restrictScalars k).comp
    (MvPolynomial.mapAlgHom ((Algebra.ofId k K) : k →ₐ[k] K))
  let x (i : σ) : A := Ideal.Quotient.mk E (X i)
  have hx (i : σ) : ψ (X i) = x i := by
    change Ideal.Quotient.mk E (MvPolynomial.map (algebraMap k K) (X i)) = _
    rw [map_X]
  refine ⟨m,hm,M,fun t ↦ (hM t).trans ?_,fun c ↦ ?_⟩
  · have hB : 1 + ∑ i, (G i).logHeight ≤ (1+V)*(1+H) := by
      nlinarith [mul_nonneg hV hH]
    calc _ ≤ (s+2)*C*((1+V)*(1+H)) := mul_le_mul_of_nonneg_left hB (by positivity)
         _ = _ := by ring
  · let P := ∑ j, c j • ((w j).map (X : σ → MvPolynomial σ k)).prod
    rw [hEq,Ideal.Quotient.eq_zero_iff_mem,← hq P]
    simp only [w',List.map_map]
    change (∑ j, algebraMap R K (MvPolynomial.C (c j)) • ((w j).map x).prod ∈ q.asIdeal) ↔ ψ P ∈ q.asIdeal
    have hc' (j : J) : algebraMap R K (MvPolynomial.C (c j)) = algebraMap k K (c j) :=
      (IsScalarTower.algebraMap_apply k R K _).symm
    rw [show ψ P = ∑ j, c j • ((w j).map x).prod by
      simp only [P,map_sum,map_smul,map_list_prod,List.map_map]
      congr 1
      funext j
      rw [show (ψ ∘ X : σ → A) = x from funext hx]]
    simp_rw [hc',algebraMap_smul]

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_original_cone_word_test
