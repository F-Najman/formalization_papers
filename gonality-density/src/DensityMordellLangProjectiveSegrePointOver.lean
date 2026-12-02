import DensityMordellLangProjectiveSegrePoint

/-! # Coordinates of the Segre embedding on rational points -/

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization MvPolynomial TopologicalSpace
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι σ : Type u}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PGrad[" α "]" => MvPolynomial.homogeneousSubmodule α k
local notation "structureMap[" α "]" => Proj.toSpecCoeff PGrad[α]

private theorem degreeOneOver {α : Type u} (i : α) : (X i : MvPolynomial α k) ∈ (PGrad[α]) 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)

private theorem irrelevant_evalOver {α : Type u} (v : α → L) (hv : v ≠ 0) :
    (HomogeneousIdeal.irrelevant (PGrad[α])).toIdeal.map ((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom) = ⊤ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hx : (X i : MvPolynomial α k) ∈ (HomogeneousIdeal.irrelevant (PGrad[α])).toIdeal := by
    rw [irrelevant_eq_span_X]
    exact Ideal.subset_span (Set.mem_range_self i)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem ((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom) hx) (by
    simpa using isUnit_iff_ne_zero.mpr hi)

private def normalizedChartEvalOver {α : Type u} (v : α → L) {i : α} (hi : v i = 1) :
    Away (PGrad[α]) (X i) →ₐ[k] L where
  toRingHom := Away.lift (PGrad[α]) ((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom)
    ((show (aeval v : MvPolynomial α k →ₐ[k] L) (X i) = 1 by simpa using hi) ▸ isUnit_one)
  commutes' a := by
    have he : (aeval v : MvPolynomial α k →ₐ[k] L) (X i) = 1 := by simpa using hi
    have h := DFunLike.congr_fun (((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom).lift_comp_aeval_awayXRatio i he) (C a)
    change Away.lift PGrad[α] ((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom) _ (algebraMap k (Away PGrad[α] (X i)) a) = algebraMap k L a
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C, Algebra.algebraMap_self] using h

private theorem normalizedChartEvalOver_awayXRatio {α : Type u} (v : α → L) {i : α}
    (hi : v i = 1) (j : α) :
    normalizedChartEvalOver (k := k) v hi (TauCeti.MvPolynomial.awayXRatio i j) = v j := by
  have he : (aeval v : MvPolynomial α k →ₐ[k] L) (X i) = 1 := by simpa using hi
  have h := DFunLike.congr_fun (((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom).lift_comp_aeval_awayXRatio i he) (X j)
  change Away.lift PGrad[α] ((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom) _ (TauCeti.MvPolynomial.awayXRatio i j) = _
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X] using h

private theorem polynomialProjectivePointOver_eq_normalizedChart {α : Type u} (v : α → L)
    (hv : v ≠ 0) {i : α} (hi : v i = 1) :
    polynomialProjectivePointOver (k := k) v hv =
      Spec.map (CommRingCat.ofHom (normalizedChartEvalOver (k := k) v hi).toRingHom) ≫
        Proj.awayι (PGrad[α]) (X i) (degreeOneOver i) one_pos := by
  unfold polynomialProjectivePointOver normalizedChartEvalOver
  exact Proj.fromOfGlobalSections_Spec_eq_awayLift ((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom) (irrelevant_evalOver (k := k) v hv)
    one_pos (degreeOneOver i) (by simp [hi])

set_option backward.isDefEq.respectTransparency false in
/-- Rescaling a nonzero vector by a nonzero scalar preserves the scheme point. -/
theorem polynomialProjectivePointOver_smul {α : Type u} (v : α → L) (hv : v ≠ 0) (c : L) (hc : c ≠ 0)
    (hcv : c • v ≠ 0) : polynomialProjectivePointOver (k := k) (c • v) hcv = polynomialProjectivePointOver (k := k) v hv := by
  let ψ := (Scheme.ΓSpecIso (.of L)).inv.hom
  let u := Units.map ψ.toMonoidHom (Units.mk0 c hc)
  have h n (f : MvPolynomial α k) (hf : f ∈ PGrad[α] n) :
      (ψ.comp (aeval (c • v) : MvPolynomial α k →ₐ[k] L).toRingHom) f = (u : Γ(Spec (.of L), ⊤)) ^ n *
        (ψ.comp (aeval v : MvPolynomial α k →ₐ[k] L).toRingHom) f := by
    change ψ ((aeval (c • v) : MvPolynomial α k →ₐ[k] L) f) = _
    rw [(MvPolynomial.mem_homogeneousSubmodule _ _).mp hf |>.aeval_smul_of_algebra]
    simp [u, map_mul]
  exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling PGrad[α] _ _ u h
    (by rw [← Ideal.map_map, irrelevant_evalOver (k := k) v hv, Ideal.map_top])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
theorem polynomialProjectivePointOver_segre_of_normalized
    (v : ι → L) (w : σ → L) (hv : v ≠ 0) (hw : w ≠ 0)
    {i : ι} {j : σ} (hvi : v i = 1) (hwj : w j = 1) (hu : (fun s : ι × σ ↦ v s.1 * w s.2) ≠ 0)
    (hbase : polynomialProjectivePointOver (k := k) v hv ≫ structureMap[ι] =
      polynomialProjectivePointOver (k := k) w hw ≫ structureMap[σ]) :
    pullback.lift (polynomialProjectivePointOver (k := k) v hv) (polynomialProjectivePointOver (k := k) w hw)
      hbase ≫ Proj.segre k =
      polynomialProjectivePointOver (k := k) (fun s : ι × σ ↦ v s.1 * w s.2) hu := by
  let f := normalizedChartEvalOver (k := k) v hvi
  let g := normalizedChartEvalOver (k := k) w hwj
  let t := Algebra.TensorProduct.lift f g (fun a b ↦ Commute.all _ _)
  let p := TauCeti.AlgebraicGeometry.tensorProductChart
    (IsPullback.of_hasPullback (structureMap[ι]) (structureMap[σ]))
    (iA := Proj.awayι (PGrad[ι]) (X i) (degreeOneOver i) one_pos)
    (iB := Proj.awayι (PGrad[σ]) (X j) (degreeOneOver j) one_pos)
    (iC := 𝟙 _) (by rw [Category.comp_id, Proj.awayι_toSpecCoeff])
    (by rw [Category.comp_id, Proj.awayι_toSpecCoeff])
  have hP : pullback.lift (polynomialProjectivePointOver (k := k) v hv) (polynomialProjectivePointOver (k := k) w hw)
      hbase = Spec.map (CommRingCat.ofHom t.toRingHom) ≫ p := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, TauCeti.AlgebraicGeometry.tensorProductChart_fst,
        polynomialProjectivePointOver_eq_normalizedChart v hv hvi, ← Spec.map_comp_assoc]
      congr 2
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change f a = t (a ⊗ₜ[k] 1)
      simp [t]
    · rw [pullback.lift_snd, Category.assoc, TauCeti.AlgebraicGeometry.tensorProductChart_snd,
        polynomialProjectivePointOver_eq_normalizedChart w hw hwj, ← Spec.map_comp_assoc]
      congr 2
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      change g b = t (1 ⊗ₜ[k] b)
      simp [t]
  have huv : (fun s : ι × σ ↦ v s.1 * w s.2) (i, j) = 1 := by simp [hvi, hwj]
  rw [hP, Category.assoc, Proj.tensorProductChart_segre,
    polynomialProjectivePointOver_eq_normalizedChart _ hu huv, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  change t.toRingHom.comp (Away.lift (PGrad[(ι × σ)]) (Proj.segreTensorEval k i j).toRingHom _) =
    (normalizedChartEvalOver (fun s : ι × σ ↦ v s.1 * w s.2) huv).toRingHom
  rw [RingHom.comp_homogeneousLocalizationAwayLift]
  have hEval : t.toRingHom.comp (Proj.segreTensorEval k i j).toRingHom =
      (aeval (fun s : ι × σ ↦ v s.1 * w s.2) : MvPolynomial (ι × σ) k →ₐ[k] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change t ((Proj.segreTensorEval k i j) (C a)) = _
      change t ((Proj.segreTensorEval k i j) (algebraMap k (MvPolynomial (ι × σ) k) a)) =
        (aeval (fun s : ι × σ ↦ v s.1 * w s.2) : MvPolynomial (ι × σ) k →ₐ[k] L).toRingHom (C a)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    · rintro ⟨r, s⟩
      change t ((Proj.segreTensorEval k i j) (X (r, s))) = _
      simp [t, f, g, normalizedChartEvalOver_awayXRatio]
  unfold normalizedChartEvalOver
  congr 1


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The scheme-level Segre morphism has the usual pairwise product coordinates at every
point over a field extension. -/
theorem polynomialProjectivePointOver_segre
    (v : ι → L) (w : σ → L) (hv : v ≠ 0) (hw : w ≠ 0)
    (hu : (fun s : ι × σ ↦ v s.1 * w s.2) ≠ 0)
    (hbase : polynomialProjectivePointOver (k := k) v hv ≫ structureMap[ι] =
      polynomialProjectivePointOver (k := k) w hw ≫ structureMap[σ]) :
    pullback.lift (polynomialProjectivePointOver (k := k) v hv) (polynomialProjectivePointOver (k := k) w hw)
      hbase ≫ Proj.segre k =
      polynomialProjectivePointOver (k := k) (fun s : ι × σ ↦ v s.1 * w s.2) hu := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  change v i ≠ 0 at hi
  change w j ≠ 0 at hj
  let v₀ := (v i)⁻¹ • v
  let w₀ := (w j)⁻¹ • w
  have hvi : v₀ i = 1 := inv_mul_cancel₀ hi
  have hwj : w₀ j = 1 := inv_mul_cancel₀ hj
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (hvi.symm.trans (congrFun h i))
  have hw₀ : w₀ ≠ 0 := fun h ↦ one_ne_zero (hwj.symm.trans (congrFun h j))
  have hu₀ : (fun s : ι × σ ↦ v₀ s.1 * w₀ s.2) ≠ 0 := by
    apply Function.ne_iff.mpr
    exact ⟨(i, j), by simp [hvi, hwj]⟩
  have hScale : (fun s : ι × σ ↦ v₀ s.1 * w₀ s.2) =
      ((v i)⁻¹ * (w j)⁻¹) • (fun s : ι × σ ↦ v s.1 * w s.2) := by
    ext s
    simp only [v₀, w₀, Pi.smul_apply, smul_eq_mul]
    ring
  have h₁ : polynomialProjectivePointOver (k := k) v₀ hv₀ = polynomialProjectivePointOver (k := k) v hv :=
    polynomialProjectivePointOver_smul (k := k) v hv _ (inv_ne_zero hi) hv₀
  have h₂ : polynomialProjectivePointOver (k := k) w₀ hw₀ = polynomialProjectivePointOver (k := k) w hw :=
    polynomialProjectivePointOver_smul (k := k) w hw _ (inv_ne_zero hj) hw₀
  have h₃ : polynomialProjectivePointOver (k := k)
      (fun s : ι × σ ↦ v₀ s.1 * w₀ s.2) hu₀ =
      polynomialProjectivePointOver (k := k) (fun s : ι × σ ↦ v s.1 * w s.2) hu := by
    revert hu₀
    rw [hScale]
    intro h
    exact polynomialProjectivePointOver_smul _ hu _
      (mul_ne_zero (inv_ne_zero hi) (inv_ne_zero hj)) h
  have hn := polynomialProjectivePointOver_segre_of_normalized v₀ w₀ hv₀ hw₀ hvi hwj hu₀
    (by rwa [h₁, h₂])
  rw [h₃] at hn
  have hp : pullback.lift (polynomialProjectivePointOver (k := k) v₀ hv₀)
      (polynomialProjectivePointOver (k := k) w₀ hw₀) (by rwa [h₁, h₂]) =
      pullback.lift (polynomialProjectivePointOver (k := k) v hv)
        (polynomialProjectivePointOver (k := k) w hw) hbase := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd, h₁, h₂]
  rwa [hp] at hn

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Every point over an extension field of polynomial projective space is represented by a nonzero
coordinate vector, normalized to one in a chart containing the point. -/
theorem exists_polynomialProjectivePointOver_of_hom
    {α : Type u} (p : Spec (.of L) ⟶ Proj PGrad[α])
    (hp : p ≫ structureMap[α] = Spec.algebraMap k L) :
    ∃ (v : α → L) (hv : v ≠ 0), polynomialProjectivePointOver (k := k) v hv = p := by
  let u := p (IsLocalRing.closedPoint L)
  have hTop := Proj.iSup_basicOpen_eq_top PGrad[α] (MvPolynomial.X : α → MvPolynomial α k)
    (MvPolynomial.irrelevant_eq_span_X α k).le
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hTop.ge (show u ∈ (⊤ : (Proj PGrad[α]).Opens) from trivial))
  let j := Proj.awayι PGrad[α] (MvPolynomial.X i) (degreeOneOver i) one_pos
  have hj : IsOpenImmersion j := inferInstance
  have hRange : Set.range p ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]
    change u ∈ j.opensRange
    rw [Proj.opensRange_awayι]
    exact hi
  let q := IsOpenImmersion.lift j p hRange
  have hq : q ≫ j = p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective q
  have hφk : φ.hom.comp (algebraMap k (Away PGrad[α] (MvPolynomial.X i))) = algebraMap k L := by
    have h : Spec.map φ ≫ Spec.algebraMap k (Away PGrad[α] (MvPolynomial.X i)) = Spec.algebraMap k L := by
      have hJ : j ≫ Proj.toSpecCoeff PGrad[α] = Spec.algebraMap k (Away PGrad[α] (MvPolynomial.X i)) :=
        Proj.awayι_toSpecCoeff PGrad[α] (degreeOneOver i) one_pos
      rw [hφ, ← hJ, ← Category.assoc, hq, hp]
    rw [← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let r := TauCeti.MvPolynomial.awayXRatio (R := k) i
  let v := fun b ↦ φ.hom (r b)
  have hvi : v i = 1 := by simp [v, r, TauCeti.MvPolynomial.awayXRatio_self]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (hvi.symm.trans (congrFun h i))
  have hEvalOne : (aeval v : MvPolynomial α k →ₐ[k] L) (MvPolynomial.X i) = 1 := by simpa using hvi
  have hEval : φ.hom.comp (MvPolynomial.aeval r).toRingHom = (aeval v : MvPolynomial α k →ₐ[k] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      exact DFunLike.congr_fun hφk a
    · intro j
      simp [v]
  have hGen : Function.Surjective (MvPolynomial.aeval r) :=
    MvPolynomial.aeval_surjective_iff_adjoin_range_eq_top.mpr (TauCeti.MvPolynomial.adjoin_range_awayXRatio i)
  let ψ := Away.lift PGrad[α] ((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom) (hEvalOne ▸ isUnit_one)
  have hψ : ψ = φ.hom := by
    apply RingHom.ext
    intro y
    obtain ⟨q, rfl⟩ := hGen y
    exact (DFunLike.congr_fun (((aeval v : MvPolynomial α k →ₐ[k] L).toRingHom).lift_comp_aeval_awayXRatio i hEvalOne) q).trans
      (DFunLike.congr_fun hEval q).symm
  refine ⟨v, hv, ?_⟩
  rw [polynomialProjectivePointOver_eq_normalizedChart v hv hvi]
  change Spec.map (CommRingCat.ofHom ψ) ≫ j = p
  rw [hψ, CommRingCat.ofHom_hom, hφ, hq]

end
end GonalityDensity

#print axioms GonalityDensity.polynomialProjectivePointOver_segre

#print axioms GonalityDensity.exists_polynomialProjectivePointOver_of_hom
