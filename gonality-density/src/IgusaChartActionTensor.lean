import IgusaChartActionBaseChange
import IgusaPrimitiveChartAffineBaseChange

/-! # The compatible tensor presentation of primitive chart transitions -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor
open scoped PowerSeries TensorProduct

namespace IgusaChartAction

noncomputable section

universe u

section Tensor

private def specRingEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : Spec (.of S) ≅ Spec (.of R)) : R ≃+* S :=
  ((Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso e.op ≪≫
    Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

private theorem specRingEquiv_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (e : Spec (.of S) ≅ Spec (.of R)) (f : T →+* R) (g : T →+* S)
    (h : e.hom ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) (x : T) :
    specRingEquiv e (f x) = g x := by
  let a := Scheme.ΓSpecIso (.of T)
  let b := Scheme.ΓSpecIso (.of R)
  let c := Scheme.ΓSpecIso (.of S)
  have he : CommRingCat.ofHom f ≫ b.inv ≫ e.hom.appTop ≫ c.hom = CommRingCat.ofHom g := by
    calc
      _ = a.inv ≫ ((Spec.map (CommRingCat.ofHom f)).appTop ≫ e.hom.appTop) ≫ c.hom := by
        simp only [Category.assoc, b, a, Scheme.ΓSpecIso_inv_naturality_assoc]
      _ = CommRingCat.ofHom g := by
        rw [← Scheme.Hom.comp_appTop, h, Scheme.ΓSpecIso_naturality]
        exact Iso.inv_hom_id_assoc a _
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

/-- A cartesian square of affine spectra identifies its upper ring with a tensor product,
with its two factor maps given by the actual projections of the square. -/
theorem exists_tensorEquiv_of_specPullback
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C]
    (b : B →+* D) (c : C →+* D)
    (H : IsPullback (Spec.map (CommRingCat.ofHom b)) (Spec.map (CommRingCat.ofHom c))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A C)))) :
    ∃ e : B ⊗[A] C ≃+* D,
      (∀ x : B, e (x ⊗ₜ[A] (1 : C)) = b x) ∧
      (∀ y : C, e ((1 : B) ⊗ₜ[A] y) = c y) := by
  let k := H.isoPullback ≪≫ pullbackSpecIso A B C
  have hb : k.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C))) =
      Spec.map (CommRingCat.ofHom b) := by
    simp [k, Category.assoc]
  have hc : k.hom ≫ Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : C →ₐ[A] (B ⊗[A] C)).toRingHom)) =
      Spec.map (CommRingCat.ofHom c) := by
    simp [k, Category.assoc]
  exact ⟨specRingEquiv k, specRingEquiv_comp k _ b hb, specRingEquiv_comp k _ c hc⟩

end Tensor


section Primitive

variable {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]
  [IsDomain D] [IsDiscreteValuationRing D] [IsAdicComplete (IsLocalRing.maximalIdeal D) D]
  {E : EllipticCurveGeom (Spec (.of A))} {E' : EllipticCurveGeom (Spec (.of D))}
  (P : FamilyPullback E' E (Spec.map (CommRingCat.ofHom (algebraMap A D))))
  {W : WeierstrassCurve D} [W.IsElliptic]
  (p : ℕ) [Fact p.Prime] [CharP D p] [CharP (IsLocalRing.ResidueField D) p]
  (hA : (p : Γ(Spec (.of A), ⊤)) = 0) (Q : PointedModel E' W)
  (hs : (W.map (IsLocalRing.residue D)).IsSupersingular p)
  (hh : Irreducible (PowerSeries.coeff (p - 1) W.formalGroup.invariantDifferential))

private abbrev hD : (p : Γ(Spec (.of D), ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom (Spec.map (CommRingCat.ofHom (algebraMap A D))) hA

private abbrev Cn (n : ℕ) := ChartRing (primitive (verschiebungSeries W.formalGroup p) n)

private abbrev Vn (n : ℕ) : Cn (W := W) p n →ₐ[D] Cn (W := W) p (n + 1) :=
  transition (verschiebungSeries W.formalGroup p)
    (constantCoeff_verschiebungSeries W.formalGroup p) n

/-- The actual global-function ring of the primitive divisor. -/
abbrev residualSections (n : ℕ) : Type u := Γ((primitiveIdeal E p hA n).subscheme, ⊤)

/-- The algebra of one level of residual global sections over the preceding level. -/
abbrev residualTransitionAlgebra (n : ℕ) :
    Algebra (residualSections (E := E) p hA n) (residualSections (E := E) p hA (n + 1)) :=
  (primitiveForget E p hA n).appTop.hom.toAlgebra

private abbrev chart (n : ℕ) := residualChartIso p (hD (D := D) p hA) Q hs hh n

/-- Pulling an actual primitive function back to the transverse chart. -/
def chartProjectionRingHom (n : ℕ) :
    residualSections (E := E) p hA n →+* Cn (W := W) p n :=
  (((chart p hA Q hs hh n).hom ≫ primitiveProjection P p hA n).appTop ≫
    (Scheme.ΓSpecIso _).hom).hom

private theorem chart_projection_Spec (n : ℕ)
    [IsAffine (primitiveIdeal E p hA n).subscheme] :
    (chart p hA Q hs hh n).hom ≫ primitiveProjection P p hA n ≫
        (primitiveIdeal E p hA n).subscheme.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (chartProjectionRingHom P p hA Q hs hh n)) := by
  let m := (chart p hA Q hs hh n).hom ≫ primitiveProjection P p hA n
  have H := (Scheme.isoSpec_hom_naturality m).symm
  rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp] at H
  exact (Category.assoc _ _ _).symm.trans H

/-- The actual finite local transition and its transverse formal chart form a cartesian
square on affine spectra. -/
theorem chartTransition_isPullback (n : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartProjectionRingHom P p hA Q hs hh (n + 1))))
      (Spec.map (CommRingCat.ofHom (Vn (W := W) p n).toRingHom))
      (Spec.map (primitiveForget E p hA n).appTop)
      (Spec.map (CommRingCat.ofHom (chartProjectionRingHom P p hA Q hs hh n))) := by
  let ℓ := (primitiveIdeal E p hA n).subscheme
  let u := (primitiveIdeal E p hA (n + 1)).subscheme
  obtain ⟨hl, _⟩ := finite_flat E p hA n
  obtain ⟨hu, _⟩ := finite_flat E p hA (n + 1)
  have : IsAffine ℓ := isAffine_of_isAffineHom (structureMap E p hA n)
  have : IsAffine u := isAffine_of_isAffineHom (structureMap E p hA (n + 1))
  let a := chart p hA Q hs hh n
  let b := chart p hA Q hs hh (n + 1)
  have H := primitiveForget_isPullback_baseChange P p hA n
  refine H.of_iso b.symm u.isoSpec a.symm ℓ.isoSpec ?_ ?_ ?_ ?_
  · rw [← chart_projection_Spec, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · have H' := residualChartIso_forget p (hD (D := D) p hA) Q hs hh n
    change Spec.map (CommRingCat.ofHom (Vn (W := W) p n).toRingHom) ≫ a.hom =
      b.hom ≫ primitiveForget E' p (hD (D := D) p hA) n at H'
    exact (calc
      primitiveForget E' p (hD (D := D) p hA) n ≫ a.inv =
          b.inv ≫ (b.hom ≫ primitiveForget E' p (hD (D := D) p hA) n) ≫ a.inv := by simp
      _ = b.inv ≫ Spec.map (CommRingCat.ofHom (Vn (W := W) p n).toRingHom) := by
        rw [← H', Category.assoc, Iso.hom_inv_id, Category.comp_id])
  · exact (Scheme.isoSpec_hom_naturality (primitiveForget E p hA n)).symm
  · have H' : a.hom ≫ primitiveProjection P p hA n ≫ ℓ.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (chartProjectionRingHom P p hA Q hs hh n)) :=
      chart_projection_Spec P p hA Q hs hh n
    exact (Iso.inv_hom_id_assoc a _).symm.trans (congrArg (a.inv ≫ ·) H')


/-- At each step the upper chart is the tensor product of the original upper algebra
with the lower chart. This identifies the maps from both factors. -/
theorem exists_chartTransition_tensorEquiv (n : ℕ) :
    let R := residualSections (E := E) p hA n
    let B := residualSections (E := E) p hA (n + 1)
    let C := Cn (W := W) p n
    let _ : Algebra R B := residualTransitionAlgebra (E := E) p hA n
    let _ : Algebra R C := (chartProjectionRingHom P p hA Q hs hh n).toAlgebra
    ∃ e : B ⊗[R] C ≃+* Cn (W := W) p (n + 1),
      (∀ x : B, e (x ⊗ₜ[R] (1 : C)) = chartProjectionRingHom P p hA Q hs hh (n + 1) x) ∧
      (∀ y : C, e ((1 : B) ⊗ₜ[R] y) = Vn (W := W) p n y) := by
  dsimp only
  let : Algebra (residualSections (E := E) p hA n) (residualSections (E := E) p hA (n + 1)) :=
    residualTransitionAlgebra (E := E) p hA n
  let : Algebra (residualSections (E := E) p hA n) (Cn (W := W) p n) :=
    (chartProjectionRingHom P p hA Q hs hh n).toAlgebra
  exact exists_tensorEquiv_of_specPullback _ _ (chartTransition_isPullback P p hA Q hs hh n)


/-- The algebra of the primitive divisor over the original affine base. -/
abbrev residualSectionsAlgebra (n : ℕ) : Algebra A (residualSections (E := E) p hA n) :=
  affineAlgebra (structureMap E p hA n)

private theorem chart_hom_over (n : ℕ) :
    (chart p hA Q hs hh n).hom ≫ structureMap E' p (hD (D := D) p hA) n =
      Spec.map (CommRingCat.ofHom (algebraMap D (Cn (W := W) p n))) := by
  change (chart p hA Q hs hh n).hom ≫ _ ≫ _ = _
  rw [← Category.assoc, residualChartIso_hom_ι, Category.assoc, PointedModel.point_over,
    ← Spec.map_comp]
  rfl

/-- On spectra, the map to the chart is the base change along the original affine base. -/
theorem chartProjection_isPullback (n : ℕ) :
    let _ : Algebra A (residualSections (E := E) p hA n) := residualSectionsAlgebra (E := E) p hA n
    IsPullback (Spec.map (CommRingCat.ofHom (chartProjectionRingHom P p hA Q hs hh n)))
      (Spec.map (CommRingCat.ofHom (algebraMap D (Cn (W := W) p n))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (residualSections (E := E) p hA n))))
      (Spec.map (CommRingCat.ofHom (algebraMap A D))) := by
  dsimp only
  let : Algebra A (residualSections (E := E) p hA n) := residualSectionsAlgebra (E := E) p hA n
  let X := (primitiveIdeal E p hA n).subscheme
  obtain ⟨hf, _⟩ := finite_flat E p hA n
  have : IsAffine X := isAffine_of_isAffineHom (structureMap E p hA n)
  let a := chart p hA Q hs hh n
  have H := primitiveProjection_isPullback P p hA n
  refine H.of_iso a.symm X.isoSpec (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · have H' : a.hom ≫ primitiveProjection P p hA n ≫ X.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (chartProjectionRingHom P p hA Q hs hh n)) :=
      chart_projection_Spec P p hA Q hs hh n
    exact (Iso.inv_hom_id_assoc a _).symm.trans (congrArg (a.inv ≫ ·) H')
  · change structureMap E' p (hD (D := D) p hA) n ≫ 𝟙 _ = a.inv ≫ _
    rw [Category.comp_id, ← chart_hom_over p hA Q hs hh n, Iso.inv_hom_id_assoc]
  · have hs' := affineAlgebra_spec (structureMap E p hA n)
    exact (Category.comp_id _).trans hs'.symm
  · simp

/-- The chart over the test DVR is the tensor product of the original primitive functions
with the test DVR, with both inclusions identified. -/
theorem exists_chartProjection_tensorEquiv (n : ℕ) :
    let R := residualSections (E := E) p hA n
    let _ : Algebra A R := residualSectionsAlgebra (E := E) p hA n
    ∃ e : R ⊗[A] D ≃+* Cn (W := W) p n,
      (∀ x : R, e (x ⊗ₜ[A] (1 : D)) = chartProjectionRingHom P p hA Q hs hh n x) ∧
      (∀ d : D, e ((1 : R) ⊗ₜ[A] d) = algebraMap D (Cn (W := W) p n) d) := by
  dsimp only
  let : Algebra A (residualSections (E := E) p hA n) := residualSectionsAlgebra (E := E) p hA n
  exact exists_tensorEquiv_of_specPullback _ _ (chartProjection_isPullback P p hA Q hs hh n)

/-- Faithful flatness of the test DVR gives faithful flatness of the chart over the original
primitive divisor. -/
theorem chartProjection_faithfullyFlat (n : ℕ) [Module.FaithfullyFlat A D] :
    let _ : Algebra (residualSections (E := E) p hA n) (Cn (W := W) p n) :=
      (chartProjectionRingHom P p hA Q hs hh n).toAlgebra
    Module.FaithfullyFlat (residualSections (E := E) p hA n) (Cn (W := W) p n) := by
  dsimp only
  let R := residualSections (E := E) p hA n
  let C := Cn (W := W) p n
  let : Algebra A R := residualSectionsAlgebra (E := E) p hA n
  let : Algebra R C := (chartProjectionRingHom P p hA Q hs hh n).toAlgebra
  obtain ⟨e, he, _⟩ := exists_chartProjection_tensorEquiv P p hA Q hs hh n
  let e' : (R ⊗[A] D) ≃ₐ[R] C := { e with commutes' := he }
  exact Module.FaithfullyFlat.of_linearEquiv R (R ⊗[A] D) e'.symm.toLinearEquiv

end Primitive

end
end IgusaChartAction
