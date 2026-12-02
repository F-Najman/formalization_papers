import IgusaHasseLocalCompletion
import IgusaResidualDisc
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing

/-!
# The Igusa Eisenstein charts at completed full-level moduli stalks
-/

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IsLocalRing IgusaPrincipalMass IgusaPrimitiveChart

universe u

namespace IgusaHasseLocal

noncomputable section

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]

/-- At a rational point of the smooth full-level curve, the stalk is a DVR. -/
theorem fullLevelStalk_isDiscreteValuationRing
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (s : Spec (CommRingCat.of K) ⟶ fullLevelScheme K N)
    (hs : s ≫ (fullLevelSchemeOver K N hN hlevel).hom = 𝟙 _) :
    let A := (fullLevelScheme K N).presheaf.stalk (s (closedPoint K))
    ∃ (_ : IsDomain A), IsDiscreteValuationRing A := by
  let m : fullLevelScheme K N ⟶ Spec (CommRingCat.of K) :=
    (fullLevelSchemeOver K N hN hlevel).hom
  let x := s (closedPoint K)
  let A := (fullLevelScheme K N).presheaf.stalk x
  have hx : IsClosed {x} := isClosed_singleton_of_section hs
  have hsmooth := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq m 1).mp
    (fullLevelScheme_smooth K N hN hlevel)
  let _ : Smooth m := hsmooth.1
  let _ : IsRegularLocalRing A := isRegularLocalRing_stalk_of_smooth m x
  exact ⟨inferInstance, IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
    (hsmooth.2 x hx)⟩

/-- The completed stalk at a rational point of the smooth full-level curve is a DVR. -/
theorem fullLevelCompletedStalk_isDiscreteValuationRing
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (s : Spec (CommRingCat.of K) ⟶ fullLevelScheme K N)
    (hs : s ≫ (fullLevelSchemeOver K N hN hlevel).hom = 𝟙 _) :
    let A := (fullLevelScheme K N).presheaf.stalk (s (closedPoint K))
    let B := AdicCompletion (maximalIdeal A) A
    ∃ (_ : IsDomain B), IsDiscreteValuationRing B := by
  let A := (fullLevelScheme K N).presheaf.stalk (s (closedPoint K))
  let B := AdicCompletion (maximalIdeal A) A
  obtain ⟨hA, hDVR⟩ := fullLevelStalk_isDiscreteValuationRing hN hlevel s hs
  let _ : IsDomain A := hA
  let _ : IsDiscreteValuationRing A := hDVR
  exact ⟨inferInstance, inferInstance⟩

/-- The canonical residue field of the completed stalk at a K-rational full-level point. -/
def fullLevelCompletedStalk_residueFieldRingEquiv
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (s : Spec (CommRingCat.of K) ⟶ fullLevelScheme K N)
    (hs : s ≫ (fullLevelSchemeOver K N hN hlevel).hom = 𝟙 _) :
    let m : fullLevelScheme K N ⟶ Spec (CommRingCat.of K) :=
      (fullLevelSchemeOver K N hN hlevel).hom
    let _ : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K N hN hlevel
    let _ : Smooth m := SmoothOfRelativeDimension.smooth (n := 1) m
    let _ : IsLocallyNoetherian (fullLevelScheme K N) :=
      LocallyOfFiniteType.isLocallyNoetherian m
    let A := (fullLevelScheme K N).presheaf.stalk (s (closedPoint K))
    let B := AdicCompletion (maximalIdeal A) A
    ResidueField B ≃+* K := by
  dsimp only
  let m : fullLevelScheme K N ⟶ Spec (CommRingCat.of K) :=
    (fullLevelSchemeOver K N hN hlevel).hom
  letI : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K N hN hlevel
  letI : Smooth m := SmoothOfRelativeDimension.smooth (n := 1) m
  letI : IsLocallyNoetherian (fullLevelScheme K N) :=
    LocallyOfFiniteType.isLocallyNoetherian m
  let A := (fullLevelScheme K N).presheaf.stalk (s (closedPoint K))
  let B := AdicCompletion (maximalIdeal A) A
  let e := RingEquiv.ofBijective (ResidueField.map (algebraMap A B))
    (AdicCompletion.residueField_map_bijective A)
  exact e.symm.trans (residueFieldRingEquivOfSection hs)

/-- The completed moduli stalk has the characteristic of its ground field. -/
theorem fullLevelCompletedStalk_charP
    (p : ℕ) [CharP K p] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (s : Spec (CommRingCat.of K) ⟶ fullLevelScheme K N)
    (hs : s ≫ (fullLevelSchemeOver K N hN hlevel).hom = 𝟙 _) :
    let A := (fullLevelScheme K N).presheaf.stalk (s (closedPoint K))
    let B := AdicCompletion (maximalIdeal A) A
    CharP B p := by
  let x := s (closedPoint K)
  let A := (fullLevelScheme K N).presheaf.stalk x
  let B := AdicCompletion (maximalIdeal A) A
  obtain ⟨hD, -⟩ := fullLevelCompletedStalk_isDiscreteValuationRing hN hlevel s hs
  let _ : Nontrivial B := hD.toNontrivial
  let y : Spec (CommRingCat.of B) ⟶ fullLevelScheme K N :=
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (fullLevelScheme K N).fromSpecStalk x
  let m : fullLevelScheme K N ⟶ Spec (CommRingCat.of K) :=
    (fullLevelSchemeOver K N hN hlevel).hom
  let k := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (y ≫ m).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom
  let f : K →+* B := k.hom
  exact charP_of_injective_ringHom f.injective p

variable [IsAlgClosed K]

/-- The scheme comparison and the valuation invariants for the same level. -/
def HasRamifiedResidualChart {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (W : WeierstrassCurve R) [W.IsElliptic] (hR : (p : Γ(Spec (.of R), ⊤)) = 0)
    (n : ℕ) : Prop :=
  let g := primitive (verschiebungSeries W.formalGroup p) n
  Chart g ((p-1)*p^n) ∧ Nonempty
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing g)))) ≅
      Over.mk (IgusaPrimitiveDivisor.structureMap W.toEllipticCurveGeom p hR n))

/-- At a marked supersingular K-point, the actual residual Igusa divisor over the
completed full-level moduli stalk has the primitive Eisenstein chart at every level. -/
theorem exists_totally_ramified_chart_at_supersingular_point
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
      (op (EllObj.mk (Spec (CommRingCat.of K)) (𝟙 _) V.toEllipticCurveGeom))) :
    let x := (classifyFullLevel β) (closedPoint K)
    let A := (fullLevelScheme K N).presheaf.stalk x
    let B := AdicCompletion (maximalIdeal A) A
    let y : Spec (CommRingCat.of B) ⟶ fullLevelScheme K N :=
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (fullLevelScheme K N).fromSpecStalk x
    let _ : CharP B p := fullLevelCompletedStalk_charP p hN hlevel (classifyFullLevel β)
      (classifyFullLevel_comp_structure hN hlevel β)
    ∃ (W : WeierstrassCurve B) (hW : W.IsElliptic),
      let _ : W.IsElliptic := hW
      ∃ (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
        (op (EllObj.mk (Spec (CommRingCat.of B))
          (y ≫ (fullLevelSchemeOver K N hN hlevel).hom) W.toEllipticCurveGeom))),
        classifyFullLevel α = y ∧ Irreducible (hasseCoeff p W) ∧
        ∃ hB : (p : Γ(Spec (CommRingCat.of B), ⊤)) = 0, ∀ n : ℕ,
          HasRamifiedResidualChart p W hB n := by
  let m : fullLevelScheme K N ⟶ Spec (CommRingCat.of K) :=
    (fullLevelSchemeOver K N hN hlevel).hom
  let _ : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K N hN hlevel
  let _ : Smooth m := SmoothOfRelativeDimension.smooth (n := 1) m
  let _ : IsLocallyNoetherian (fullLevelScheme K N) :=
    LocallyOfFiniteType.isLocallyNoetherian m
  let s := classifyFullLevel β
  let x := s (closedPoint K)
  let A := (fullLevelScheme K N).presheaf.stalk x
  let B := AdicCompletion (maximalIdeal A) A
  let y : Spec (CommRingCat.of B) ⟶ fullLevelScheme K N :=
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (fullLevelScheme K N).fromSpecStalk x
  have hs : s ≫ m = 𝟙 _ := classifyFullLevel_comp_structure hN hlevel β
  obtain ⟨hD, hDVR⟩ := fullLevelCompletedStalk_isDiscreteValuationRing hN hlevel s hs
  let _ : IsDomain B := hD
  let _ : IsDiscreteValuationRing B := hDVR
  let e := fullLevelCompletedStalk_residueFieldRingEquiv hN hlevel s hs
  let _ : CharP (ResidueField B) p :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  let _ : CharP B p := fullLevelCompletedStalk_charP p hN hlevel s hs
  obtain ⟨W, hW, α, hα, hirr⟩ :=
    exists_hasse_uniformizer_at_supersingular_point p N hN hlevel V hss β
  let _ : W.IsElliptic := hW
  have hres : (W.map (residue B)).IsSupersingular p := by
    apply (WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero
      (W := W.map (residue B))).mpr
    change hasseCoeff p (W.map (residue B)) = 0
    rw [hasseCoeff_map, residue_eq_zero_iff, mem_maximalIdeal]
    exact hirr.not_isUnit
  let hB := Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of B)
  refine ⟨W, hW, α, hα, hirr, hB, fun n ↦ ?_⟩
  exact ⟨primitive_chart_of_supersingular W p hres hirr n,
    IgusaResidualDisc.residual_over_base p W hres hirr n⟩

/-- The underlying scheme of the primitive divisor in the completed modular family. -/
theorem exists_residual_chart_at_supersingular_point
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
      (op (EllObj.mk (Spec (CommRingCat.of K)) (𝟙 _) V.toEllipticCurveGeom))) :
    let x := (classifyFullLevel β) (closedPoint K)
    let A := (fullLevelScheme K N).presheaf.stalk x
    let B := AdicCompletion (maximalIdeal A) A
    let y : Spec (CommRingCat.of B) ⟶ fullLevelScheme K N :=
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (fullLevelScheme K N).fromSpecStalk x
    let _ : CharP B p := fullLevelCompletedStalk_charP p hN hlevel (classifyFullLevel β)
      (classifyFullLevel_comp_structure hN hlevel β)
    ∃ (W : WeierstrassCurve B) (hW : W.IsElliptic),
      let _ : W.IsElliptic := hW
      ∃ (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
        (op (EllObj.mk (Spec (CommRingCat.of B))
          (y ≫ (fullLevelSchemeOver K N hN hlevel).hom) W.toEllipticCurveGeom))),
        classifyFullLevel α = y ∧ Irreducible (hasseCoeff p W) ∧
        ∃ hB : (p : Γ(Spec (CommRingCat.of B), ⊤)) = 0, ∀ n : ℕ,
          Nonempty (Spec (CommRingCat.of (ChartRing (primitive
            (verschiebungSeries W.formalGroup p) n))) ≅
            (IgusaPrimitiveDivisor.primitiveIdeal W.toEllipticCurveGeom p hB n).subscheme) := by
  obtain ⟨W, hW, α, hα, hirr, hB, h⟩ :=
    exists_totally_ramified_chart_at_supersingular_point p hN hlevel V hss β
  refine ⟨W, hW, α, hα, hirr, hB, fun n => ?_⟩
  obtain ⟨e⟩ := (h n).2
  exact ⟨(Over.forget _).mapIso e⟩

#print axioms exists_totally_ramified_chart_at_supersingular_point

#print axioms fullLevelCompletedStalk_isDiscreteValuationRing
#print axioms fullLevelCompletedStalk_residueFieldRingEquiv
#print axioms exists_residual_chart_at_supersingular_point

end
end IgusaHasseLocal
