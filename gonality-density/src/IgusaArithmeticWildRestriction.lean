import IgusaArithmeticConstants

/-! # Restriction of the wild character to a smaller separable closure -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaOrdinaryScheme IgusaChartAction
open MonoidalCategory MonObj
open scoped PadicInt

namespace IgusaArithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {F L U : Type} [Field F] [Field L] [Field U] [IsSepClosed L] [IsSepClosed U]
    [Algebra F L] [Algebra F U] [Algebra L U] [IsScalarTower F L U]
variable (E : EllipticCurveGeom (Spec (.of F))) (p : ℕ) [Fact p.Prime]
    (hF : (p : Γ(Spec (.of F), ⊤)) = 0) (hOrd : IsGeometricallyOrdinary E p)
    (σ : L ≃ₐ[F] L) (τ : U ≃ₐ[F] U)
    (hστ : ∀ a : L, τ (algebraMap L U a) = algebraMap L U (σ a))

private abbrev specF (A B : Type) [Field A] [Field B] [Algebra A B] := Spec.map (CommRingCat.ofHom (algebraMap A B))

include hστ in
/-- The arithmetic scalar on the actual finite Verschiebung kernel is independent
of a compatible enlargement of the separably closed field of points. -/
theorem ordinaryVerschiebungAction_of_restriction (e : ℕ) :
    ordinaryVerschiebungAction E p hF e hOrd σ = ordinaryVerschiebungAction E p hF e hOrd τ := by
  cases e with
  | zero =>
    have : Subsingleton (ZMod (p^0))ˣ := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    let a := specF F L
    let b := specF F U
    let v := specF L U
    let uv : Over.mk b ⟶ Over.mk a := Over.homMk v (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, Spec.map_inj]
      ext c
      exact (IsScalarTower.algebraMap_apply F L U c).symm)
    obtain ⟨g⟩ := nonempty_arithmeticGeneratorPoints (L := L) E p hF hOrd n
    let x := g ≫ generatorIncl E p hF n
    let y := uv ≫ x
    have hc : verschiebungGaloisAction E p hF (n+1) τ y =
        uv ≫ verschiebungGaloisAction E p hF (n+1) σ x := by
      apply Over.OverMorphism.ext
      change Spec.map _ ≫ v ≫ x.left = v ≫ Spec.map _ ≫ x.left
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
      ext c
      exact hστ c
    rw [ordinaryVerschiebungAction_apply E p hF (n+1) hOrd τ y,
      ordinaryVerschiebungAction_apply E p hF (n+1) hOrd σ x, ← Category.assoc uv] at hc
    let Ω := AlgebraicClosure U
    let w := specF U Ω
    let wv : Over.mk (w ≫ b) ⟶ Over.mk b := Over.homMk w rfl
    have hgen : orderOf (wv ≫ y) = p^(n+1) := by
      apply (mem_generatorOpen_iff_orderOf E p hF (step_etale_of_isGeometricallyOrdinary E p hF hOrd)
        (w ≫ b) n (wv ≫ y)).mp
      exact (g.left (v (w (closedPoint Ω)))).property
    apply unit_eq_of_same_generator E p hF (n+1) (wv ≫ y) hgen
    simpa only [y,Category.assoc] using congrArg (fun z => wv ≫ z) hc.symm

include hστ in
/-- The restriction comparison at all finite levels identifies the p-adic wild characters. -/
theorem ordinaryVerschiebungPadicAction_of_restriction :
    ordinaryVerschiebungPadicAction E p hF hOrd σ = ordinaryVerschiebungPadicAction E p hF hOrd τ := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact congrArg Units.val ((ordinaryVerschiebungPadicAction_spec E p hF hOrd n σ).trans
    ((ordinaryVerschiebungAction_of_restriction E p hF hOrd σ τ hστ n).trans
      (ordinaryVerschiebungPadicAction_spec E p hF hOrd n τ).symm))

#print axioms ordinaryVerschiebungPadicAction_of_restriction
end
end IgusaArithmetic
