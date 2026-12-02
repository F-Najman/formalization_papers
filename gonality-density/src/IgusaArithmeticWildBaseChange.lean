import IgusaArithmeticWildRestriction
import IgusaArithmeticWildModuli

/-! # The wild arithmetic character after extending the field of definition -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaOrdinaryScheme IgusaChartAction IgusaAuxiliaryOrdinary
open IgusaTameCuspInertia IgusaGenericOrientation IgusaPrimitiveChart IgusaPrimitiveDivisor
open MonoidalCategory MonObj
open scoped PadicInt WeierstrassCurve
namespace IgusaArithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem units_eq_on_generator {S : Scheme} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
    (h : (p : Γ(S,⊤)) = 0) (hO : IsGeometricallyOrdinary E p) (n : ℕ)
    {U : Type} [Field U] (a : Spec (.of U) ⟶ S) (z : Over.mk a ⟶ Over.mk (generatorStructureMap E p h n))
    (u v : (ZMod (p^(n+1)))ˣ) (he : z.left ≫ (generatorUnit E p h n u).left =
      z.left ≫ (generatorUnit E p h n v).left) : u = v := by
  let Ω := AlgebraicClosure U
  let w := Spec.map (CommRingCat.ofHom (algebraMap U Ω))
  let t : Over.mk (w ≫ a) ⟶ Over.mk a := Over.homMk w rfl
  let x := t ≫ z ≫ generatorIncl E p h n
  have hx : orderOf x = p^(n+1) :=
    (mem_generatorOpen_iff_orderOf E p h (step_etale_of_isGeometricallyOrdinary E p h hO)
      (w ≫ a) n x).mp (z.left (w (closedPoint Ω))).property
  apply unit_eq_of_same_generator E p h (n+1) x hx
  have H : z ≫ generatorUnit E p h n u = z ≫ generatorUnit E p h n v := Over.OverMorphism.ext he
  simpa only [x,Category.assoc, generatorUnit_comp] using
    congrArg (fun f => t ≫ f ≫ generatorIncl E p h n) H

private theorem generatorProjection_unit {S B : Scheme} {a : S ⟶ B}
    {X : EllipticCurveGeom S} {Y : EllipticCurveGeom B} (P : FamilyPullback X Y a)
    (p : ℕ) [Fact p.Prime] (h : (p : Γ(B,⊤)) = 0)
    (hX : IsGeometricallyOrdinary X p) (hY : IsGeometricallyOrdinary Y p)
    (n : ℕ) (u : (ZMod (p^(n+1)))ˣ) :
    generatorProjection P p hY h n ≫ (generatorUnit Y p h n u).left =
      (generatorUnit X p (Scheme.natCast_eq_zero_of_hom a h) n u).left ≫ generatorProjection P p hY h n := by
  let h' := Scheme.natCast_eq_zero_of_hom a h
  let := isIso_fromGeneratorOpen X p h' hX n
  let := isIso_fromGeneratorOpen Y p h hY n
  have h₁ := congrArg Over.Hom.left (generatorToResidual_residualUnit Y p h n u)
  have h₂ := congrArg Over.Hom.left (generatorToResidual_residualUnit X p h' n u)
  apply (cancel_mono (fromGeneratorOpen Y p h n)).mp
  simp only [Over.comp_left] at h₁ h₂
  change fromGeneratorOpen Y p h n ≫ _ = _ ≫ fromGeneratorOpen Y p h n at h₁
  change fromGeneratorOpen X p h' n ≫ _ = _ ≫ fromGeneratorOpen X p h' n at h₂
  rw [Category.assoc,← h₁,← Category.assoc,generatorProjection_toPrimitive,
      Category.assoc, primitiveProjection_unit, ← Category.assoc (fromGeneratorOpen X p h' n),
      h₂,Category.assoc,Category.assoc,generatorProjection_toPrimitive]

variable {F G U : Type} [Field F] [Field G] [Field U] [IsSepClosed U]
    [Algebra F G] [Algebra F U] [Algebra G U] [IsScalarTower F G U]
variable (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP G p]
local notation "hF" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)
local notation "hG" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of G)
variable (h₀ : IsGeometricallyOrdinary W.toEllipticCurveGeom p)
    (h₁ : IsGeometricallyOrdinary (W⁄G).toEllipticCurveGeom p) (τ : U ≃ₐ[G] U)

/-- Extending the field of definition leaves the finite arithmetic wild scalar
unchanged on the subgroup fixing the new field. -/
theorem ordinaryVerschiebungAction_of_baseChange (e : ℕ) :
    ordinaryVerschiebungAction (W⁄G).toEllipticCurveGeom p hG e h₁ τ =
    ordinaryVerschiebungAction W.toEllipticCurveGeom p hF e h₀ (τ.restrictScalars F) := by
  cases e with
  | zero =>
    have : Subsingleton (ZMod (p^0))ˣ := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    let b := extBase (F := F) (L := G)
    let π := modelProjection (L := G) (W := W) (𝟙 (Spec (.of F)))
    let P : FamilyPullback (W⁄G).toEllipticCurveGeom W.toEllipticCurveGeom b :=
      ⟨π.total, π.isPullback, π.zero_total⟩
    let j := generatorProjection P p h₀ hF n
    let a := extBase (F := G) (L := U)
    let c := extBase (F := F) (L := U)
    let u := ordinaryVerschiebungAction (W⁄G).toEllipticCurveGeom p hG (n+1) h₁ τ
    let v := ordinaryVerschiebungAction W.toEllipticCurveGeom p hF (n+1) h₀ (τ.restrictScalars F)
    obtain ⟨z⟩ := nonempty_arithmeticGeneratorPoints (L := U) (W⁄G).toEllipticCurveGeom p hG h₁ n
    have hu := arithmeticGenerator_conjugate (W⁄G) (𝟙 (Spec (.of G))) n z h₁ τ
    have hcomp : a ≫ b = c := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, Spec.map_inj]; ext x
      exact (IsScalarTower.algebraMap_apply F G U x).symm
    let y : Over.mk c ⟶ Over.mk (generatorStructureMap W.toEllipticCurveGeom p hF n) :=
      Over.homMk (z.left ≫ j) (by
        change (z.left ≫ generatorProjection P p h₀ hF n) ≫ generatorStructureMap W.toEllipticCurveGeom p hF n = c
        have hz : z.left ≫ generatorStructureMap (W⁄G).toEllipticCurveGeom p hG n = a := Over.w z
        rw [Category.assoc, (generatorProjection_isPullback P p h₀ hF h₁ n).w, ← Category.assoc, hz, hcomp])
    have hv := arithmeticGenerator_conjugate W (𝟙 (Spec (.of F))) n y h₀ (τ.restrictScalars F)
    apply units_eq_on_generator W.toEllipticCurveGeom p hF h₀ n c y u v
    change (z.left ≫ j) ≫ _ = _
    rw [Category.assoc, generatorProjection_unit P p hF h₁ h₀ n u,
      ← Category.assoc, ← hu, Category.assoc]
    exact hv

/-- Equality of the actual p-adic wild characters on the base-change subgroup. -/
theorem ordinaryVerschiebungPadicAction_of_baseChange :
    ordinaryVerschiebungPadicAction (W⁄G).toEllipticCurveGeom p hG h₁ τ =
      ordinaryVerschiebungPadicAction W.toEllipticCurveGeom p hF h₀ (τ.restrictScalars F) := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact congrArg Units.val ((ordinaryVerschiebungPadicAction_spec _ p hG h₁ n τ).trans
    ((ordinaryVerschiebungAction_of_baseChange W p h₀ h₁ τ n).trans
      (ordinaryVerschiebungPadicAction_spec _ p hF h₀ n (τ.restrictScalars F)).symm))

#print axioms ordinaryVerschiebungPadicAction_of_baseChange
end
end IgusaArithmetic
