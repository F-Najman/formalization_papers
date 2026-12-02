import SectionFiveExtension
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-! The curve and marking over the residue field of a closed noncuspidal modular point. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open WeierstrassCurve.UniversalTate TauCeti.AlgebraicGeometry.UniversalTate
open SporadicIsogenyDescent RationalYOneCompactification
open scoped Classical

namespace Remark61ClosedInput
noncomputable section

variable {N : ℕ}

local instance (N : ℕ) : (rationalYOne N).Over (Spec (.of ℚ)) :=
  ⟨rationalStructureMap N⟩

/-- The residue field of a rational modular point, with its canonical ℚ-algebra. -/
abbrev PointField (x : rationalYOne N) := (rationalYOne N).residueField x

private theorem finrank_eq_of_ratAlgebra (K : Type) [Field K] (A B : Algebra ℚ K) :
    @Module.finrank ℚ K _ _ A.toModule = @Module.finrank ℚ K _ _ B.toModule := by
  rw [Subsingleton.elim A B]

/-- The residue degree of the modular open is the degree of the point's field. -/
theorem finrank_eq_open_degree (x : rationalYOne N) [Algebra ℚ (PointField x)] :
    Module.finrank ℚ (PointField x) = (rationalStructureMap N).residueDegree x := by
  calc
    _ = @Module.finrank ℚ (PointField x) _ _
        (Scheme.residueFieldBaseAlgebra ℚ (rationalYOne N) x).toModule :=
      finrank_eq_of_ratAlgebra _ _ _
    _ = _ := ((rationalStructureMap N).residueDegree_eq_finrank x).symm

/-- The field of a closed point of the fine modular open is a number field. -/
theorem numberField (hN : 4 ≤ N) {x : rationalYOne N} (hx : IsClosed ({x} : Set (rationalYOne N))) :
    NumberField (PointField x) := by
  have := smoothDimension_rationalYOne N hN
  have := SmoothOfRelativeDimension.smooth 1 (rationalStructureMap N)
  have hd := (rationalStructureMap N).residueDegree_ne_zero_of_isClosed hx
  let : CharZero (PointField x) :=
    charZero_of_injective_ringHom (algebraMap ℚ (PointField x)).injective
  let : FiniteDimensional ℚ (PointField x) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (fun hz ↦ hd ((finrank_eq_open_degree x) ▸ hz)))
  exact ⟨⟩

/-- The open immersion into the proper modular curve preserves the point's degree. -/
theorem finrank_eq_compact_degree (hN : 4 ≤ N) (x : rationalYOne N)
    [Algebra ℚ (PointField x)] :
    Module.finrank ℚ (PointField x) =
      (SectionFive.curve N hN ↘ Spec (.of ℚ)).residueDegree (SectionFive.inclusion N hN x) := by
  let := SectionFive.rationalOpenIntegral N hN
  let i := SectionFive.inclusion N hN
  let c := SectionFive.curve N hN ↘ Spec (.of ℚ)
  have h := Scheme.Hom.residueDegree_comp i c x
  have hcomp : i ≫ c = rationalStructureMap N := openToNormalizedCurve_comp N hN
  rw [hcomp, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks i x, mul_one] at h
  exact (finrank_eq_open_degree x).trans h

private abbrev fieldPoint (x : rationalYOne N) := (rationalYOne N).fromSpecResidueField x

private def coefficients (x : rationalYOne N) : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* PointField x :=
  (Spec.preimage (fieldPoint x ≫ prod.snd ≫ yOneι N)).hom

/-- The Tate normal form classified by the modular point over its actual residue field. -/
def pointCurve (x : rationalYOne N) : WeierstrassCurve (PointField x) :=
  tateNormalForm (coefficients x curveULift.a₁) (coefficients x curveULift.a₃)

instance pointCurve_isElliptic (x : rationalYOne N) : (pointCurve x).IsElliptic := by
  rw [pointCurve, ← map_curveULift]
  infer_instance

private theorem b_ne_zero (x : rationalYOne N) : coefficients x curveULift.a₃ ≠ 0 :=
  (isUnit_of_isUnit_tateNormalForm_Δ (pointCurve x).isUnit_Δ).ne_zero

/-- The point with affine coordinates (0,0) on the specialized Tate curve. -/
def markedPoint (x : rationalYOne N) : (pointCurve x).toAffine.Point :=
  .some 0 0 (nonsingular_tateNormalForm_zero _ (b_ne_zero x))

/-- The residue-field marking has exact order equal to the modular level. -/
theorem markedPoint_order (hN : 4 ≤ N) (x : rationalYOne N) :
    addOrderOf (markedPoint x) = N := by
  let : NeZero N := ⟨by omega⟩
  have h := (exists_comp_yOneι_eq_SpecMap_iff (coefficients x) N).mp
    ⟨fieldPoint x ≫ prod.snd, by simp [coefficients, Category.assoc]⟩
  obtain ⟨hb, hp⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp h
  exact ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hp).2

private theorem evaluation_fromSpecResidueField {X : Scheme} (x : X) (s : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso (X.residueField x)).hom ((X.fromSpecResidueField x).appTop s) =
      X.Γevaluation x s := by
  have hf : X.fromSpecResidueField x ≫ X.toSpecΓ = Spec.map (X.Γevaluation x) := by
    rw [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_toSpecΓ,
      ← Spec.map_comp]
    rfl
  have he := congrArg Scheme.Hom.appTop hf
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at he
  have h := congrArg (fun f ↦ (Scheme.ΓSpecIso _).inv ≫ f ≫
    (Scheme.ΓSpecIso (X.residueField x)).hom) he
  simpa only [Iso.inv_hom_id_assoc, Scheme.ΓSpecIso_naturality, Category.assoc, CommRingCat.comp_apply] using
    congrArg (fun f : Γ(X, ⊤) ⟶ X.residueField x ↦ f s) h

/-- The Tate curve at the point has the same j-invariant as the modular j-coordinate. -/
theorem pointCurve_j (x : rationalYOne N) : (pointCurve x).j = rationalYOneJAt x := by
  let φ := coefficients x
  let W := curveULift.map φ
  have hW : W = pointCurve x := map_curveULift φ
  have hf : Spec.map (CommRingCat.ofHom φ) = fieldPoint x ≫ prod.snd ≫ yOneι N :=
    Spec.map_preimage _
  have h := isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange curveULift φ
  have h0 := zero_toEllipticCurveGeomIso_hom_projModelBaseChange curveULift φ
  have hj : rationalYOneJValue (fieldPoint x) = W.j :=
    rationalYOneJValue_eq_of_classifying W (fieldPoint x) _ (hf ▸ h) (hf ▸ h0)
  have he : (pointCurve x).j = W.j := by
    simp only [WeierstrassCurve.j_eq]
    rw [hW]
  exact he.trans (hj.symm.trans (evaluation_fromSpecResidueField x _))

/-- A closed point of the compactification lying in the modular open is closed in the open. -/
theorem isClosed_of_compact_closed (hN : 4 ≤ N) {x : rationalYOne N}
    (hx : IsClosed ({SectionFive.inclusion N hN x} : Set (SectionFive.curve N hN))) :
    IsClosed ({x} : Set (rationalYOne N)) := by
  let := SectionFive.rationalOpenIntegral N hN
  let i := SectionFive.inclusion N hN
  have hinj := i.isOpenEmbedding.injective
  change IsClosed ({i x} : Set (SectionFive.curve N hN)) at hx
  have he : i ⁻¹' {i x} = {x} := by
    ext y
    change i y = i x ↔ y = x
    exact hinj.eq_iff
  rw [← he]
  exact hx.preimage i.continuous

#print axioms numberField
#print axioms finrank_eq_compact_degree
#print axioms markedPoint_order
#print axioms pointCurve_j
#print axioms isClosed_of_compact_closed

end
end Remark61ClosedInput
