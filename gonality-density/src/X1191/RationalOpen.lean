import X1191.Statement
import X1191.Paper63.SupersingularGonality
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-! Geometry of the specific rational modular open used in Theorem 1.2. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open NajmanSupersingular NajmanSupersingular.YOneModel

namespace X1191.RationalOpen
noncomputable section

private abbrev S := Spec (.of ℚ)

private abbrev modelIso : geometricCurve 191 ℚ ≅ Y := productIso 191 S

private theorem level_invertible (x : S) : (191 : S.residueField x) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff x).mpr (by norm_num)

theorem affine : IsAffine Y := by
  letI := EllObj.isAffine_yOne_base S 191 level_invertible
  exact IsAffine.of_isIso modelIso.inv

theorem smooth_curve : SmoothOfRelativeDimension 1 (Y ↘ S) := by
  have h : SmoothOfRelativeDimension 1 (structureMap 191 ℚ) :=
    EllObj.smoothOfRelativeDimension_one_yOne_structureMap S 191 level_invertible (by decide)
  have hfac : (Y ↘ S) = modelIso.inv ≫ structureMap 191 ℚ := by
    rw [← productIso_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  rw [hfac]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (modelIso.inv ≫ structureMap 191 ℚ))

theorem reduced : IsReduced Y := by
  have := smooth_curve
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ S)
  exact (Y ↘ S).isReduced_of_smooth

/-- A geometric point comes from an elliptic curve over ℂ with an exact
level-191 point. Its underlying point lies on the rational modular open. -/
theorem nonempty : Nonempty Y := by
  let W := WeierstrassCurve.ofJ (0 : ℂ)
  have hN : (191 : ℂ) ≠ 0 := by norm_num
  let P := gammaOneClassifiedPoints W hN (by decide : 4 ≤ 191)
  have hc := card_gammaOneClassifiedPoints W hN (by decide : 4 ≤ 191)
  rw [ArithmeticFunction.jordanTotient_apply_prime 2 (by norm_num : Nat.Prime 191)] at hc
  have hpos : (0 : ℚ) < Nat.card P := by
    rw [show (Nat.card P : ℚ) = _ from hc]
    apply div_pos
    · norm_num
    · exact_mod_cast (Nat.card_pos (α := W.autGroup))
  have hne : Nonempty P := (Nat.card_pos_iff.mp (by exact_mod_cast hpos)).1
  obtain ⟨p⟩ := hne
  let f : Spec (.of ℂ) ⟶ Y := prod.lift
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)))
    (p.val ≫ forgetBase 191 (baseField ℂ))
  exact ⟨f (IsLocalRing.closedPoint ℂ)⟩

/-- Connectedness is the remaining integrality obligation for this smooth,
nonempty rational open. -/
theorem integral_iff_preconnected : IsIntegral Y ↔ PreconnectedSpace Y := by
  constructor
  · intro h
    infer_instance
  · intro h
    have : Nonempty Y := nonempty
    have : ConnectedSpace Y := { toNonempty := inferInstance }
    have := smooth_curve
    have := SmoothOfRelativeDimension.smooth 1 (Y ↘ S)
    have := Smooth.irreducibleSpace_of_connectedSpace (Y ↘ S)
    have := reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced Y

#print axioms nonempty
#print axioms integral_iff_preconnected
end
end X1191.RationalOpen
