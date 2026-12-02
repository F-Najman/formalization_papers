import IgusaChartActionTransition
import IgusaChartActionComparison

/-! # Cartesian base change of the primitive forgetful maps -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor
open scoped PowerSeries TensorProduct

namespace IgusaChartAction

noncomputable section

universe u

section Families

variable {S T : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom T}
  {a : T ⟶ S} (P : FamilyPullback E' E a)
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private abbrev hT : (p : Γ(T, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom a hS

/-- The canonical projection from the primitive divisor of the pulled-back elliptic family. -/
def primitiveProjection (n : ℕ) :
    (primitiveIdeal E' p (hT (a := a) p hS) n).subscheme ⟶
      (primitiveIdeal E p hS n).subscheme :=
  Scheme.IdealSheafData.subschemeMap _ _ (P.tower p hS (n + 1)).proj
    (by rw [← P.primitiveIdeal_comap p hS n]; exact Scheme.IdealSheafData.le_map_comap _ _)

@[reassoc] theorem primitiveProjection_ι (n : ℕ) :
    primitiveProjection P p hS n ≫ (primitiveIdeal E p hS n).subschemeι =
      (primitiveIdeal E' p (hT (a := a) p hS) n).subschemeι ≫ (P.tower p hS (n + 1)).proj :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

theorem primitiveProjection_isPullback (n : ℕ) :
    IsPullback (primitiveProjection P p hS n) (structureMap E' p (hT (a := a) p hS) n)
      (structureMap E p hS n) a :=
  Scheme.IdealSheafData.isPullback_subschemeMap_of_eq
    (P.primitiveIdeal_comap p hS n).symm (P.tower p hS (n + 1)).cartesian

/-- Canonical projection along elliptic base change commutes with the primitive forgetful map. -/
theorem primitiveProjection_forget (n : ℕ) :
    primitiveProjection P p hS (n + 1) ≫ primitiveForget E p hS n =
      primitiveForget E' p (hT (a := a) p hS) n ≫ primitiveProjection P p hS n := by
  let h := hT (a := a) p hS
  have H := (primitiveForget_isPullback E p hS n).w
  have H' := (primitiveForget_isPullback E' p h n).w
  have hV : (step E' p h (n + 1)).hom.hom.hom.left ≫ (P.tower p hS (n + 1)).proj =
      (P.tower p hS (n + 1 + 1)).proj ≫ (step E p hS (n + 1)).hom.hom.hom.left :=
    (P.tower p hS (n + 1)).verschiebung_comp p hS
  apply (cancel_mono (primitiveIdeal E p hS n).subschemeι).mp
  calc
    (primitiveProjection P p hS (n + 1) ≫ primitiveForget E p hS n) ≫
        (primitiveIdeal E p hS n).subschemeι =
      (primitiveIdeal E' p h (n + 1)).subschemeι ≫
        ((P.tower p hS (n + 1 + 1)).proj ≫ (step E p hS (n + 1)).hom.hom.hom.left) := by
      simp only [Category.assoc, H, primitiveProjection_ι_assoc]
    _ = (primitiveIdeal E' p h (n + 1)).subschemeι ≫
        ((step E' p h (n + 1)).hom.hom.hom.left ≫ (P.tower p hS (n + 1)).proj) := by
      rw [hV]
    _ = (primitiveForget E' p h n ≫ primitiveProjection P p hS n) ≫
        (primitiveIdeal E p hS n).subschemeι := by
      simp only [Category.assoc, primitiveProjection_ι, reassoc_of% H']

/-- The transition of primitive divisors commutes cartesianly with change of elliptic base. -/
theorem primitiveForget_isPullback_baseChange (n : ℕ) :
    IsPullback (primitiveProjection P p hS (n + 1)) (primitiveForget E' p (hT (a := a) p hS) n)
      (primitiveForget E p hS n) (primitiveProjection P p hS n) := by
  let h := hT (a := a) p hS
  have H := (primitiveProjection_isPullback P p hS (n + 1)).flip
  have H₀ := (primitiveProjection_isPullback P p hS n).flip
  have h' : primitiveForget E' p h n ≫ structureMap E' p h n = structureMap E' p h (n + 1) :=
    Over.w (residualForget E' p h n)
  have h₀ : primitiveForget E p hS n ≫ structureMap E p hS n = structureMap E p hS (n + 1) :=
    Over.w (residualForget E p hS n)
  have Hbig : IsPullback (primitiveForget E' p h n ≫ structureMap E' p h n)
      (primitiveProjection P p hS (n + 1)) a (primitiveForget E p hS n ≫ structureMap E p hS n) := by
    rw [h', h₀]
    exact H
  exact (IsPullback.of_right Hbig (primitiveProjection_forget P p hS n).symm H₀).flip

end Families

end
end IgusaChartAction
