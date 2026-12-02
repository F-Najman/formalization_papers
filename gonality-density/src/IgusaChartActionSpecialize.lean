import IgusaChartActionDescend

/-! # The different indexed by the original elliptic family -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart
open scoped PowerSeries

namespace IgusaChartAction

noncomputable section

universe u

/-- Arithmetic data of the actual transition, indexed by its affine base family. -/
def PrimitiveForgetDifferent {A : Type u} [CommRing A]
    (E : EllipticCurveGeom (Spec (.of A))) (p : ℕ) [Fact p.Prime]
    (hA : (p : Γ(Spec (.of A), ⊤)) = 0) (n : ℕ) : Prop :=
  let B := residualSections (E := E) p hA n
  let C := residualSections (E := E) p hA (n + 1)
  let _ : Algebra B C := residualTransitionAlgebra (E := E) p hA n
  DvrDifferent B C ((p - 1) * p ^ (n + 1) * p ^ (n + 1))

theorem PrimitiveForgetDifferent.unpack {A : Type u} [CommRing A]
    {E : EllipticCurveGeom (Spec (.of A))} {p : ℕ} [Fact p.Prime]
    {hA : (p : Γ(Spec (.of A), ⊤)) = 0} {n : ℕ}
    (h : PrimitiveForgetDifferent E p hA n) :
    let B := residualSections (E := E) p hA n
    let C := residualSections (E := E) p hA (n + 1)
    let _ : Algebra B C := residualTransitionAlgebra (E := E) p hA n
    DvrDifferent B C ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) := h

/-- The arithmetic data are obtained after faithful flat descent from a chart with the
same base residue field and uniformizer. -/
theorem dvrDifferent_primitiveForget_named {A D : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing D] [Algebra A D] [IsDomain D] [IsDiscreteValuationRing D]
    [IsAdicComplete (maximalIdeal D) D] [Module.FaithfullyFlat A D]
    {E : EllipticCurveGeom (Spec (.of A))} {E' : EllipticCurveGeom (Spec (.of D))}
    (P : FamilyPullback E' E (Spec.map (CommRingCat.ofHom (algebraMap A D))))
    {W : WeierstrassCurve D} [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] [CharP D p] [CharP (ResidueField D) p]
    (hA : (p : Γ(Spec (.of A), ⊤)) = 0) (Q : PointedModel E' W)
    (hs : (W.map (residue D)).IsSupersingular p)
    (hh : Irreducible (PowerSeries.coeff (p - 1) W.formalGroup.invariantDifferential))
    [IsAlgClosed (ResidueField A)]
    (hmax : (maximalIdeal A).map (algebraMap A D) = maximalIdeal D)
    (hres : ∀ d : D, ∃ a : A, d - algebraMap A D a ∈ maximalIdeal D) (n : ℕ) :
    PrimitiveForgetDifferent E p hA n :=
  dvrDifferent_primitiveForget P p hA Q hs hh hmax hres n

end
end IgusaChartAction
