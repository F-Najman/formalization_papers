import IgusaFullLevelUniversal
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Naive

/-! # Full level four on the Legendre conic -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaPrincipalMass

namespace IgusaLevelFour

noncomputable section

attribute [local instance] Classical.decEq

private def cyclic {G : Type*} [AddCommGroup G] (P : G) (hP : 4 • P = 0) : ZMod 4 →+ G :=
  ZMod.lift 4 ⟨zmultiplesHom G P, by
    change (↑(4 : ℕ) : ℤ) • P = 0
    simpa only [natCast_zsmul] using hP⟩

private theorem cyclic_two {G : Type*} [AddCommGroup G] (P : G) (hP : 4 • P = 0) :
    cyclic P hP (2 : ZMod 4) = 2 • P := by
  change cyclic P hP (((2 : ℤ)) : ZMod 4) = _
  rw [cyclic, ZMod.lift_coe, zmultiplesHom_apply]
  exact natCast_zsmul P 2

private theorem four_nsmul_prod (x : ZMod 4 × ZMod 4) : 4 • x = 0 := by
  have h : (4 : ZMod 4) = 0 := by decide
  ext <;> simp [nsmul_eq_mul, h]

private theorem two_nsmul_zmod_eq_zero (x : ZMod 4) (hx : 2 • x = 0) : x = 0 ∨ x = 2 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl |
    exact False.elim ((by decide : ¬ (2 : ℕ) • (1 : ZMod 4) = 0) hx)

private theorem injective_coprod_cyclic {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : 4 • P = 0) (hQ : 4 • Q = 0)
    (hP₂ : 2 • P ≠ 0) (hQ₂ : 2 • Q ≠ 0) (hPQ : 2 • P ≠ 2 • Q) :
    Function.Injective ((cyclic P hP).coprod (cyclic Q hQ)) := by
  let φ := (cyclic P hP).coprod (cyclic Q hQ)
  have ht : (2 : ℕ) • ((2 : ℕ) • Q) = 0 := (smul_smul _ _ _).trans hQ
  have hn : 2 • P + 2 • Q ≠ 0 := by
    intro he
    have H : (2 : ℕ) • P = -((2 : ℕ) • Q) := eq_neg_iff_add_eq_zero.mpr he
    have H' : -((2 : ℕ) • Q) = (2 : ℕ) • Q :=
      (eq_neg_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using ht)).symm
    exact hPQ (H.trans H')
  have evenKer (x : ZMod 4 × ZMod 4) (hx : 2 • x = 0) (hφ : φ x = 0) : x = 0 := by
    obtain ⟨a, b⟩ := x
    have ha := two_nsmul_zmod_eq_zero a (congrArg Prod.fst hx)
    have hb := two_nsmul_zmod_eq_zero b (congrArg Prod.snd hx)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (hQ₂ (by simpa [φ, AddMonoidHom.coprod_apply, cyclic_two] using hφ)).elim
    · exact (hP₂ (by simpa [φ, AddMonoidHom.coprod_apply, cyclic_two] using hφ)).elim
    · exact (hn (by simpa [φ, AddMonoidHom.coprod_apply, cyclic_two] using hφ)).elim
  apply (injective_iff_map_eq_zero φ).mpr
  intro x hx
  have hφ : φ (2 • x) = 0 := by rw [map_nsmul, hx, nsmul_zero]
  have h4 : (2 : ℕ) • ((2 : ℕ) • x) = 0 := (smul_smul _ _ _).trans (four_nsmul_prod x)
  exact evenKer x (evenKer (2 • x) h4 hφ) hx

variable {F : Type*} [Field F] {l : F} [(scaledLegendre 1 l).IsElliptic]

private theorem legendre_ns_zero : (scaledLegendre 1 l).toAffine.Nonsingular 0 0 := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (show (scaledLegendre 1 l).Δ ≠ 0 from (isUnit_Δ _).ne_zero)).mp
  rw [equation_scaledLegendre_iff]
  simp

private theorem legendre_ns_one : (scaledLegendre 1 l).toAffine.Nonsingular 1 0 := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (show (scaledLegendre 1 l).Δ ≠ 0 from (isUnit_Δ _).ne_zero)).mp
  rw [equation_scaledLegendre_iff]
  simp

private def rootZero : (scaledLegendre 1 l).toAffine.Point := .some 0 0 legendre_ns_zero
private def rootOne : (scaledLegendre 1 l).toAffine.Point := .some 1 0 legendre_ns_one

private theorem two_nsmul_rootZero : (2 : ℕ) • (rootZero : (scaledLegendre 1 l).toAffine.Point) = 0 := by
  rw [two_nsmul, rootZero]
  apply Point.add_self_of_Y_eq
  simp [negY, scaledLegendre]

private theorem two_nsmul_rootOne : (2 : ℕ) • (rootOne : (scaledLegendre 1 l).toAffine.Point) = 0 := by
  rw [two_nsmul, rootOne]
  apply Point.add_self_of_Y_eq
  simp [negY, scaledLegendre]

/-- If the Legendre parameter and its complement are squares and the field contains
a square root of minus one, the two specified 2-torsion points have independent halves.
They supply a full Drinfeld level-four marking over the field itself. -/
theorem legendre_exists_fullLevel
    (h₂ : (2 : F) ≠ 0) (hm : IsSquare (-1 : F)) (hl : IsSquare l)
    (hc : IsSquare (1 - l)) {S : Scheme} (f : Spec (.of F) ⟶ S) :
    Nonempty ((ModuliProblem.gamma S 4).obj
      (op (EllObj.mk (Spec (.of F)) f (scaledLegendre 1 l).toEllipticCurveGeom))) := by
  have hzero : ∃ P : (scaledLegendre 1 l).toAffine.Point, 2 • P = rootZero := by
    rw [rootZero]
    apply (scaledLegendre_halving_iff_squares _).mpr
    simpa using And.intro hm (hm.mul hl)
  have hone : ∃ Q : (scaledLegendre 1 l).toAffine.Point, 2 • Q = rootOne := by
    rw [rootOne]
    apply (scaledLegendre_halving_iff_squares _).mpr
    simpa using And.intro (IsSquare.one : IsSquare (1 : F)) hc
  obtain ⟨P, hP⟩ := hzero
  obtain ⟨Q, hQ⟩ := hone
  have hP₄ : 4 • P = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, ← smul_smul, hP, two_nsmul_rootZero]
  have hQ₄ : 4 • Q = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, ← smul_smul, hQ, two_nsmul_rootOne]
  have hP₂ : 2 • P ≠ 0 := by rw [hP]; simp [rootZero]
  have hQ₂ : 2 • Q ≠ 0 := by rw [hQ]; simp [rootOne]
  have hPQ : 2 • P ≠ 2 • Q := by rw [hP, hQ]; simp [rootZero, rootOne]
  let φ := (cyclic P hP₄).coprod (cyclic Q hQ₄)
  have hφ : Function.Injective φ := injective_coprod_cyclic P Q hP₄ hQ₄ hP₂ hQ₂ hPQ
  let W := scaledLegendre 1 l
  let j := W.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom.comp φ.toMultiplicative
  let E := EllObj.mk (Spec (.of F)) f W.toEllipticCurveGeom
  have h₄ : (4 : F) ≠ 0 := by simpa [pow_two] using pow_ne_zero 2 h₂
  have hj : E.curve.IsDrinfeldBasis 4 j :=
    (E.curve.isDrinfeldBasis_iff_injective h₄).mpr
      (W.toEllipticCurveGeomPointsMulEquiv.symm.injective.comp hφ)
  exact ⟨(ModuliProblem.gammaEquiv E).symm ⟨j, hj⟩⟩

#print axioms legendre_exists_fullLevel

end
end IgusaLevelFour
