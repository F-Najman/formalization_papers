import IgusaLevelFourLegendre
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # A rational family with full level four and nonconstant modular invariant -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaFullLevelUniversal IgusaPrincipalMass
namespace IgusaLevelFour
noncomputable section
variable (K : Type) [Field K]

private abbrev t : RatFunc K := RatFunc.X
private theorem denominator_ne : 1 + (t K)^2 ≠ 0 := by
  intro h
  have H := RatFunc.transcendental_X (K := K)
  apply H
  refine ⟨1 + X^2, ?_, by simpa [t] using h⟩
  intro hh
  have := congrArg (Polynomial.eval (0 : K)) hh
  simp at this

/-- The Legendre parameter on the rational conic u²+v²=1 is λ=u². -/
def conicParameter : RatFunc K := (2*t K / (1 + (t K)^2))^2

theorem parameter_transcendental (h2 : (2 : K) ≠ 0) : Transcendental K (conicParameter K) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a,ha⟩
  have d := denominator_ne K
  change (2*t K / (1 + (t K)^2))^2 = RatFunc.C a at ha
  have he : (2*t K)^2 = RatFunc.C a * (1+(t K)^2)^2 := by
    rwa [div_pow, div_eq_iff (pow_ne_zero _ d)] at ha
  have hpol : (C (2 : K)*X)^2 = C a * (1+X^2)^2 :=
    (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := K))) (by simpa [t, ← RatFunc.algebraMap_eq_C, map_ofNat] using he)
  have h0 := congrArg (Polynomial.eval (0 : K)) hpol
  have h1 := congrArg (Polynomial.eval (1 : K)) hpol
  have ha0 : a = 0 := by simpa using h0.symm
  simp [ha0,h2] at h1

private theorem kTwo (h2 : (2 : K) ≠ 0) : (2 : RatFunc K) ≠ 0 := by
  have h := ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr h2)
  simpa only [map_ofNat] using h

instance ellipticConic [NeZero (2 : K)] : (scaledLegendre 1 (conicParameter K)).IsElliptic := by
  apply (isElliptic_scaledLegendre_iff_ne_zero _ _ (kTwo K (NeZero.ne _))).mpr
  have ht := parameter_transcendental K (NeZero.ne _)
  exact ⟨one_ne_zero, fun h => ht (h ▸ isAlgebraic_zero), fun h => ht (h ▸ isAlgebraic_one)⟩

/-- The geometric Legendre family over K(t) carries an actual full level-four marking. -/
theorem conic_fullLevel [IsAlgClosed K] [NeZero (2 : K)] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K)))
    Nonempty ((ModuliProblem.gamma (Spec (.of K)) 4).obj
      (op (EllObj.mk (Spec (.of (RatFunc K))) f (scaledLegendre 1 (conicParameter K)).toEllipticCurveGeom))) := by
  apply legendre_exists_fullLevel (kTwo K (NeZero.ne _))
  · simpa using (IsAlgClosed.isSquare (-1 : K)).map (algebraMap K (RatFunc K))
  · exact ⟨_, (pow_two _).trans rfl⟩
  · refine ⟨(1-(t K)^2)/(1+(t K)^2), ?_⟩
    unfold conicParameter
    field_simp [denominator_ne K]
    ring

/-- Its j-invariant is transcendental over the constants in every characteristic other than two. -/
theorem conic_j_transcendental [NeZero (2 : K)] :
    Transcendental K (scaledLegendre 1 (conicParameter K)).j := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a,ha⟩
  let l := conicParameter K
  have ht := parameter_transcendental K (NeZero.ne _)
  have hn := (isElliptic_scaledLegendre_iff_ne_zero 1 l (kTwo K (NeZero.ne _))).mp (ellipticConic K)
  have hd : l^2*(1-l)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hn.2.1) (pow_ne_zero _ (sub_ne_zero.mpr hn.2.2.symm))
  change (scaledLegendre 1 l).j = _ at ha
  rw [scaledLegendre_j, div_eq_iff hd] at ha
  have he : C (256 : K)*(X^2-X+1)^3 = C a*(X^2*(1-X)^2) :=
    (transcendental_iff_injective.mp ht) (by
      simp only [map_mul, map_pow, map_add, map_sub, map_one, aeval_C, aeval_X]
      simpa only [l, ← RatFunc.algebraMap_eq_C, map_ofNat] using ha)
  have h0 := congrArg (Polynomial.eval (0 : K)) he
  have h : (256 : K) = 0 := by simpa using h0
  exact (pow_ne_zero 8 (NeZero.ne (2 : K))) (by simpa only [show (2 : K)^8 = 256 by norm_num] using h)

end
end IgusaLevelFour
