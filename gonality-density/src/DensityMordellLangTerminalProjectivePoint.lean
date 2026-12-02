import DensityMordellLangTerminalAffinePoint
import DensityMordellLangProjectiveBlockEquation
import TauCeti.RingTheory.MvPolynomial.Homogenization
import Mathlib.RingTheory.GradedAlgebra.Radical

/-! # The terminal point of a pure projective cut -/

namespace GonalityDensity

open MvPolynomial Finset TauCeti Height
attribute [local instance] MvPolynomial.gradedAlgebra

/-- If every component of a homogeneous cut in projective s-space has
cone height at least s, every rational point in a standard chart is an
isolated point of the dehomogenized equations. -/
theorem evaluation_minimalPrime_of_terminal_projective_cut
    {k ι : Type*} [Field k] {s : ℕ} (f : ι → MvPolynomial (Fin (s+1)) k)
    (d : ι → ℕ) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (hHt : ∀ p ∈ (Ideal.span (Set.range f)).minimalPrimes, (s : ℕ∞) ≤ p.height)
    (i : Fin (s+1)) (y : Fin s → k) (hy : ∀ j, aeval y (dehomogenize i (f j)) = 0) :
    coordinateEvaluationPrime (k := k) y ∈
      (Ideal.span (Set.range (fun j ↦ dehomogenize i (f j)))).minimalPrimes := by
  classical
  let m := coordinateEvaluationPrime (k := k) y
  let : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (MvPolynomial.aeval (R := k) y)
    (fun z ↦ ⟨C z,by simp⟩)
  let δ := (dehomogenize (R := k) i).toRingHom
  let hom (p : Ideal (MvPolynomial (Fin s) k)) := (p.homogenization i).toIdeal
  have hp (p : Ideal (MvPolynomial (Fin s) k)) [p.IsPrime] : (hom p).IsPrime :=
    (Ideal.comap_isPrime δ p).homogeneousCore
  have hom_le (p q : Ideal (MvPolynomial (Fin s) k)) (h : p ≤ q) : hom p ≤ hom q :=
    Ideal.homogeneousCore_mono _ (Ideal.comap_mono h : p.comap δ ≤ q.comap δ)
  have hspan : Ideal.span (Set.range (fun j ↦ dehomogenize i (f j))) ≤ m :=
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hy j)
  refine ⟨⟨inferInstanceAs m.IsPrime,hspan⟩,?_⟩
  rintro q ⟨hq,hfq⟩ hqm
  let : q.IsPrime := hq
  let : (hom q).IsPrime := hp q
  let : (hom m).IsPrime := hp m
  have hI : Ideal.span (Set.range f) ≤ hom q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (Ideal.mem_homogenization_iff_of_isHomogeneous (hf j)).mpr
      (hfq (Ideal.subset_span (Set.mem_range_self j)))
  obtain ⟨a,ha,haq⟩ := Ideal.exists_minimalPrimes_le hI
  have hlow : (s : ℕ∞) ≤ (hom q).height := (hHt a ha).trans (Ideal.height_mono haq)
  by_contra hn
  have hstrict : hom q < hom m := lt_of_le_of_ne (hom_le q m hqm) (fun h ↦ hn (by
    have H := congrArg (fun p : Ideal (MvPolynomial (Fin (s+1)) k) ↦ p.map δ) h
    change (q.homogenization i).toIdeal.map (dehomogenize i) =
      (m.homogenization i).toIdeal.map (dehomogenize i) at H
    rw [Ideal.map_dehomogenize_homogenization,Ideal.map_dehomogenize_homogenization] at H
    exact H.symm.le))
  have hδsur : Function.Surjective δ := by
    intro P
    obtain ⟨Q,_,hQ⟩ := exists_isHomogeneous_dehomogenize_eq i (le_refl P.totalDegree)
    exact ⟨Q,hQ⟩
  let b := m.comap δ
  let : b.IsMaximal := Ideal.comap_isMaximal_of_surjective δ hδsur
  have hb : hom m < b := by
    apply lt_of_le_of_ne (m.comap δ |>.toIdeal_homogeneousCore_le _)
    intro he
    have hx : X i - 1 ∈ b := by
      change dehomogenize i (X i - 1 : MvPolynomial (Fin (s+1)) k) ∈ m
      simp [dehomogenize_X]
    have hx' : X i - 1 ∈ (m.homogenization i).toIdeal := (he.ge : b ≤ hom m) hx
    have hz := Ideal.mem_homogenization_iff.mp hx' 0
    have hX : homogeneousComponent 0 (X i : MvPolynomial (Fin (s+1)) k) = 0 :=
      by simp [homogeneousComponent_of_mem (isHomogeneous_X k i)]
    simp [map_sub,hX] at hz
    exact (inferInstance : m.IsPrime).one_notMem hz
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hstrict
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hb
  have hmax : b.height = (s+1 : ℕ) := by simp [MvPolynomial.height_eq_natCard_of_isMaximal b]
  rw [hmax,Nat.cast_succ] at h2
  have hnum : (s : ℕ∞)+1+1 ≤ s+1 :=
    (add_le_add ((add_le_add hlow (le_rfl : (1:ℕ∞) ≤ 1)).trans h1) (le_rfl : (1:ℕ∞) ≤ 1)).trans h2
  have hnat : s+1+1 ≤ s+1 := by exact_mod_cast hnum
  omega

end GonalityDensity

#print axioms GonalityDensity.evaluation_minimalPrime_of_terminal_projective_cut
