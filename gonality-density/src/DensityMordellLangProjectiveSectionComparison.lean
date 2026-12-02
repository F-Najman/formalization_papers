import DensityMordellLangProjectiveSectionEvaluation

/-! # Projective polynomial coordinates from isomorphic pulled-back section families -/

open CategoryTheory AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι μ : Type u}
variable {τ : Type*}

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A fibre isomorphism identifying two families of pulled-back homogeneous sections makes
the two evaluated coordinate tuples proportional by a nonzero field scalar. -/
theorem exists_eval_eq_smul_of_projectiveSectionPullbackIso
    (a : ι → L) (ha : a ≠ 0) (b : μ → L) (hb : b ≠ 0)
    {d e : ℕ} (p : τ → homogeneousSubmodule ι k d) (s : τ → homogeneousSubmodule μ k e)
    (hNZ : ∃ j, MvPolynomial.aeval b (s j).val ≠ 0) :
    let A := polynomialProjectivePointOver (k := k) a ha
    let B := polynomialProjectivePointOver (k := k) b hb
    let F := Proj.twistingSheaf (homogeneousSubmodule ι k) (d : ℤ)
    let G := Proj.twistingSheaf (homogeneousSubmodule μ k) (e : ℤ)
    ∀ iso : (pullback A).obj F ≅ (pullback B).obj G,
      (∀ j, iso.hom.app ⊤ (A.pullbackSectionsLE F ⊤ ⊤ A.preimage_top.ge
          (Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) ⊤ (p j))) =
        B.pullbackSectionsLE G ⊤ ⊤ B.preimage_top.ge
          (Proj.toTwistingSheaf _ (rfl : (e : ℤ) = e) ⊤ (s j))) →
      ∃ c : L, c ≠ 0 ∧
        (fun j ↦ MvPolynomial.aeval a (p j).val) = c • (fun j ↦ MvPolynomial.aeval b (s j).val) := by
  dsimp only
  intro iso hiso
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  change a i ≠ 0 at hi
  change b j ≠ 0 at hj
  obtain ⟨v, _, hv⟩ := exists_projectiveSectionEvaluation_generator (k := k) a ha i hi d
  obtain ⟨w, hw₀, hw⟩ := exists_projectiveSectionEvaluation_generator (k := k) b hb j hj e
  let φ : L →+* Γ(Spec (.of L), ⊤) := (Scheme.ΓSpecIso (.of L)).inv.hom
  let α := a i ^ d
  let β := b j ^ e
  have hα : α ≠ 0 := pow_ne_zero d hi
  have hβ : β ≠ 0 := pow_ne_zero e hj
  let x (j : τ) := MvPolynomial.aeval a (p j).val / α
  let y (j : τ) := MvPolynomial.aeval b (s j).val / β
  have hEq (j : τ) : φ (x j) • iso.hom.app ⊤ v = φ (y j) • w := by
    have h := hiso j
    rw [hv (p j), hw (s j), Scheme.Modules.Hom.app_smul] at h
    exact h
  have hInjective : Function.Injective (fun t : L ↦ φ t • w) := by
    intro r t h
    by_contra hne
    have h0 : φ (r - t) • w = 0 := by
      rw [map_sub, sub_smul]
      exact sub_eq_zero.mpr h
    apply hw₀
    calc
      w = φ ((r - t)⁻¹) • (φ (r - t) • w) := by
        rw [← mul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_smul]
      _ = 0 := by rw [h0, smul_zero]
  obtain ⟨j₀, hj₀⟩ := hNZ
  have hy : y j₀ ≠ 0 := div_ne_zero hj₀ hβ
  have hx : x j₀ ≠ 0 := by
    intro h
    have h := hEq j₀
    rw [‹x j₀ = 0›, map_zero, zero_smul] at h
    apply hy
    apply hInjective
    refine h.symm.trans ?_
    change 0 = φ 0 • w
    rw [map_zero, zero_smul]
  let c := x j₀ / y j₀
  have hc : c ≠ 0 := div_ne_zero hx hy
  have hProportional (j : τ) : x j = c * y j := by
    have h : x j₀ * y j = x j * y j₀ := hInjective (by
      dsimp only
      rw [map_mul, map_mul, mul_smul, mul_smul, ← hEq j, ← hEq j₀,
        ← mul_smul, ← mul_smul, mul_comm (φ (x j₀)) (φ (x j))])
    calc
      x j = x j₀ * y j / y j₀ := ((div_eq_iff hy).mpr h).symm
      _ = c * y j := by dsimp only [c]; ring
  refine ⟨(c * α) / β, div_ne_zero (mul_ne_zero hc hα) hβ, funext fun j ↦ ?_⟩
  change MvPolynomial.aeval a (p j).val = ((c * α) / β) * MvPolynomial.aeval b (s j).val
  calc
    _ = x j * α := (div_mul_cancel₀ _ hα).symm
    _ = _ := by rw [hProportional]; dsimp only [y]; ring

#print axioms exists_eval_eq_smul_of_projectiveSectionPullbackIso

end
end GonalityDensity
