import DensityMordellLangMordellWeilFromTwists

/-! # Homogeneous equations for a morphism with a polarized pullback -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [Fintype σ] [Nontrivial σ]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "H" => MvPolynomial.homogeneousSubmodule σ k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A morphism which pulls back the hyperplane class to its d-th power
has a single homogeneous power presentation valid over every extension. -/
theorem exists_projectiveForms_of_polarizedMorphism {Y : Scheme.{u}}
    (f g : Y ⟶ Proj H) [IsClosedImmersion f] (d : ℕ) (hd : 0 < d)
    (hClass : LineBundleClass.pullback g (LineBundleClass.mk (polynomialProjectiveTwist k σ 1)) =
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1))) ^ d) :
    ∃ (m : ℕ), 0 < m ∧ ∃ p : (Fin m → σ) → H (d * m),
      (∀ (L : Type u) [Field L] [Algebra k L] (a : σ → L), a ∈ MvPolynomial.zeroLocus L
          (ProjectiveSpectrum.vanishingIdeal (Set.range f)).toIdeal →
        (∀ j, MvPolynomial.aeval a (p j).val = 0) → a = 0) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (q : Spec (.of L) ⟶ Y)
      (a : σ → L) (ha : a ≠ 0) (b : σ → L) (hb : b ≠ 0),
      q ≫ f = polynomialProjectivePointOver (k := k) a ha →
      q ≫ g =
        polynomialProjectivePointOver (k := k) b hb →
      ∃ c : L, c ≠ 0 ∧ (fun j ↦ MvPolynomial.aeval a (p j).val) =
        c • projectivePowerCoordinates m b := by
  let ℒ := LineBundleClass.mk (polynomialProjectiveTwist k σ 1)
  let I := f.ker
  let u : Y ⟶ I.subscheme := f.toImage
  have hu : IsIso u := inferInstanceAs (IsIso f.toImage)
  have hF : u ≫ I.subschemeι = f := f.toImage_imageι
  let g' : I.subscheme ⟶ Proj H := inv u ≫ g
  have hG : u ≫ g' = g := IsIso.hom_inv_id_assoc u g
  have hClass' : LineBundleClass.pullback g' ℒ =
      (LineBundleClass.pullback I.subschemeι ℒ) ^ d := by
    have hF' : inv u ≫ f = I.subschemeι := by rw [← hF, IsIso.inv_hom_id_assoc]
    change LineBundleClass.pullback (inv u ≫ g) ℒ = _
    rw [← LineBundleClass.pullback_comp, hClass, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_comp, hF']
  obtain ⟨m₀, hL⟩ := exists_surjective_homogeneousPullback_polynomial k σ I
  let m := max 1 m₀.toNat
  have hm : 0 < m := by dsimp [m]; omega
  have hLarge : m₀ ≤ ((d * m : ℕ) : ℤ) := by
    have hm₀ : m₀ ≤ (m : ℤ) := by dsimp [m]; omega
    exact hm₀.trans (by exact_mod_cast Nat.le_mul_of_pos_left m hd)
  let D := polynomialProjectiveTwist k σ ((d * m : ℕ) : ℤ)
  let E := polynomialProjectiveTwist k σ (m : ℤ)
  have he : LineBundleClass.pullback I.subschemeι (LineBundleClass.mk D) =
      LineBundleClass.pullback g' (LineBundleClass.mk E) := by
    dsimp only [D, E]
    rw [polynomialProjectiveTwist_mk_natCast, polynomialProjectiveTwist_mk_natCast,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_pow, hClass', pow_mul]
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at he
  obtain ⟨e⟩ := he
  obtain ⟨p, hp, hEval⟩ := exists_projectivePowerForms_of_pulledBackTwistIso I g'
    (Nat.mul_pos hd hm) hm (hL (d * m) hLarge) e
  have hRange : Set.range I.subschemeι = Set.range f := by
    have : Surjective u := ⟨f.toImage_surjective_of_isClosed_range f.isClosedEmbedding.isClosed_range⟩
    calc
      Set.range I.subschemeι = Set.range (u ≫ I.subschemeι) := by
        simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          (show Function.Surjective u from u.surjective).range_eq, Set.image_univ]
      _ = Set.range f := by rw [hF]
  rw [hRange] at hp
  refine ⟨m, hm, p, hp, ?_⟩
  intro L _ _ q a ha b hb ha' hb'
  exact hEval L (q ≫ u) a ha b hb
    ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hF).trans ha'))
    ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hG).trans hb'))

end GonalityDensity

#print axioms GonalityDensity.exists_projectiveForms_of_polarizedMorphism
