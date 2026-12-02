import DensityMordellLangUniversalBorderRelations
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Localization.Integer

/-! # Exact fibre relations on a principal Macaulay open -/

namespace GonalityDensity

open MvPolynomial Finset Submodule

variable {R σ ι : Type*} [CommRing R] [IsNoetherianRing R]
  [Finite σ] [DecidableEq σ] [DecidableEq ι] [Fintype ι]

/-- On the open where one top-layer minor is invertible, the low-monomial
relations are obtained from one finite list in the localization. This holds
at every specialization in the open and includes extra relations that may
be invisible in the multiplication lifts on the spanning vector space. -/
theorem exists_lowMonomialRelations_on_minorOpen
    (F : ι → MvPolynomial σ R) (d : ι → ℕ) (N : ℕ)
    (hD : ∀ i, (F i).totalDegree ≤ d i) (s : Finset (ι × (σ →₀ ℕ)))
    (hs : ∀ t ∈ s, t.2.degree + d t.1 = N+1)
    (e : s ≃ {a : σ →₀ ℕ // a.degree = N+1}) :
    let B := criticalLowMonomials σ N
    let Δ := (Matrix.of fun (i j : s) ↦
      (homogeneousComponent (N+1) (monomial j.val.2 1 * F j.val.1)).coeff (e i).val).det
    ∃ T : Finset (B → Localization.Away Δ),
      ∀ {S : Type*} [CommRing S] (f : R →+* S) (hunit : IsUnit (f Δ)),
      let I := Ideal.span (Set.range (fun i ↦ map f (F i)))
      ∀ y : B → S,
        (∑ j : B, y j • Ideal.Quotient.mk I (monomial j.val 1)) = 0 ↔
          y ∈ Submodule.span S (Set.range (fun v : T ↦
            fun j ↦ IsLocalization.Away.lift (S := Localization.Away Δ) Δ hunit (v.val j))) := by
  classical
  intro B Δ
  let R₀ := Localization.Away Δ
  let g : R →+* R₀ := algebraMap R R₀
  let F₀ (i : ι) := map g (F i)
  have hD₀ (i : ι) : (F₀ i).totalDegree ≤ d i :=
    (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (hD i)
  have hΔ : IsUnit ((Matrix.of fun (i j : s) ↦
      (homogeneousComponent (N+1) (monomial j.val.2 1 * F₀ j.val.1)).coeff (e i).val).det) := by
    have hh : (Matrix.of fun (i j : s) ↦
        (homogeneousComponent (N+1) (monomial j.val.2 1 * F₀ j.val.1)).coeff (e i).val).det =
        g Δ := by
      have hMap : g Δ = (g.mapMatrix (Matrix.of fun (i j : s) ↦
        (homogeneousComponent (N+1) (monomial j.val.2 1 * F j.val.1)).coeff (e i).val)).det :=
        g.map_det _
      rw [hMap]
      apply congrArg Matrix.det
      apply Matrix.ext
      intro i j
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← coeff_map,
        map_homogeneousComponent, map_mul, map_monomial, map_one,F₀]
    rw [hh]
    exact IsLocalization.Away.algebraMap_isUnit Δ
  have hSpan := criticalLayer_span_of_isUnit_minor_overRing F₀ N s e hΔ
  obtain ⟨T,hT⟩ := exists_criticalLayerRelations_for_every_specialization F₀ d N hD₀ s hs hSpan
  refine ⟨T,?_⟩
  intro S _ f hunit I y
  let l : R₀ →+* S := IsLocalization.Away.lift (S := R₀) Δ hunit
  let : Algebra R₀ S := l.toAlgebra
  have hh : ∀ i, map (algebraMap R₀ S) (F₀ i) = map f (F i) := by
    intro i
    change map l (map g (F i)) = _
    have hcomp : l.comp g = f := IsLocalization.Away.lift_comp (S := R₀) Δ hunit
    rw [MvPolynomial.map_map,hcomp]
  have he : Ideal.span (Set.range (fun i ↦ map (algebraMap R₀ S) (F₀ i))) = I := by
    dsimp only [I]
    simp only [hh]
  have hhT := hT (S := S) y
  change (∑ j : B, y j • Ideal.Quotient.mk
    (Ideal.span (Set.range (fun i ↦ map (algebraMap R₀ S) (F₀ i)))) (monomial j.val 1)) = 0 ↔
      y ∈ Submodule.span S (Set.range (fun v : T ↦ fun j ↦ l (v.val j))) at hhT
  rwa [he] at hhT

/-- Uniformly clear the denominators of the localized relations. The
resulting relation entries are elements of the original universal ring, so
a single collection of polynomial coefficients works on the whole open. -/
theorem exists_polynomial_lowMonomialRelations_on_minorOpen
    (F : ι → MvPolynomial σ R) (d : ι → ℕ) (N : ℕ)
    (hD : ∀ i, (F i).totalDegree ≤ d i) (s : Finset (ι × (σ →₀ ℕ)))
    (hs : ∀ t ∈ s, t.2.degree + d t.1 = N+1)
    (e : s ≃ {a : σ →₀ ℕ // a.degree = N+1}) :
    let B := criticalLowMonomials σ N
    let Δ := (Matrix.of fun (i j : s) ↦
      (homogeneousComponent (N+1) (monomial j.val.2 1 * F j.val.1)).coeff (e i).val).det
    ∃ (m : ℕ) (Z : Fin m → B → R),
      ∀ {S : Type*} [CommRing S] (f : R →+* S), IsUnit (f Δ) →
      let I := Ideal.span (Set.range (fun i ↦ map f (F i)))
      ∀ y : B → S,
        (∑ j : B, y j • Ideal.Quotient.mk I (monomial j.val 1)) = 0 ↔
          y ∈ Submodule.span S (Set.range (fun g : Fin m ↦ fun j ↦ f (Z g j))) := by
  classical
  intro B Δ
  let R₀ := Localization.Away Δ
  obtain ⟨T,hT⟩ := exists_lowMonomialRelations_on_minorOpen F d N hD s hs e
  change Finset (B → R₀) at T
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers Δ)
    (fun p : T × B ↦ p.1.val p.2)
  have he (t : T) (j : B) : ∃ a : R, algebraMap R R₀ a = b.val • t.val j := hb (t,j)
  choose a ha using he
  let i := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun q j ↦ a (i q) j,?_⟩
  intro S _ f hunit I y
  let l : R₀ →+* S := IsLocalization.Away.lift (S := R₀) Δ hunit
  let V (t : T) : B → S := fun j ↦ l (t.val j)
  let W (t : T) : B → S := fun j ↦ f (a t j)
  have hu : IsUnit (f b.val) := by
    obtain ⟨n,hn⟩ := b.property
    rw [← hn,map_pow]
    exact hunit.pow n
  have hh (t : T) : W t = f b.val • V t := by
    funext j
    have hhj := congrArg l (ha t j)
    change l (algebraMap R R₀ (a t j)) = l (b.val • t.val j) at hhj
    rw [Algebra.smul_def,map_mul] at hhj
    simp only [l,IsLocalization.Away.lift_eq] at hhj
    exact hhj
  have hSpan : Submodule.span S (Set.range W) = Submodule.span S (Set.range V) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨t,rfl⟩
      rw [hh]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
    · rintro _ ⟨t,rfl⟩
      apply (Submodule.smul_mem_iff_of_isUnit _ hu).mp
      rw [← hh]
      exact Submodule.subset_span (Set.mem_range_self t)
  have hr : Set.range (W ∘ i) = Set.range W := i.surjective.range_comp W
  change _ ↔ y ∈ Submodule.span S (Set.range (W ∘ i))
  rw [hr,hSpan]
  exact hT f hunit y
end GonalityDensity

#print axioms GonalityDensity.exists_lowMonomialRelations_on_minorOpen

#print axioms GonalityDensity.exists_polynomial_lowMonomialRelations_on_minorOpen
