import DensityMordellLangProjectedResidueEquation
import DensityMordellLangCoordinateEquationsFinite
import DensityMordellLangHypersurfaceFibre
import DensityMordellLangDerivativeIsolatedPartition

/-! # The selected prime is a component of the product of its block projections -/

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

/-- The affine product of the closures of the block projections is defined
by the sum of their extended contraction ideals. -/
noncomputable def blockProjectionProductIdeal {k τ β : Type*} [Field k]
    (p : Ideal (MvPolynomial τ k)) (block : τ → β) : Ideal (MvPolynomial τ k) :=
  ⨆ j : β, (coordinateContraction p {i | block i = j}).map
    (rename (R := k) (Subtype.val : {i // block i = j} → τ)).toRingHom

theorem blockProjectionProductIdeal_le {k τ β : Type*} [Field k]
    (p : Ideal (MvPolynomial τ k)) (block : τ → β) :
    blockProjectionProductIdeal p block ≤ p :=
  iSup_le fun _ ↦ Ideal.map_le_iff_le_comap.mpr le_rfl

theorem rename_mem_blockProjectionProductIdeal {k τ β : Type*} [Field k]
    (p : Ideal (MvPolynomial τ k)) (block : τ → β) (j : β)
    (Q : MvPolynomial {i // block i = j} k)
    (hQ : rename Subtype.val Q ∈ p) :
    rename Subtype.val Q ∈ blockProjectionProductIdeal p block := by
  apply (le_iSup (fun j : β ↦ (coordinateContraction p {i | block i = j}).map
    (rename (R := k) (Subtype.val : {i // block i = j} → τ)).toRingHom) j)
  exact Ideal.mem_map_of_mem _ (show Q ∈ coordinateContraction p {i | block i = j} from hQ)

variable {k σ : Type*} [Field k] [Finite σ] {r : ℕ}

local notation "Orig" => MvPolynomial (σ ⊕ Fin r) k
local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "Fibre" => MvPolynomial σ (FractionRing (MvPolynomial (Fin r) k))

/-- Once there is a separate equation for every transverse coordinate,
the generic fibre of the equations is finite. Thus every prime over these
equations which dominates the parameter space is a component. -/
theorem minimalPrime_of_projection_equations (p J : Ideal Orig) [p.IsPrime]
    (hJ : J ≤ p) (hi : AlgebraicIndependent k (residueCoordinates p ∘ Sum.inr))
    (hF : ∀ v : σ, ∃ F : MvPolynomial (Fin (r+1)) k, F ≠ 0 ∧
      rename (projectionCoordinateList v) F ∈ J) : p ∈ J.minimalPrimes := by
  let φ := coordinateFibreHom (k := k) (σ := σ) (r := r)
  let := φ.toAlgebra
  let S := coordinateParameterSet (k := k) (σ := σ) (r := r)
  have := coordinateFibre_isLocalization (k := k) (σ := σ) (r := r)
  let q := p.map φ
  have hd := coordinateParameterSet_disjoint_of_independent p hi
  have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S Fibre p inferInstance hd
  have hpol (v : σ) : ∃ g : K₀[X], g ≠ 0 ∧ Polynomial.aeval (X v : Fibre) g ∈ J.map φ := by
    obtain ⟨F,hF₀,hFJ⟩ := hF v
    refine ⟨normVariableMap (K := K₀) F, normVariableMap_ne_zero F hF₀, ?_⟩
    rw [← coordinateFibreHom_projection]
    exact Ideal.mem_map_of_mem φ hFJ
  obtain ⟨a,ha,haq⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_mono hJ : J.map φ ≤ q)
  have := ha.isPrime
  have hmax := isMaximal_of_le_coordinate_annihilators (J.map φ) a ha.le hpol
  have hm : q ∈ (J.map φ).minimalPrimes := hmax.eq_of_le hq.ne_top haq ▸ ha
  change q ∈ (J.map (algebraMap Orig Fibre)).minimalPrimes at hm
  rw [IsLocalization.minimalPrimes_map S Fibre J] at hm
  change q.under Orig ∈ J.minimalPrimes at hm
  have hc : q.under Orig = p := IsLocalization.under_map_of_isPrime_disjoint S Fibre inferInstance hd
  exact hc ▸ hm

/-- The generic-fibre component criterion after an arbitrary renumbering of the
original coordinates. -/
theorem minimalPrime_of_renamed_projection_equations {τ : Type*} {s : ℕ}
    (p J : Ideal (MvPolynomial τ k)) [p.IsPrime] (hJ : J ≤ p)
    (e : Fin s ⊕ Fin r ≃ τ) (hi : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr))
    (hF : ∀ v : Fin s, ∃ F : MvPolynomial (Fin (r+1)) k, F ≠ 0 ∧
      rename (e ∘ projectionCoordinateList v) F ∈ J) : p ∈ J.minimalPrimes := by
  let E := (renameEquiv k e.symm).toRingEquiv
  have hk : RingHom.ker E.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp E.injective
  let p' := p.map E
  let : p'.IsPrime := Ideal.map_isPrime_of_surjective (f := E.toRingHom) E.surjective (by rw [hk]; exact bot_le)
  have hi' := residue_projection_independent_of_rename p e hi
  have hm : p' ∈ (J.map E).minimalPrimes := by
    apply minimalPrime_of_projection_equations p' _ (Ideal.map_mono hJ) hi'
    intro v
    obtain ⟨F,hF₀,hFJ⟩ := hF v
    have hm := Ideal.mem_map_of_mem E hFJ
    change rename e.symm (rename (e ∘ projectionCoordinateList v) F) ∈ J.map E at hm
    exact ⟨F,hF₀,by simpa only [rename_rename, Function.comp_def, Equiv.symm_apply_apply] using hm⟩
  change p' ∈ (J.map E.toRingHom).minimalPrimes at hm
  rw [Ideal.minimalPrimes_map_of_surjective (f := E.toRingHom) E.surjective, hk, sup_bot_eq] at hm
  obtain ⟨a,ha,he⟩ := hm
  have hc := congrArg (Ideal.comap E.toRingHom) he
  change (a.map E.toRingHom).comap E.toRingHom = (p.map E.toRingHom).comap E.toRingHom at hc
  have hc' : a = p := (Ideal.comap_map_of_bijective E.toRingHom E.bijective (I := a)).symm.trans
    (hc.trans (Ideal.comap_map_of_bijective E.toRingHom E.bijective (I := p)))
  exact hc' ▸ ha

/-- A nonzero projected equation in the original block for each transverse
coordinate exhibits the original affine prime as a minimal prime of the
product of the closures of its projections. -/
theorem minimalPrime_blockProjectionProduct_of_equations {τ β : Type*} {s : ℕ}
    (p : Ideal (MvPolynomial τ k)) [p.IsPrime] (block : τ → β)
    (e : Fin s ⊕ Fin r ≃ τ) (hi : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr))
    (hF : ∀ v : Fin s, ∃ (F : MvPolynomial (Fin (r+1)) k)
      (Q : MvPolynomial {i // block i = block (e (.inl v))} k), F ≠ 0 ∧
      rename Subtype.val Q = rename (e ∘ projectionCoordinateList v) F ∧ rename Subtype.val Q ∈ p) :
    p ∈ (blockProjectionProductIdeal p block).minimalPrimes := by
  apply minimalPrime_of_renamed_projection_equations p _ (blockProjectionProductIdeal_le p block) e hi
  intro v
  obtain ⟨F,Q,hF₀,he,hQp⟩ := hF v
  exact ⟨F,hF₀,he ▸ rename_mem_blockProjectionProductIdeal p block _ Q hQp⟩

/-- For any prescribed family of projected equations defining the chosen
component generically, one of those very equations cuts every strictly
larger irreducible ambient variety containing the component. -/
theorem exists_projection_equation_outside_smaller_prime {τ : Type*} {s : ℕ}
    (p q : Ideal (MvPolynomial τ k)) [p.IsPrime] [q.IsPrime] (hqp : q < p)
    (e : Fin s ⊕ Fin r ≃ τ) (hi : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr))
    (F : Fin s → MvPolynomial (Fin (r+1)) k) (hF : ∀ v, F v ≠ 0) :
    ∃ v, rename (e ∘ projectionCoordinateList v) (F v) ∉ q := by
  classical
  by_contra! h
  have hm := minimalPrime_of_renamed_projection_equations p q hqp.le e hi (fun v ↦ ⟨F v,hF v,h v⟩)
  exact hqp.not_ge (hm.2 ⟨inferInstance,le_rfl⟩ hqp.le)

end GonalityDensity

#print axioms GonalityDensity.exists_projection_equation_outside_smaller_prime
#print axioms GonalityDensity.minimalPrime_of_projection_equations
#print axioms GonalityDensity.minimalPrime_blockProjectionProduct_of_equations
