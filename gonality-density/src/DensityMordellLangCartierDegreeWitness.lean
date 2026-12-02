import DensityMordellLangEffectiveWeightedGeometry

/-! # Factor degree budgets from actual iterated Cartier cuts -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "P[" n "]" => Proj (homogeneousSubmodule k (Fin ((n : ℕ) + 1) → k))

set_option backward.isDefEq.respectTransparency false in
/-- On a finite scheme, the Euler characteristic of an invertible sheaf
equals the scheme-theoretic degree, including all finite-fibre lengths. -/
theorem eulerAt_eq_finrank_of_isFinite_over_field {X : Scheme.{u}} [X.Over S]
    [IsFinite (X ↘ S)] (a : LineBundleClass X) (N : ℕ) :
    eulerAt (k := k) (N := N) a = ((X ↘ S).finrank (IsLocalRing.closedPoint k) : ℤ) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  obtain ⟨i⟩ := FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite k E
  let e : E.obj.obj ≅ (FiniteLocallyFreeSheaf.FixedRank.free X 1).obj.obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((FiniteLocallyFreeSheaf.isConstantRank X 1).ι.mapIso i)
  have h := Scheme.Hom.eulerCharBelow_pushforward_structureSheaf (𝟙 X) k (IsLocalRing.closedPoint k) N
  rw [Scheme.Hom.eulerCharBelow_pushforward] at h
  change LineBundleClass.eulerCharBelow k (LineBundleClass.mk L) (N + 1) = _
  rw [LineBundleClass.eulerCharBelow_mk]
  change eulerCharBelow k X E.obj.obj (N + 1) = _
  rw [eulerCharBelow_congr k e, FiniteLocallyFreeSheaf.FixedRank.free_obj,
    FiniteLocallyFreeSheaf.free_obj, eulerCharBelow_free, Fintype.card_ulift, Fintype.card_fin,
    Nat.cast_one, one_mul]
  exact h

/-- A chain of effective Cartier representatives of the polarization,
ending in a finite scheme whose full fibre rank is bounded by the budget. -/
def CartierCutChainDegreeBound : (d : ℕ) → (X : Over S) → LineBundleClass X.left → ℕ → Prop
  | 0, X, _, cap => IsFinite X.hom ∧ X.hom.finrank (IsLocalRing.closedPoint k) ≤ cap
  | d + 1, X, L, cap => ∃ (I : X.left.IdealSheafData) (hI : I.IsEffectiveCartier),
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = L ∧
        CartierCutChainDegreeBound d (Over.mk (I.subschemeι ≫ X.hom))
          (LineBundleClass.pullback I.subschemeι L) cap

set_option backward.isDefEq.respectTransparency false in
/-- The bound on the terminal finite Cartier intersection bounds the
top Euler difference in the original polarization direction. -/
theorem mixedEulerDifference_le_of_cartierCutChain (N d cap : ℕ) :
    ∀ (X : Over S) (j : X.left ⟶ P[N]) [IsClosedImmersion j]
      (hj : j ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
      (L : LineBundleClass X.left) (hChain : CartierCutChainDegreeBound d X L cap),
      ∀ a : LineBundleClass X.left,
        letI : X.left.Over S := ⟨X.hom⟩
        mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d L) a ≤ (cap : ℤ) := by
  induction d with
  | zero =>
    intro X j _ hj L hChain a
    obtain ⟨hFin, hRank⟩ := hChain
    let : X.left.Over S := ⟨X.hom⟩
    have : IsFinite (X.left ↘ S) := hFin
    rw [List.replicate_zero, mixedDifference, eulerAt_eq_finrank_of_isFinite_over_field]
    exact_mod_cast hRank
  | succ d ih =>
    intro X j _ hj L hChain a
    let : X.left.Over S := ⟨X.hom⟩
    have : j.IsOver S := by
      constructor
      rw [over_eq_projToSpec]
      exact hj
    obtain ⟨I, hI, hClass, hNext⟩ := hChain
    let p := LineBundleClass.pullbackHom I.subschemeι
    have hEval (x : LineBundleClass X.left) :
        eulerAt (k := k) (N := N) (x * L) - eulerAt (k := k) (N := N) x =
          eulerAt (k := k) (N := N) (p x * p L) := by
      have hh := lineBundleEulerDifference_of_cartier j I hI (x * L)
      rw [← hClass, mul_assoc, inv_mul_cancel, mul_one] at hh
      rw [← map_mul]
      simp only [hClass] at hh
      change LineBundleClass.eulerCharBelow k (x * L) (N + 1) -
        LineBundleClass.eulerCharBelow k x (N + 1) =
          LineBundleClass.eulerCharBelow k (LineBundleClass.pullback I.subschemeι (x * L)) (N + 1)
      exact hh
    rw [List.replicate_succ, mixedDifference_head_comm]
    simp_rw [hEval]
    rw [mixedDifference_comp p (fun y => eulerAt (k := k) (N := N) (y * p L)),
      mixedDifference_translate, List.map_replicate]
    exact ih (Over.mk (I.subschemeι ≫ X.hom)) (I.subschemeι ≫ j)
      (by rw [Category.assoc, hj]; rfl) (p L) hNext _

set_option backward.isDefEq.respectTransparency false in
/-- A finite-rank Cartier cut certificate supplies the normalized factor
degree input for the effective weighted auxiliary section theorem. -/
theorem hasFactorEulerDegreeBound_of_cartierCutChain
    {N d cap : ℕ} (X : Over S) (j : X.left ⟶ P[N]) [IsClosedImmersion j]
    (hj : j ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
    (L : LineBundleClass X.left) (hChain : CartierCutChainDegreeBound d X L cap) :
    HasFactorEulerDegreeBound X L d ((cap : ℝ) / d.factorial) := by
  let : X.left.Over S := ⟨X.hom⟩
  have hjO : j.IsOver S := by
    constructor
    rw [over_eq_projToSpec]
    exact hj
  refine ⟨N, j, inferInstance, hjO, ?_⟩
  have h := mixedEulerDifference_le_of_cartierCutChain N d cap X j hj L hChain 1
  have hfac : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  rw [mul_comm, div_mul_cancel₀ _ hfac]
  exact_mod_cast h

variable {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable [Infinite k] {J : AbelianVariety k} {n : ℕ}
local notation "G" => J.toOver
local notation "FΩ" => Over.pullback (Spec.algebraMap k Ω)

open scoped BigOperators MonObj

set_option backward.isDefEq.respectTransparency false in
/-- Effective auxiliary section growth for geometrically integral factors whose
polarizations have bounded finite Cartier intersections. -/
theorem exists_effective_weighted_sections_of_finite_stabilizers_of_cartierCutChains
    {X : Fin (n + 1) → Over S}
    (hn : 0 < n) (d : Fin (n + 1) → ℕ) (hD : 0 < ∑ i, d i)
    (hd : ∀ i, topologicalKrullDim (X i).left = (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) [∀ i, IsClosedImmersion (e i).left]
    (hIntegral : ∀ i, GeometricallyIntegral (X i).hom)
    (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated)
    (hLA : (LineBundleClass.mk L).IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L))
    (N cap : Fin (n + 1) → ℕ)
    (j : ∀ i, (X i).left ⟶ P[N i]) [∀ i, IsClosedImmersion (j i)]
    (hj : ∀ i, j i ≫ projToSpec k (Fin (N i + 1) → k) = (X i).hom)
    (hChain : ∀ i, CartierCutChainDegreeBound (d i) (X i)
      (LineBundleClass.pullback (e i).left (LineBundleClass.mk L)) (cap i))
    (hDim₀ : d 0 ≤ n)
    (hStab : ∀ i : Fin n, (translationStabilizerLocus (J.baseChange Ω)
      (Set.range ((FΩ).map (e i.succ)).left)).Finite) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    let D := ∑ i, d i
    let B := (2 : ℝ) ^ D * ∏ i, (cap i : ℝ) / (d i).factorial
    let ε := min 1 (1 / (4 * (D.factorial : ℝ) * ((D : ℝ) * B * 2 ^ (D - 1) + 1)))
    0 < ε ∧ ε ≤ 1 ∧
      ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) →
        ∃ (s : ℕ), 0 < s ∧ ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ ε * ((s * m : ℕ) : ℝ) →
          1 / (8 * (D.factorial : ℝ)) * (∏ i, (w i : ℝ) ^ (2 * d i)) *
            ((s * m : ℕ) : ℝ) ^ D ≤
            (lineBundleSectionFinrank k
              ((LineBundleClass.pullback (weightedAbelianDifference e w).left
                (differenceTargetClass (n := n) (LineBundleClass.mk L))) ^ (s * m) /
                  weightedFactorClass e w (LineBundleClass.mk L) ^ t) : ℝ) := by
  exact exists_effective_weighted_sections_of_finite_stabilizers hn d hD hd e hIntegral
    L hL hLA hSym hCube (fun i => (cap i : ℝ) / (d i).factorial) (fun _ => by positivity)
    (fun i => hasFactorEulerDegreeBound_of_cartierCutChain (X i) (j i) (hj i) _ (hChain i))
    hDim₀ hStab

end
end GonalityDensity

#print axioms GonalityDensity.eulerAt_eq_finrank_of_isFinite_over_field
#print axioms GonalityDensity.mixedEulerDifference_le_of_cartierCutChain
#print axioms GonalityDensity.hasFactorEulerDegreeBound_of_cartierCutChain
#print axioms GonalityDensity.exists_effective_weighted_sections_of_finite_stabilizers_of_cartierCutChains
