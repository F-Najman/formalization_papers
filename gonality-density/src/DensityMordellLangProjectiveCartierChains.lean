import DensityMordellLangCurveCartierDegree
import DensityMordellLangRegularSections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [Infinite k]
local notation "S" => Spec (CommRingCat.of k)
local notation "P[" n "]" => Proj (homogeneousSubmodule k (Fin ((n : ℕ) + 1) → k))

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- A projective noetherian scheme of dimension at most d has a chain
of d regular sections in any globally generated polarization. Its
terminal length is bounded by the initial top Euler difference. -/
theorem projective_cartierCutChain_of_topEuler_bound (N d cap : ℕ) :
    ∀ (X : Over S) (j : X.left ⟶ P[N]) [IsClosedImmersion j]
      (hj : j ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
      (L : LineBundleClass X.left) (hG : globallyGeneratedClass L)
      (hDim : topologicalKrullDim X.left ≤ (d : WithBot ℕ∞)) (a : LineBundleClass X.left),
      letI : X.left.Over S := ⟨X.hom⟩
      mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d L) a ≤ (cap : ℤ) →
        CartierCutChainDegreeBound d X L cap := by
  induction d with
  | zero =>
    intro X j _ hj L hG hDim a hTop
    let : X.left.Over S := ⟨X.hom⟩
    have : IsProper X.hom := hj ▸ inferInstanceAs (IsProper (j ≫ projToSpec k _))
    have hFin := isFinite_of_proper_of_topologicalKrullDim_le_zero X.hom (by simpa using hDim)
    have : IsFinite (X.left ↘ S) := hFin
    rw [List.replicate_zero, mixedDifference, eulerAt_eq_finrank_of_isFinite_over_field] at hTop
    exact ⟨hFin, by exact_mod_cast hTop⟩
  | succ d ih =>
    intro X j _ hj L hG hDim a hTop
    let : X.left.Over S := ⟨X.hom⟩
    have : j.IsOver S := by
      constructor
      rw [over_eq_projToSpec]
      exact hj
    have : IsProper X.hom := hj ▸ inferInstanceAs (IsProper (j ≫ projToSpec k _))
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    have : IsNoetherian X.left := isNoetherian_of_finiteType X.hom
    obtain ⟨M, hM, rfl⟩ := hG
    let L := LineBundleClass.mk M
    obtain ⟨I, hI, hClass⟩ := exists_cartierIdeal_of_globallyGenerated (k := k) M hM
    change LineBundleClass.mk hI.toInvertibleSheaf = L⁻¹ at hClass
    refine ⟨I, hI, by rw [hClass, inv_inv], ?_⟩
    let p := LineBundleClass.pullbackHom I.subschemeι
    have hEval (x : LineBundleClass X.left) :
        eulerAt (k := k) (N := N) (x * L) - eulerAt (k := k) (N := N) x =
          eulerAt (k := k) (N := N) (p x * p L) := by
      have hh := lineBundleEulerDifference_of_cartier j I hI (x * L)
      rw [hClass, mul_assoc, mul_inv_cancel, mul_one] at hh
      rw [← map_mul]
      exact hh
    change mixedDifference (eulerAt (k := k) (N := N)) (List.replicate (d + 1) L) a ≤ _ at hTop
    rw [List.replicate_succ, mixedDifference_head_comm] at hTop
    simp_rw [hEval] at hTop
    rw [mixedDifference_comp p (fun y => eulerAt (k := k) (N := N) (y * p L)),
      mixedDifference_translate, List.map_replicate] at hTop
    have hDimI : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) := by
      rcases isEmpty_or_nonempty X.left with hE | hNE
      · have : IsEmpty I.subscheme := ⟨fun x => hE.false (I.subschemeι x)⟩
        exact (topologicalKrullDim_zero_of_discreteTopology _).trans (by positivity)
      · let := hNE
        have hNt : ((d + 1 : ℕ) : WithBot ℕ∞) ≠ ⊤ :=
          fun h => ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
        have hlt := topologicalKrullDim_cartier_lt I hI (ne_top_of_le_ne_top hNt hDim)
        apply ENat.WithBot.lt_add_one_iff (m := d).mp
        simpa using hlt.trans_le hDim
    exact ih (Over.mk (I.subschemeι ≫ X.hom)) (I.subschemeι ≫ j)
      (by rw [Category.assoc, hj]; rfl) (p L)
      (globallyGeneratedClass_pullback _ ⟨M, hM, rfl⟩) hDimI (p a * p L) hTop


set_option backward.isDefEq.respectTransparency false in
/-- A fixed projective factor supplies its own initial finite degree budget. -/
theorem exists_projective_cartierCutChain {N d : ℕ}
    (X : Over S) (j : X.left ⟶ P[N]) [IsClosedImmersion j]
    (hj : j ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
    (L : LineBundleClass X.left) (hG : globallyGeneratedClass L)
    (hDim : topologicalKrullDim X.left ≤ (d : WithBot ℕ∞)) :
    ∃ cap : ℕ, CartierCutChainDegreeBound d X L cap := by
  let : X.left.Over S := ⟨X.hom⟩
  let m := mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d L) 1
  exact ⟨m.toNat, projective_cartierCutChain_of_topEuler_bound N d m.toNat
    X j hj L hG hDim 1 (Int.self_le_toNat m)⟩

end
end GonalityDensity

#print axioms GonalityDensity.projective_cartierCutChain_of_topEuler_bound
#print axioms GonalityDensity.exists_projective_cartierCutChain
