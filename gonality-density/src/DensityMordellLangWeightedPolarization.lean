import DensityMordellLangWeightedDifference
import DensityMordellLangWeightedLineBundle
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct

/-!
# Rémond's comparison line bundles

The pullback by the weighted adjacent-difference map is compared with
two copies of the product polarization. Its complement is the pullback
of a globally generated bundle by the weighted adjacent-sum map.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "Z" => (∏ᶜ fun _ : Fin n => G)

/-- The external product polarization on the target of the difference map. -/
def differenceTargetClass (c : LineBundleClass J.toScheme) : LineBundleClass (Z).left :=
  ∏ i : Fin n, LineBundleClass.pullback (Pi.π (fun _ : Fin n => G) i).left c

private abbrev scaledCoordinate {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : (∏ᶜ X) ⟶ G :=
  (Pi.π X i ≫ e i) ^ w i

/-- Rémond's product polarization, with the two endpoint factors
occurring once and every interior factor twice. -/
def weightedFactorClass {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (c : LineBundleClass J.toScheme) :
    LineBundleClass (∏ᶜ X).left :=
  ∏ i : Fin n, LineBundleClass.pullback (scaledCoordinate e w i.succ).left c *
    LineBundleClass.pullback (scaledCoordinate e w i.castSucc).left c

/-- The adjacent sums of coordinates scaled by their weights. -/
def weightedAbelianSum {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    (w : Fin (n + 1) → ℕ) : (∏ᶜ X) ⟶ Z :=
  Pi.lift fun i : Fin n => scaledCoordinate e w i.succ * scaledCoordinate e w i.castSucc

private theorem pullback_differenceTargetClass {Y : Over B} (g : Y ⟶ Z)
    (c : LineBundleClass J.toScheme) :
    LineBundleClass.pullback g.left (differenceTargetClass (n := n) c) =
      ∏ i : Fin n, LineBundleClass.pullback (g ≫ Pi.π (fun _ : Fin n => G) i).left c := by
  change LineBundleClass.pullbackHom g.left
    (∏ i : Fin n, LineBundleClass.pullback (Pi.π (fun _ : Fin n => G) i).left c) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact LineBundleClass.pullback_comp _ _ _

private theorem weightedDifference_projection {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (i : Fin n) :
    weightedAbelianDifference e w ≫ Pi.π (fun _ : Fin n => G) i =
      scaledCoordinate e w i.succ / scaledCoordinate e w i.castSucc := by
  simp only [weightedAbelianDifference, variedAbelianDifference, Pi.lift_comp_π,
    MonObj.comp_pow, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Twice the weighted product polarization is the tensor product of
the weighted sum and difference pullbacks. -/
theorem weightedSum_mul_weightedDifference_class {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (c : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left c = c) (hCube : CubicalLineBundleClass J c) :
    LineBundleClass.pullback (weightedAbelianSum e w).left (differenceTargetClass (n := n) c) *
      LineBundleClass.pullback (weightedAbelianDifference e w).left
        (differenceTargetClass (n := n) c) = weightedFactorClass e w c ^ 2 := by
  rw [pullback_differenceTargetClass, pullback_differenceTargetClass, ← Finset.prod_mul_distrib]
  change _ = (∏ i : Fin n, _) ^ 2
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [weightedDifference_projection, weightedAbelianSum, Pi.lift_comp_π]
  exact abelianPullbackClass_parallelogram J c hSym hCube _
    (Additive.ofMul (scaledCoordinate e w i.succ))
    (Additive.ofMul (scaledCoordinate e w i.castSucc))

private theorem exists_globallyGenerated_prod {Y : Scheme.{u}} {I : Type*}
    (s : Finset I) (K : I → InvertibleSheaf Y)
    (hK : ∀ i ∈ s, (K i).IsGloballyGenerated) :
    ∃ L : InvertibleSheaf Y, LineBundleClass.mk L = ∏ i ∈ s, LineBundleClass.mk (K i) ∧
      L.IsGloballyGenerated := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨InvertibleSheaf.trivial Y, by simp, InvertibleSheaf.isGloballyGenerated_trivial Y⟩
  | insert i s hi ih =>
    obtain ⟨L, hL, hGen⟩ := ih (fun j hj => hK j (Finset.mem_insert_of_mem hj))
    exact ⟨(K i).tensorProduct L, by rw [LineBundleClass.mk_tensorProduct, hL,
      Finset.prod_insert hi], (hK i (Finset.mem_insert_self _ _)).tensorProduct hGen⟩

/-- The weighted product polarization has a globally generated representative. -/
theorem exists_globallyGenerated_weighted_factor {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (L : InvertibleSheaf J.toScheme)
    (hL : L.IsGloballyGenerated) :
    ∃ M : InvertibleSheaf (∏ᶜ X).left,
      LineBundleClass.mk M = weightedFactorClass e w (LineBundleClass.mk L) ∧
      M.IsGloballyGenerated := by
  obtain ⟨M, hM, hGen⟩ := exists_globallyGenerated_prod (Y := (∏ᶜ X).left) Finset.univ
    (fun i : Fin n => ((InvertibleSheaf.pullback (scaledCoordinate e w i.succ).left).obj L).tensorProduct
      ((InvertibleSheaf.pullback (scaledCoordinate e w i.castSucc).left).obj L))
    (fun _ _ => (hL.pullback _).tensorProduct (hL.pullback _))
  refine ⟨M, ?_, hGen⟩
  simpa only [weightedFactorClass, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.pullback_mk] using hM

/-- The auxiliary comparison class used to bound all divisor
restrictions in Proposition 2.1 has a globally generated representative. -/
theorem exists_globallyGenerated_weighted_complement {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (L : InvertibleSheaf J.toScheme)
    (hL : L.IsGloballyGenerated)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L)) :
    let c := LineBundleClass.mk L
    ∃ M : InvertibleSheaf (∏ᶜ X).left,
      LineBundleClass.mk M = weightedFactorClass e w c ^ 2 /
        LineBundleClass.pullback (weightedAbelianDifference e w).left
          (differenceTargetClass (n := n) c) ∧ M.IsGloballyGenerated := by
  let c := LineBundleClass.mk L
  let g := weightedAbelianSum e w
  obtain ⟨M, hM, hGen⟩ := exists_globallyGenerated_prod (Y := (∏ᶜ X).left) Finset.univ
    (fun i : Fin n => (InvertibleSheaf.pullback
      (g ≫ Pi.π (fun _ : Fin n => G) i).left).obj L) (fun _ _ => hL.pullback _)
  refine ⟨M, ?_, hGen⟩
  apply eq_div_iff_mul_eq'.mpr
  rw [hM]
  simp only [← LineBundleClass.pullback_mk, ← pullback_differenceTargetClass]
  exact weightedSum_mul_weightedDifference_class e w c hSym hCube

end
end GonalityDensity

#print axioms GonalityDensity.weightedSum_mul_weightedDifference_class
#print axioms GonalityDensity.exists_globallyGenerated_weighted_factor
#print axioms GonalityDensity.exists_globallyGenerated_weighted_complement
