import IgusaPrincipalMassEichler
import IgusaComponentDegreeBound

/-! # The single supersingular point at tame level three in characteristic two -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti IsLocalRing
open IgusaPrincipalMass IgusaFullLevelUniversal
namespace IgusaLevelThreeBinary
noncomputable section

abbrev K := AlgebraicClosure (ZMod 2)
local instance : DecidableEq K := Classical.decEq _
theorem three_ne_zero : (3 : K) ≠ 0 :=
  (not_congr (CharP.cast_eq_zero_iff K 2 3)).mpr (by decide)

theorem principalIndex_three : IgusaGonality.principalIndex 3 = 12 := by
  have h := IgusaGonality.two_mul_principalIndex_eq_card_SL (N := 3) (by decide)
  rw [natCard_SL_fin_two_zmod] at h
  change 2 * IgusaGonality.principalIndex 3 = 24 at h
  omega

variable (ζ : Additive (rootsOfUnity 3 K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) 3)

include hζ in
/-- Every supersingular point with the prescribed pairing is the classifying point of the same marked model. -/
theorem exists_mark :
    ∃ (s : SupersingularModel K 2) (α : OrientedLevel s.equation 3 three_ne_zero ζ),
      ∀ y : SupersingularPoints K 2 3 three_ne_zero ζ, classifyFullLevel α.val = y.val := by
  have hc := card_supersingularPoints_nat (p := 2) (N := 3) (K := K) (by decide) (by decide) three_ne_zero ζ hζ
  rw [principalIndex_three] at hc
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv] at hc
  obtain ⟨hs, ⟨y⟩⟩ := Nat.card_eq_one_iff_unique.mp hc
  obtain ⟨s,α,hy⟩ := y.property
  exact ⟨s,α,fun t => hy.trans (congrArg Subtype.val (hs.elim y t))⟩

/-- The first positive level in characteristic two has trivial unit group and every
rational function descends to tame level three. -/
theorem first_level_all_descend (s : SupersingularModel K 2)
    (α : OrientedLevel s.equation 3 three_ne_zero ζ) :
    let x := classifyFullLevel α.val (closedPoint K)
    let f := componentPrimitiveMap K 3 three_ne_zero (by decide) x 2 0
    letI : IsIntegral (componentPrimitive K 3 three_ne_zero (by decide) x 2 0) := componentPrimitive_integral K 3 three_ne_zero (by decide) 2 s.equation s.supersingular α.val 0
    letI : IsDominant f := IgusaIntegralCover.dominant (componentFamily K 3 three_ne_zero (by decide) x).curve 2
      (componentChar K 3 three_ne_zero (by decide) x 2) 0
    Function.Surjective f.functionFieldMap.hom := by
  obtain ⟨_,_,e,he⟩ := IgusaComponentFields.absolute 3 three_ne_zero (by decide) 2 s.equation s.supersingular α.val 0
  dsimp only
  intro z
  apply (he z).mp
  intro a
  have hall : ∀ b : (ZMod 2)ˣ, b = 1 := by decide
  have ha : a = 1 := hall a
  rw [ha, map_one]
  rfl

include hζ in
/-- For any prescribed primitive pairing there is a marked component containing the entire
supersingular pairing fibre. The one-place bound is the full numerical coefficient of
Lemma 7.3 in this case, since the effective index of Γ(3) is 12 and p = 2. -/
theorem wild_bounds_for_pairing :
    ∃ (s : SupersingularModel K 2) (α : OrientedLevel s.equation 3 three_ne_zero ζ),
      (∀ y : SupersingularPoints K 2 3 three_ne_zero ζ, classifyFullLevel α.val = y.val) ∧
      ∀ n : ℕ, IgusaComponentDegreeBound.BoundAt K 3 three_ne_zero (by decide)
        2 s.equation s.supersingular α.val n := by
  obtain ⟨s, α, hall⟩ := exists_mark ζ hζ
  exact ⟨s, α, hall, fun n => IgusaComponentDegreeBound.marked_bound K 3 three_ne_zero
    (by decide) 2 s.equation s.supersingular α.val n⟩

end
end IgusaLevelThreeBinary
