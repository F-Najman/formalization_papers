import Theorem13bRationalCompactIntegral
import IgusaAuxiliaryModuli

/-! # The rational modular curve at every positive level -/
open AlgebraicGeometry CategoryTheory
open IgusaAuxiliaryModuli
open scoped MatrixGroups

namespace Theorem13
noncomputable section

private abbrev auxiliaryLevel (N : ℕ) := 4 * N
private theorem dvd_auxiliaryLevel (N : ℕ) : N ∣ auxiliaryLevel N :=
  dvd_mul_left N 4
private instance auxiliaryLevel_neZero (N : ℕ) [NeZero N] : NeZero (auxiliaryLevel N) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne N)⟩
private theorem auxiliaryLevel_fine (N : ℕ) [NeZero N] : 4 ≤ auxiliaryLevel N :=
  Nat.le_mul_of_pos_right _ (NeZero.pos N)

variable (N : ℕ) [NeZero N] (G : Subgroup (GL (Fin 2) (ZMod N)))

private abbrev auxiliarySubgroup : Subgroup (GL (Fin 2) (ZMod (auxiliaryLevel N))) :=
  G.comap (reduceGL (dvd_auxiliaryLevel N))

/-- The rational modular curve over ℚ, using the pullback subgroup at level `4 * N` at small levels. -/
def paperXGOver : Over (Spec (.of ℚ)) :=
  if h : 4 ≤ N then Over.mk (rationalXGStructure N G h)
  else Over.mk (rationalXGStructure (auxiliaryLevel N) (auxiliarySubgroup N G) (auxiliaryLevel_fine N))

/-- The rational modular curve attached to the subgroup at positive level. -/
abbrev paperXG : Scheme := (paperXGOver N G).left

/-- The structure morphism of the rational modular curve. -/
abbrev paperXGStructure : paperXG N G ⟶ Spec (.of ℚ) := (paperXGOver N G).hom

theorem paperXGOver_eq_of_four_le (h : 4 ≤ N) :
    paperXGOver N G = Over.mk (rationalXGStructure N G h) :=
  dite_eq_left h

theorem paperXGOver_eq_of_lt_four (h : N < 4) :
    paperXGOver N G =
      Over.mk (rationalXGStructure (4 * N) (G.comap (reduceGL (dvd_mul_left N 4)))
        (auxiliaryLevel_fine N)) :=
  dite_eq_right (Nat.not_le_of_lt h)

/-- The all-level model agrees over ℚ with the full-level quotient compactification at fine levels. -/
def paperXGIsoOfFourLe (h : 4 ≤ N) : paperXG N G ≅ rationalXG N G h :=
  (Over.forget (Spec (.of ℚ))).mapIso (eqToIso (paperXGOver_eq_of_four_le N G h))

@[reassoc]
theorem paperXGIsoOfFourLe_over (h : 4 ≤ N) :
    (paperXGIsoOfFourLe N G h).hom ≫ rationalXGStructure N G h = paperXGStructure N G :=
  Over.w (eqToIso (paperXGOver_eq_of_four_le N G h)).hom

instance paperXG_isProper : IsProper (paperXGStructure N G) := by
  change (fun Y : Over (Spec (.of ℚ)) ↦ IsProper Y.hom) (paperXGOver N G)
  unfold paperXGOver
  split <;> exact rationalXG_isProper _ _ _

instance paperXG_locallyOfFiniteType : LocallyOfFiniteType (paperXGStructure N G) := inferInstance

instance paperXG_smooth : Smooth (paperXGStructure N G) := by
  change (fun Y : Over (Spec (.of ℚ)) ↦ Smooth Y.hom) (paperXGOver N G)
  unfold paperXGOver
  split <;> exact rationalXG_smooth _ _ _

theorem paperXG_dimension : topologicalKrullDim (paperXG N G) = 1 := by
  change (fun Y : Over (Spec (.of ℚ)) ↦ topologicalKrullDim Y.left = 1) (paperXGOver N G)
  unfold paperXGOver
  split <;> exact rationalXG_dimension _ _ _

#print axioms paperXGOver_eq_of_four_le
#print axioms paperXGIsoOfFourLe_over
#print axioms paperXG_isProper
#print axioms paperXG_smooth
#print axioms paperXG_dimension
end
end Theorem13
