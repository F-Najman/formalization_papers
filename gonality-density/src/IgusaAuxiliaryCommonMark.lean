import IgusaAuxiliaryModuliMarked
import IgusaAuxiliaryTameOrbit

/-! Lifting any chosen supersingular full marking to a common fine multiple. -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaPrincipalMass IgusaMarkedTower IgusaTameAction IgusaTameComponents
open IgusaAuxiliaryModuli Matrix
open scoped MatrixGroups

namespace IgusaAuxiliaryCommon

noncomputable section

variable {N M : ℕ}

theorem reduceGL_secondDiagonal (hNM : N ∣ M) (d : (ZMod M)ˣ) :
    reduceGL hNM (secondDiagonal M d) = secondDiagonal N (ZMod.unitsMap hNM d) := by
  change GeneralLinearGroup.map (ZMod.castHom hNM (ZMod N)) (diagGL ![1, d]) =
    diagGL ![1, ZMod.unitsMap hNM d]
  rw [map_diagGL]
  congr 1
  funext i
  fin_cases i <;> simp [ZMod.unitsMap_def]

theorem reduceGL_toGL (hNM : N ∣ M) (g : SL(2, ZMod M)) :
    reduceGL hNM (SpecialLinearGroup.toGL g) =
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g) := by
  apply Units.ext
  rfl

theorem reduceGL_surjective [NeZero M] (hNM : N ∣ M) :
    Function.Surjective (reduceGL hNM) := by
  intro g
  let d := GeneralLinearGroup.det g
  let z := (secondDiagonal N d)⁻¹ * g
  have hz : z ∈ (SpecialLinearGroup.toGL : SL(2, ZMod N) →* GL (Fin 2) (ZMod N)).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    change GeneralLinearGroup.det ((secondDiagonal N d)⁻¹ * g) = 1
    rw [map_mul, map_inv, det_secondDiagonal, inv_mul_cancel]
  obtain ⟨b, hb⟩ := hz
  obtain ⟨a, ha⟩ := IgusaGonality.tameReduction_surjective 2 0 hNM
    ((1, b) : IgusaGonality.LevelGroup 2 0 N)
  have haa : SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) a.2 = b :=
    congrArg Prod.snd ha
  obtain ⟨D, hD⟩ := ZMod.unitsMap_surjective hNM d
  refine ⟨secondDiagonal M D * SpecialLinearGroup.toGL a.2, ?_⟩
  rw [map_mul, reduceGL_secondDiagonal, hD, reduceGL_toGL, haa, hb]
  exact mul_inv_cancel_left _ _

/-- At retained levels one and two, a determinant scaling reduces to the identity. -/
theorem reduceGL_secondDiagonal_eq_one (hNM : N ∣ M) (hN₀ : 0 < N) (hN₂ : N ≤ 2)
    (d : (ZMod M)ˣ) : reduceGL hNM (secondDiagonal M d) = 1 := by
  rw [reduceGL_secondDiagonal]
  have h : ZMod.unitsMap hNM d = 1 := by
    have hN : N = 1 ∨ N = 2 := by omega
    rcases hN with h | h <;> subst N
    · exact Subsingleton.elim _ _
    · exact (show ∀ u : (ZMod 2)ˣ, u = 1 by decide) _
  rw [h, map_one]

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] [NeZero M]

omit [Fact p.Prime] [CharP K p] in
set_option backward.isDefEq.respectTransparency false in
/-- Every selected supersingular marking lifts to any finer tame multiple, on its original
supersingular elliptic curve. -/
theorem exists_reduceMark_eq (T : Mark K p N) (hNM : N ∣ M) (hM : (M : K) ≠ 0)
    (h3M : 3 ≤ M) :
    ∃ S : Mark K p M, reduceMark S hNM T.tame T.fine = T := by
  classical
  let : NeZero (M : K) := ⟨hM⟩
  obtain ⟨q, hq⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K M
  let ζ := Additive.ofMul hq.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) M := IsPrimitiveRoot.coe_units_iff.mp (by
    change IsPrimitiveRoot (((hq.toRootsOfUnity : rootsOfUnity M K) : Kˣ) : K) M
    rwa [hq.val_toRootsOfUnity_coe])
  obtain ⟨b⟩ := nonempty_weilBases T.model.equation M hM ζ hζ
  let α : MarkingOf M T.model := (fullLevelEquivBasis T.model.equation M hM).symm b.val
  let rα : MarkingOf N T.model := (restrictLevel hNM T.tame hM).app _ α
  obtain ⟨g, hg⟩ := IgusaAuxiliaryTameOrbit.exists_changeMark T.tame
    (𝟙 (Spec (.of K))) T.model.equation.toEllipticCurveGeom rα T.marking
  obtain ⟨G, hG⟩ := reduceGL_surjective hNM g
  let S : Mark K p M := ⟨hM, h3M, ⟨T.model, changeMark G α⟩⟩
  have hm : (restrictLevel hNM T.tame hM).app _ (changeMark G α) = T.marking := by
    rw [restrictLevel_changeMark, hG]
    exact hg
  refine ⟨S, ?_⟩
  cases T
  simp only [reduceMark, S, hm]

#print axioms reduceGL_surjective
#print axioms reduceGL_secondDiagonal_eq_one
#print axioms exists_reduceMark_eq

end

end IgusaAuxiliaryCommon
