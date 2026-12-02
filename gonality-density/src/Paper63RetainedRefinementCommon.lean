import Paper63RetainedRefinement
import Mathlib.Data.Nat.GCD.Prime

/-! Any two rational fine presentations have the same coarse open through a common multiple. -/

open AlgebraicGeometry CategoryTheory
open IgusaAuxiliaryModuli Theorem13
open scoped MatrixGroups

namespace Paper63RetainedRefinement

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {N M L : ℕ}

/-- Successive reductions of a level matrix agree with reducing directly. -/
theorem reduceGL_comp (hNM : N ∣ M) (hML : M ∣ L) :
    (reduceGL hNM).comp (reduceGL hML) = reduceGL (hNM.trans hML) := by
  rw [reduceGL, reduceGL, reduceGL, ← Matrix.GeneralLinearGroup.map_comp]
  congr 1
  exact Subsingleton.elim _ _

/-- Subgroup pullback agrees along successive fine presentations. -/
theorem comap_reduceGL_comp (hNM : N ∣ M) (hML : M ∣ L)
    (G : Subgroup (GL (Fin 2) (ZMod N))) :
    (G.comap (reduceGL hNM)).comap (reduceGL hML) =
      G.comap (reduceGL (hNM.trans hML)) := by
  rw [Subgroup.comap_comap, reduceGL_comp]

variable {A B C : ℕ} [NeZero A] [NeZero B] [NeZero C]
    (hNA : N ∣ A) (hNB : N ∣ B) (hAC : A ∣ C) (hBC : B ∣ C)
    (G : Subgroup (GL (Fin 2) (ZMod N)))

private def commonRefinementTo (hNA : N ∣ A) (hAC : A ∣ C)
    (hA : 4 ≤ A) (hC : 4 ≤ C) :
    rationalCoarseOpen C (G.comap (reduceGL (hNA.trans hAC))) hC ≅
      rationalCoarseOpen A (G.comap (reduceGL hNA)) hA :=
  eqToIso (congrArg (fun H ↦ rationalCoarseOpen C H hC) (comap_reduceGL_comp hNA hAC G).symm) ≪≫
    rationalCoarseRefinementIso hAC (G.comap (reduceGL hNA)) hA hC

private theorem eqToIso_over {J H : Subgroup (GL (Fin 2) (ZMod C))}
    (e : J = H) (hC : 4 ≤ C) :
    (eqToIso (congrArg (fun S ↦ rationalCoarseOpen C S hC) e)).hom ≫
      rationalCoarseStructure C H hC = rationalCoarseStructure C J hC := by
  subst H
  simp

private theorem commonRefinementTo_over (hNA : N ∣ A) (hAC : A ∣ C)
    (hA : 4 ≤ A) (hC : 4 ≤ C) :
    (commonRefinementTo G hNA hAC hA hC).hom ≫
      rationalCoarseStructure A (G.comap (reduceGL hNA)) hA =
      rationalCoarseStructure C (G.comap (reduceGL (hNA.trans hAC))) hC := by
  simp only [commonRefinementTo, Iso.trans_hom, Category.assoc, rationalCoarseRefinementIso_over]
  exact eqToIso_over (comap_reduceGL_comp hNA hAC G).symm hC

private theorem eqToIso_diamond {J H : Subgroup (GL (Fin 2) (ZMod C))}
    (e : J = H) (hC : 4 ≤ C) (u : (ZMod C)ˣ) :
    (rationalCoarseScalarDiamond J hC u).hom ≫
      (eqToIso (congrArg (fun S ↦ rationalCoarseOpen C S hC) e)).hom =
      (eqToIso (congrArg (fun S ↦ rationalCoarseOpen C S hC) e)).hom ≫
        (rationalCoarseScalarDiamond H hC u).hom := by
  subst H
  simp

private theorem commonRefinementTo_diamond (hNA : N ∣ A) (hAC : A ∣ C)
    (hA : 4 ≤ A) (hC : 4 ≤ C) (u : (ZMod C)ˣ) :
    (rationalCoarseScalarDiamond (G.comap (reduceGL (hNA.trans hAC))) hC u).hom ≫
      (commonRefinementTo G hNA hAC hA hC).hom =
      (commonRefinementTo G hNA hAC hA hC).hom ≫
        (rationalCoarseScalarDiamond (G.comap (reduceGL hNA)) hA (ZMod.unitsMap hAC u)).hom := by
  simp only [commonRefinementTo, Iso.trans_hom, ← Category.assoc]
  rw [eqToIso_diamond (comap_reduceGL_comp hNA hAC G).symm hC u]
  simp only [Category.assoc, rationalCoarseRefinementIso_diamond]

/-- Two fine presentations of the same retained-level subgroup are canonically
identified through the coarse open of any common fine refinement. -/
def rationalCoarseCommonRefinementIso (hA : 4 ≤ A) (hB : 4 ≤ B) (hC : 4 ≤ C) :
    rationalCoarseOpen A (G.comap (reduceGL hNA)) hA ≅
      rationalCoarseOpen B (G.comap (reduceGL hNB)) hB :=
  (commonRefinementTo G hNA hAC hA hC).symm ≪≫ commonRefinementTo G hNB hBC hB hC

@[reassoc]
theorem rationalCoarseCommonRefinementIso_over (hA : 4 ≤ A) (hB : 4 ≤ B) (hC : 4 ≤ C) :
    (rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC).hom ≫
      rationalCoarseStructure B (G.comap (reduceGL hNB)) hB =
      rationalCoarseStructure A (G.comap (reduceGL hNA)) hA := by
  change ((commonRefinementTo G hNA hAC hA hC).inv ≫
    (commonRefinementTo G hNB hBC hB hC).hom) ≫ _ = _
  rw [Category.assoc, commonRefinementTo_over, ← commonRefinementTo_over G hNA hAC hA hC,
    Iso.inv_hom_id_assoc]

/-- A scalar at the common level induces the same diamond in both rational presentations. -/
@[reassoc]
theorem rationalCoarseCommonRefinementIso_diamond (hA : 4 ≤ A) (hB : 4 ≤ B) (hC : 4 ≤ C)
    (u : (ZMod C)ˣ) :
    (rationalCoarseScalarDiamond (G.comap (reduceGL hNA)) hA (ZMod.unitsMap hAC u)).hom ≫
      (rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC).hom =
      (rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC).hom ≫
        (rationalCoarseScalarDiamond (G.comap (reduceGL hNB)) hB (ZMod.unitsMap hBC u)).hom := by
  let a := commonRefinementTo G hNA hAC hA hC
  let b := commonRefinementTo G hNB hBC hB hC
  let dA := (rationalCoarseScalarDiamond (G.comap (reduceGL hNA)) hA (ZMod.unitsMap hAC u)).hom
  let dB := (rationalCoarseScalarDiamond (G.comap (reduceGL hNB)) hB (ZMod.unitsMap hBC u)).hom
  let dC := (rationalCoarseScalarDiamond (G.comap (reduceGL (hNA.trans hAC))) hC u).hom
  have ha : dC ≫ a.hom = a.hom ≫ dA :=
    commonRefinementTo_diamond G hNA hAC hA hC u
  have hb : dC ≫ b.hom = b.hom ≫ dB :=
    commonRefinementTo_diamond G hNB hBC hB hC u
  change dA ≫ (a.inv ≫ b.hom) = (a.inv ≫ b.hom) ≫ dB
  apply (cancel_epi a.hom).mp
  calc
    a.hom ≫ dA ≫ a.inv ≫ b.hom = (dC ≫ a.hom) ≫ a.inv ≫ b.hom := by
      rw [← Category.assoc a.hom dA, ← ha]
    _ = dC ≫ b.hom := by simp
    _ = b.hom ≫ dB := hb
    _ = a.hom ≫ (a.inv ≫ b.hom) ≫ dB := by simp

/-- Diamonds given by any two scalars at fine level agree when their reductions at the
retained level coincide. -/
theorem rationalCoarseCommonRefinementIso_diamond_of_unitsMap_eq
    (hA : 4 ≤ A) (hB : 4 ≤ B) (hC : 4 ≤ C)
    (uA : (ZMod A)ˣ) (uB : (ZMod B)ˣ) (hu : ZMod.unitsMap hNA uA = ZMod.unitsMap hNB uB) :
    (rationalCoarseScalarDiamond (G.comap (reduceGL hNA)) hA uA).hom ≫
      (rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC).hom =
      (rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC).hom ≫
        (rationalCoarseScalarDiamond (G.comap (reduceGL hNB)) hB uB).hom := by
  obtain ⟨u, h⟩ := ZMod.unitsMap_surjective hBC uB
  have huA : ZMod.unitsMap hNA uA = ZMod.unitsMap hNA (ZMod.unitsMap hAC u) := by
    rw [hu, ← h]
    exact congrArg (fun f : (ZMod C)ˣ →* (ZMod N)ˣ ↦ f u)
      ((ZMod.unitsMap_comp hNB hBC).trans (ZMod.unitsMap_comp hNA hAC).symm)
  rw [rationalCoarseScalarDiamond_eq_of_unitsMap_eq hNA G hA _ _ huA, ← h]
  exact rationalCoarseCommonRefinementIso_diamond hNA hNB hAC hBC G hA hB hC u

/-- The diamonds defined by a retained-level scalar agree across arbitrary fine presentations. -/
@[reassoc]
theorem rationalCoarseCommonRefinementIso_retainedDiamond
    (hA : 4 ≤ A) (hB : 4 ≤ B) (hC : 4 ≤ C) (u : (ZMod N)ˣ) :
    (rationalCoarseRetainedDiamond hNA G hA u).hom ≫
      (rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC).hom =
      (rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC).hom ≫
        (rationalCoarseRetainedDiamond hNB G hB u).hom := by
  let a := (ZMod.unitsMap_surjective hNA u).choose
  let b := (ZMod.unitsMap_surjective hNB u).choose
  change (rationalCoarseScalarDiamond _ hA a).hom ≫ _ =
    _ ≫ (rationalCoarseScalarDiamond _ hB b).hom
  exact rationalCoarseCommonRefinementIso_diamond_of_unitsMap_eq hNA hNB hAC hBC G hA hB hC a b
    ((ZMod.unitsMap_surjective hNA u).choose_spec.trans (ZMod.unitsMap_surjective hNB u).choose_spec.symm)

omit [NeZero C] in
/-- Two prime-to-`p` fine presentations have a prime-to-`p` common refinement
realizing the canonical comparison of their rational coarse opens. -/
theorem exists_primeTo_commonRefinement {p : ℕ} (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hpB : ¬ p ∣ B) (hA : 4 ≤ A) (hB : 4 ≤ B) :
    ∃ C : ℕ, A ∣ C ∧ B ∣ C ∧ ¬ p ∣ C ∧ 4 ≤ C ∧
      ∃ e : rationalCoarseOpen A (G.comap (reduceGL hNA)) hA ≅
          rationalCoarseOpen B (G.comap (reduceGL hNB)) hB,
        e.hom ≫ rationalCoarseStructure B (G.comap (reduceGL hNB)) hB =
          rationalCoarseStructure A (G.comap (reduceGL hNA)) hA := by
  let C := A.lcm B
  have hAC : A ∣ C := Nat.dvd_lcm_left A B
  have hBC : B ∣ C := Nat.dvd_lcm_right A B
  have hCpos : 0 < C := Nat.lcm_pos (NeZero.pos A) (NeZero.pos B)
  have hC : 4 ≤ C := hA.trans (Nat.le_of_dvd hCpos hAC)
  let : NeZero C := ⟨hCpos.ne'⟩
  have hpC : ¬ p ∣ C := fun h ↦ (hp.dvd_lcm.mp h).elim hpA hpB
  exact ⟨C, hAC, hBC, hpC, hC, rationalCoarseCommonRefinementIso hNA hNB hAC hBC G hA hB hC,
    rationalCoarseCommonRefinementIso_over hNA hNB hAC hBC G hA hB hC⟩

#print axioms rationalCoarseCommonRefinementIso
#print axioms rationalCoarseCommonRefinementIso_over
#print axioms rationalCoarseCommonRefinementIso_diamond
#print axioms rationalCoarseCommonRefinementIso_diamond_of_unitsMap_eq
#print axioms rationalCoarseCommonRefinementIso_retainedDiamond
#print axioms exists_primeTo_commonRefinement

end
end Paper63RetainedRefinement
