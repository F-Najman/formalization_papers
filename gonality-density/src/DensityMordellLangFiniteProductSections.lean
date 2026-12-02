import DensityMordellLangExternalSections
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Section counts of an external line on a finite product

Induction splits off the first factor, and binary flat base change
computes each step.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

/-- Sections of a line class with the structure morphism supplied by
an object in the over category. -/
def overLineBundleSectionFinrank (X : Over B) (a : LineBundleClass X.left) : ℕ :=
  letI : X.left.Over B := ⟨X.hom⟩
  lineBundleSectionFinrank k a

private def isLimit_headTailProduct {n : ℕ} (X : Fin (n + 1) → Over B) :
    IsLimit (BinaryFan.mk (Pi.π X 0)
      (Pi.lift (fun i : Fin n => Pi.π X i.succ))) := by
  let Y : Fin n → Over B := fun i => X i.succ
  let h : (∏ᶜ X) ⟶ X 0 := Pi.π X 0
  let t : (∏ᶜ X) ⟶ ∏ᶜ Y := Pi.lift fun i => Pi.π X i.succ
  change IsLimit (BinaryFan.mk h t)
  refine BinaryFan.isLimitMk
    (fun s => Pi.lift (fun i => Fin.cases s.fst (fun j => s.snd ≫ Pi.π Y j) i)) ?_ ?_ ?_
  · intro s
    exact Pi.lift_comp_π _ 0
  · intro s
    apply Pi.hom_ext
    intro i
    simp [t, Category.assoc]
  · intro s m h1 h2
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [h] using h1
    · have hj := congrArg (fun z => z ≫ Pi.π Y j) h2
      simpa [t, Category.assoc] using hj

set_option backward.isDefEq.respectTransparency false in
/-- The zeroth cohomology dimension of an external line on the actual
product is the product of the dimensions on the factors. -/
theorem overLineBundleSectionFinrank_external_prod {n : ℕ} (X : Fin n → Over B)
    (hX : ∀ i, letI : (X i).left.Over B := ⟨(X i).hom⟩; (X i).left.IsProjectiveOver k)
    (a : ∀ i, LineBundleClass (X i).left) :
    overLineBundleSectionFinrank (∏ᶜ X) (∏ i, LineBundleClass.pullback (Pi.π X i).left (a i)) =
      ∏ i, overLineBundleSectionFinrank (X i) (a i) := by
  classical
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    let P₀ := ∏ᶜ X
    have hP₀ : IsTerminal P₀ :=
      (isLimitEquivIsTerminalOfIsEmpty (Over B) _) (productIsProduct X)
    let e : P₀ ≅ Over.mk (𝟙 B) := hP₀.uniqueUpToIso Over.mkIdTerminal
    let e' := (Over.forget B).mapIso e
    have he' : e'.hom = P₀.hom := by
      change e.hom.left = _
      simpa using Over.w e.hom
    let : P₀.left.Over B := ⟨P₀.hom⟩
    have heIso : IsIso P₀.hom := he' ▸ inferInstanceAs (IsIso e'.hom)
    have hOver : P₀.hom.IsOver B := Scheme.isOver_spec P₀.left k
    change lineBundleSectionFinrank k (1 : LineBundleClass P₀.left) = 1
    rw [← LineBundleClass.mk_trivial, lineBundleSectionFinrank_mk,
      P₀.hom.finrank_cohomology_trivial_of_isIso k 0]
    exact (cohomologyZeroTrivialSpecLinearEquiv k (CommRingCat.of k)).finrank_eq.trans
      (Module.finrank_self k)
  | succ n ih =>
    let X' : Fin n → Over B := fun i => X i.succ
    let Q := ∏ᶜ X'
    let P₀ := ∏ᶜ X
    let H := X 0
    let p : P₀ ⟶ H := Pi.π X 0
    let q : P₀ ⟶ Q := Pi.lift fun i => Pi.π X i.succ
    let b : LineBundleClass Q.left := ∏ i, LineBundleClass.pullback (Pi.π X' i).left (a i.succ)
    let : H.left.Over B := ⟨H.hom⟩
    let : Q.left.Over B := ⟨Q.hom⟩
    let : P₀.left.Over B := ⟨P₀.hom⟩
    have hProj : H.left.IsProjectiveOver k := hX 0
    have hp : p.left.IsOver B := ⟨Over.w p⟩
    have hq : q.left.IsOver B := ⟨Over.w q⟩
    have hPull : IsPullback p.left q.left (H.left ↘ B) (Q.left ↘ B) :=
      Over.isPullback_of_binaryFan_isLimit _ (isLimit_headTailProduct X)
    have hClass : (∏ i, LineBundleClass.pullback (Pi.π X i).left (a i)) =
        LineBundleClass.pullback p.left (a 0) * LineBundleClass.pullback q.left b := by
      rw [Fin.prod_univ_succ]
      congr 1
      change _ = (LineBundleClass.pullbackHom q.left) (∏ i, _)
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
      have hh : q ≫ Pi.π X' i = Pi.π X i.succ := Pi.lift_comp_π _ _
      rw [show q.left ≫ (Pi.π X' i).left = _ from congrArg Over.Hom.left hh]
    rw [hClass, Fin.prod_univ_succ, ← ih X' (fun i => hX i.succ) (fun i => a i.succ)]
    obtain ⟨A, ha⟩ := LineBundleClass.mk_surjective (a 0)
    obtain ⟨C, hc⟩ := LineBundleClass.mk_surjective b
    change lineBundleSectionFinrank k _ = lineBundleSectionFinrank k (a 0) *
      lineBundleSectionFinrank k b
    rw [← ha, ← hc]
    exact lineBundleSectionFinrank_external_mul k p.left q.left hPull A C

end
end GonalityDensity

#print axioms GonalityDensity.overLineBundleSectionFinrank_external_prod
