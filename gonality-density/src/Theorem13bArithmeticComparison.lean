import Theorem13bArithmeticDiamond
import Theorem12ArithmeticFullFamily

/-! # The change of marking on the actual arithmetic special fibre -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaTameAction Theorem12FullLevel IgusaAuxiliaryModuli
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {B : Scheme} {N : ℕ} [NeZero N] (hn : ∀ b : B, (N : B.residueField b) ≠ 0)
variable {k : Type} [Field k] (t : Spec (.of k) ⟶ B) (hk : (N : k) ≠ 0) (hl : 3 ≤ N)
variable (G : Subgroup (GL (Fin 2) (ZMod N)))

/-- The arithmetic full-level projection is equivariant for the original matrices in G. -/
@[reassoc] theorem fieldProjection_action (m : Gᵐᵒᵖ) :
    (schemeIso hk hl m.unop.val).hom ≫ fieldProjection N hn t hk hl =
      fieldProjection N hn t hk hl ≫ ((arithmeticAction N hn hl G) m).asIso.hom := by
  let a := universalMark k N hk hl
  let F := fieldProjection N hn t hk hl
  let R := represents N hn hl
  let U := universalFamily k N hk hl
  let V : EllObj B := ⟨U.base, U.structureMap ≫ t, U.curve⟩
  have H := classify_fieldProjection N hn t hk hl a
  rw [show classifyFullLevel a = 𝟙 _ from classify_universalMark k N hk hl] at H
  have H₀ := (Category.id_comp _).symm.trans H
  have H₁ := classify_fieldProjection N hn t hk hl (changeMark m.unop.val a)
  rw [classify_changeMark hk hl, show classifyFullLevel a = 𝟙 _ from classify_universalMark k N hk hl] at H₁
  rw [Category.id_comp] at H₁
  rw [H₁, H₀]
  change (((R.homEquiv (X := V)).symm (changeMark m.unop.val a)).base) =
    ((R.homEquiv (X := V)).symm a ≫ (arithmeticFamilyAction N hn hl G m).asIso.hom).base
  congr 1
  apply R.homEquiv.injective
  change _ = R.homEquiv (_ ≫ R.transportHom _)
  rw [R.homEquiv_comp_transportHom, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Two field-model points over the same base point are determined by their
images in the arithmetic full marking scheme. -/
theorem fieldProjection_ext {L : Type} [Field L] (a b : Spec (.of L) ⟶ fullLevelScheme k N)
    (he : a ≫ fieldProjection N hn t hk hl = b ≫ fieldProjection N hn t hk hl)
    (hb : a ≫ (fullLevelSchemeOver k N hk hl).hom = b ≫ (fullLevelSchemeOver k N hk hl).hom) :
    a = b := by
  let e := fieldIso N hn t hk hl
  apply (cancel_mono e.inv).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using he
  · have H : e.inv ≫ pullback.snd _ _ = (fullLevelSchemeOver k N hk hl).hom := by
      rw [← fieldIso_over N hn t hk hl, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc, H] using hb

#print axioms fieldProjection_action
#print axioms fieldProjection_ext
end
end Theorem13
