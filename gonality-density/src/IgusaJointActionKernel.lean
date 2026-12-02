import IgusaTameActionKernel
import IgusaAuxiliaryOrdinaryTransport
import IgusaAuxiliaryAffineCurve

/-! # The exact kernel at positive Igusa exponent -/

open AlgebraicGeometry CategoryTheory TauCeti
open IgusaChartAction IgusaFullLevelUniversal IgusaTameAction IgusaGonality IgusaMarkedTower
open IgusaAuxiliaryCurve
open scoped MatrixGroups

namespace IgusaMarkedTower.Mark
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

private abbrev E := (componentFamily K N T.tame T.fine T.point).curve
private abbrev c := componentChar K N T.tame T.fine T.point p

theorem jointMap_unit (hs : T.Stable) (n : ℕ) (u : (ZMod (p^(n+1)))ˣ) :
    T.jointMap hs n (u, 1) = (residualUnit
      (componentFamily K N T.tame T.fine T.point).curve p
      (componentChar K N T.tame T.fine T.point p) n u⁻¹).left := by
  have h₁ := T.jointMap_one hs n
  unfold jointMap at h₁ ⊢
  simp only [Prod.fst_one, Prod.snd_one, inv_one] at h₁
  have hunit : (residualUnit T.E p T.c n 1).left = 𝟙 _ :=
    congrArg (fun a : Aut (residualOver T.E p T.c n) => a.asIso.hom.left)
      (map_one (residualUnits T.E p T.c n))
  change (residualUnit T.E p T.c n 1).left ≫ _ = _ at h₁
  rw [hunit, Category.id_comp] at h₁
  let f : T.positive n ⟶ T.positive n := (residualUnit T.E p T.c n u⁻¹).left
  change f ≫ _ = f
  rw [h₁, Category.comp_id]

theorem unit_eq_one_of_jointFieldAction (hs : T.Stable) (n : ℕ)
    (u : (ZMod (p^(n+1)))ˣ) (hu : T.jointFieldAction hs n (u, 1) = 1) : u = 1 := by
  let : IsAffine (T.positive n) := chartAffine T (n+1)
  let a := T.jointIso hs n (u, 1)
  have hmap : a.hom = 𝟙 _ :=
    IgusaTameKernel.eq_id_of_pullback a.hom
      (fun z => congrArg (fun σ : (T.positive n).functionField ≃ₐ[K] _ => σ z) hu)
  have hleft : (residualUnit T.E p T.c n u⁻¹).left = 𝟙 _ :=
    (T.jointMap_unit hs n u).symm.trans hmap
  let ρ := residualUnits T.E p T.c n
  have hρ : ρ u⁻¹ = ρ 1 := by
    rw [map_one]
    exact Aut.ext (Iso.ext (Over.OverMorphism.ext hleft))
  have hg := componentPrimitive_generatorNonempty K N T.tame T.fine p
      T.model.equation T.model.supersingular T.marking n
  exact inv_eq_one.mp ((residualUnits_injective_of_nonempty T.E p T.c n) hρ)

private theorem tameFieldAction_eq_one_of_joint (hs : T.Stable) (n : ℕ)
    (g : LevelGroup p (n+1) N) (hg : T.jointFieldAction hs n g = 1) :
    T.tameFieldAction hs (1, g.2) = 1 := by
  ext z
  apply (T.projection n).functionFieldMap.hom.injective
  let a := (T.jointIso hs n g).hom
  let b := (componentIso T.tame T.fine T.point hs g.2).hom
  change (T.projection n).functionFieldMap (b.functionFieldMap z) =
    (1 : (T.positive n).functionField ≃ₐ[K] _)
      ((T.projection n).functionFieldMap z)
  rw [← hg]
  change (T.projection n).functionFieldMap (b.functionFieldMap z) =
    a.functionFieldMap ((T.projection n).functionFieldMap z)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    ← Scheme.Hom.functionFieldMap_comp]
  have hw : a ≫ T.projection n = T.projection n ≫ b :=
    IgusaAuxiliaryOrdinary.projection_jointMap T hs n g
  simp only [hw]

/-- If the tame field action has exactly its diagonal sign as kernel, the joint
action at every positive level also has exactly its diagonal sign as kernel. -/
theorem joint_kernel_of_tame (hs : T.Stable) (n : ℕ)
    (ht : (T.tameFieldAction hs).ker = signs p 0 N) :
    (T.jointFieldAction hs n).ker = signs p (n+1) N := by
  apply le_antisymm
  · intro g hg
    have hg₀ : (1, g.2) ∈ (T.tameFieldAction hs).ker :=
      T.tameFieldAction_eq_one_of_joint hs n g hg
    rw [ht] at hg₀
    obtain ⟨m, hm⟩ := hg₀
    let s := diagonalSign p (n+1) N ^ m
    have hs' : s ∈ signs p (n+1) N := ⟨m, rfl⟩
    have hsign : signs p (n+1) N ≤ (T.jointFieldAction hs n).ker :=
      Subgroup.zpowers_le.mpr (T.jointFieldAction_sign hs n)
    have h₂ : s.2 = g.2 := by
      have hh := congrArg (fun v : LevelGroup p 0 N => v.2) hm
      calc
        s.2 = (-1 : SL(2, ZMod N)) ^ m :=
          map_zpow (MonoidHom.snd _ _) (diagonalSign p (n+1) N) m
        _ = ((diagonalSign p 0 N) ^ m).2 :=
          (map_zpow (MonoidHom.snd _ _) (diagonalSign p 0 N) m).symm
        _ = g.2 := hh
    let v := g * s⁻¹
    have hv : v ∈ (T.jointFieldAction hs n).ker :=
      Subgroup.mul_mem _ hg (Subgroup.inv_mem _ (hsign hs'))
    have hv₂ : v.2 = 1 := by change g.2 * s.2⁻¹ = 1; rw [h₂, mul_inv_cancel]
    have hv' : v = (v.1, 1) := Prod.ext rfl hv₂
    have hv₁ := T.unit_eq_one_of_jointFieldAction hs n v.1 (hv' ▸ hv)
    have he : g = s := mul_inv_eq_one.mp (Prod.ext hv₁ hv₂)
    exact he ▸ hs'
  · exact Subgroup.zpowers_le.mpr (T.jointFieldAction_sign hs n)

/-- On every fine marked modular component the positive-level kernel consists
of the two diagonal signs. -/
theorem joint_kernel (n : ℕ) :
    (T.jointFieldAction (Theorem12.tameComponent_stable T) n).ker = signs p (n+1) N :=
  T.joint_kernel_of_tame _ n (IgusaTameKernel.tame_kernel_all T)

#print axioms joint_kernel_of_tame
#print axioms joint_kernel

end
end IgusaMarkedTower.Mark
