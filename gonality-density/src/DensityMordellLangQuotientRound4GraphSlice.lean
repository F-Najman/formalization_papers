import DensityMordellLangQuotientRound4ActionFibre
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Pulling the action graph back to a transverse slice
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace GonalityDensity

noncomputable section

universe u v

section Categorical

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
  {C J U T P : D} [GrpObj C] [GrpObj J]

set_option backward.isDefEq.respectTransparency false in
/-- The action on a fibre of the coordinate map is the base change of the
action graph by the inclusion of that coordinate value. -/
theorem isPullback_cosetSliceAction_actionGraph (i : C ⟶ J) (u : U ⟶ J)
    (g : U ⟶ P) (c : 𝟙_ D ⟶ P) (t : T ⟶ U) (s : T ⟶ 𝟙_ D)
    (h : IsPullback t s g c) :
    IsPullback (𝟙 C ⊗ₘ t) (cosetSliceAction i (t ≫ u))
      (lift (cosetSliceAction i u) (snd C U ≫ g)) (lift (𝟙 J) (toUnit J ≫ c)) := by
  let F := lift (cosetSliceAction i u) (snd C U ≫ g)
  let G := lift (𝟙 J) (toUnit J ≫ c)
  let a := cosetSliceAction i (t ≫ u)
  have hComm : (𝟙 C ⊗ₘ t) ≫ F = a ≫ G := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, F, G, lift_fst, Category.comp_id, a, cosetSliceAction,
        MonObj.comp_mul, tensorHom_fst_assoc, Category.id_comp, ← Category.assoc _ (snd C U),
        tensorHom_snd]
    · simp only [Category.assoc, F, G, lift_snd, ← Category.assoc _ (snd C U), tensorHom_snd]
      have hr : snd C T ≫ t ≫ g = (a ≫ toUnit J) ≫ c := by
        rw [h.w, ← Category.assoc, toUnit_unique (snd C T ≫ s) (a ≫ toUnit J)]
      simpa only [Category.assoc] using hr
  refine IsPullback.of_isLimit' ⟨hComm⟩ ?_
  have hp (x : PullbackCone F G) : (x.fst ≫ snd C U) ≫ g = toUnit x.pt ≫ c := by
    have ht : x.snd ≫ toUnit J = toUnit x.pt := toUnit_unique _ _
    simpa only [Category.assoc, F, G, lift_snd, ← ht] using
      congrArg (· ≫ snd J P) x.condition
  let v (x : PullbackCone F G) := h.lift (x.fst ≫ snd C U) (toUnit x.pt) (hp x)
  have hv (x) : v x ≫ t = x.fst ≫ snd C U := h.lift_fst _ _ _
  let w (x : PullbackCone F G) := lift (x.fst ≫ fst C U) (v x)
  refine PullbackCone.IsLimit.mk _ w ?_ ?_ ?_
  · intro x
    apply CartesianMonoidalCategory.hom_ext
    · simp [w]
    · simp only [Category.assoc, tensorHom_snd, w, lift_snd_assoc, hv]
  · intro x
    have hx : x.fst ≫ cosetSliceAction i u = x.snd := by
      simpa only [Category.assoc, F, G, lift_fst, Category.comp_id] using
        congrArg (· ≫ fst J P) x.condition
    rw [← hx]
    have hV : (w x ≫ snd C T) ≫ t = x.fst ≫ snd C U := by
      change (lift (x.fst ≫ fst C U) (v x) ≫ snd C T) ≫ t = _
      rw [lift_snd, hv]
    have hW : w x ≫ fst C T = x.fst ≫ fst C U := lift_fst _ _
    change w x ≫ ((fst C T ≫ i) * (snd C T ≫ t ≫ u)) =
      x.fst ≫ ((fst C U ≫ i) * (snd C U ≫ u))
    simp only [MonObj.comp_mul, ← Category.assoc, hV, hW]
  · intro x m h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simp only [w, lift_fst]
      simpa only [Category.assoc, tensorHom_fst, Category.comp_id] using
        congrArg (· ≫ fst C U) h₁
    · simp only [w, lift_snd]
      apply h.hom_ext
      · simpa only [Category.assoc, hv, tensorHom_snd] using congrArg (· ≫ snd C U) h₁
      · exact toUnit_unique _ _

end Categorical

set_option backward.isDefEq.respectTransparency false in
/-- A source-open neighbourhood on which a map is étale pulls back to such
a neighbourhood along any Cartesian square. -/
theorem exists_etale_of_isPullback_of_exists_etale
    {X Y X' Y' : Scheme.{u}} {a : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {b : Y' ⟶ Y}
    (h : IsPullback a f' f b) (x : X') (U : X.Opens) (hx : a x ∈ U)
    [Etale (U.ι ≫ f)] : ∃ V : X'.Opens, x ∈ V ∧ Etale (V.ι ≫ f') := by
  refine ⟨a ⁻¹ᵁ U, hx, ?_⟩
  have hh : IsPullback (a ∣_ U) ((a ⁻¹ᵁ U).ι ≫ f') (U.ι ≫ f) b :=
    (isPullback_morphismRestrict a U).paste_vert h
  exact MorphismProperty.of_isPullback hh inferInstance

#print axioms isPullback_cosetSliceAction_actionGraph
#print axioms exists_etale_of_isPullback_of_exists_etale

end
end GonalityDensity
