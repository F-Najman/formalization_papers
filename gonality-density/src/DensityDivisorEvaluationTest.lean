import DensityDivisorEvaluationBundle

/-! # Restriction and base change for the divisor evaluation quotient -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open scoped TensorProduct

namespace GonalityDensity

noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option quotPrecheck false

section Square

variable {k : Type u} [Field k] {C T Z : Scheme.{u}}
  {c : C ⟶ Spec (.of k)} {h : T ⟶ Spec (.of k)} {z : Z ⟶ C} {p : Z ⟶ T}
  (w : CommSq z p c h) (L : InvertibleSheaf C)

/-- The pullback of global sections, with its values read over the top scheme of a
commutative square. -/
def curveEvaluationSquare :
    (Scheme.Modules.pullback h).obj (tilde (curveEvaluationSections c L)) ⟶
      (pushforward p).obj ((Scheme.Modules.pullback z).obj L.obj) :=
  (Scheme.Modules.pullback h).map ((pushforward c).obj L.obj).fromTildeΓ ≫
    (pushforwardBaseChange w).app L.obj

set_option backward.isDefEq.respectTransparency false in
private theorem evaluationSquare_app_pullbackSectionsLE
    (M : C.Modules) (F : (Spec (.of k)).Modules) (φ : F ⟶ (pushforward c).obj M)
    (U : (Spec (.of k)).Opens) (V : T.Opens) (hV : V ≤ h ⁻¹ᵁ U) (v : Γ(F, U)) :
    ((Scheme.Modules.pullback h).map φ ≫ (pushforwardBaseChange w).app M).app V
      (h.pullbackSectionsLE F U V hV v) =
    z.pullbackSectionsLE M (c ⁻¹ᵁ U) (p ⁻¹ᵁ V)
      (by rw [← Scheme.Hom.comp_preimage, w.w, Scheme.Hom.comp_preimage]
          exact p.preimage_mono hV)
      (φ.app U v) := by
  have hn := Scheme.Hom.pullbackSectionsLE_naturality h F U V hV φ v
  have hp := pushforwardBaseChange_app_app_pullbackSectionsLE w M U V hV (φ.app U v)
  exact (ConcreteCategory.comp_apply _ _ _).trans
    ((congrArg (((pushforwardBaseChange w).app M).app V) hn).trans hp)

variable {A Z' : Scheme.{u}} {a : A ⟶ T} {z' : Z' ⟶ Z} {p' : Z' ⟶ A}
  (w' : CommSq z' p' p a)

set_option backward.isDefEq.respectTransparency false in
/-- Pulling evaluation back to an arbitrary test and reading its target through the canonical
base change map agrees with evaluation on the composite square. -/
theorem curveEvaluationSquare_baseChange :
    (pullbackComp a h).inv.app (tilde (curveEvaluationSections c L)) ≫
      (Scheme.Modules.pullback a).map (curveEvaluationSquare w L) ≫
        (pushforwardBaseChange w').app ((Scheme.Modules.pullback z).obj L.obj) ≫
          (pushforward p').map ((pullbackComp z' z).hom.app L.obj) =
    curveEvaluationSquare (w'.horiz_comp w) L := by
  simp only [curveEvaluationSquare, Functor.map_comp, Category.assoc]
  rw [pushforwardBaseChange_horiz_comp w w' L.obj]
  have hn := (pullbackComp a h).inv.naturality ((pushforward c).obj L.obj).fromTildeΓ
  dsimp only [Functor.comp_map] at hn
  exact congrArg (fun t ↦ t ≫
    (Scheme.Modules.pullback a).map ((pushforwardBaseChange w).app L.obj) ≫
    (pushforwardBaseChange w').app ((Scheme.Modules.pullback z).obj L.obj) ≫
      (pushforward p').map ((pullbackComp z' z).hom.app L.obj))
    hn.symm |>.trans (Category.assoc _ _ _)

end Square

section Restriction

variable {k : Type u} [Field k] {C T Z : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (h : T ⟶ Spec (.of k)) (L : InvertibleSheaf C)
  (i : Z ⟶ Limits.pullback h c)

local notation "p" => pullback.fst h c
local notation "g" => pullback.snd h c
local notation "M" => (Scheme.Modules.pullback g).obj L.obj

/-- The square for evaluation on the divisor, over the original coefficient field. -/
theorem divisorEvaluationSquare : CommSq (i ≫ g) (i ≫ p) c h := ⟨by
  simp only [Category.assoc]
  rw [pullback.condition]
⟩

set_option backward.isDefEq.respectTransparency false in
theorem relativeDivisorRestriction_app (U : T.Opens) (s : Γ(M, p ⁻¹ᵁ U)) :
    (relativeDivisorRestriction c h L i).app U s =
    i.pullbackSectionsLE M (p ⁻¹ᵁ U) ((i ≫ p) ⁻¹ᵁ U) le_rfl s := by
  change (𝟙 Γ((Scheme.Modules.pullback i).obj M, (i ≫ p) ⁻¹ᵁ U))
    (((pullbackPushforwardAdjunction i).unit.app M).app (p ⁻¹ᵁ U) s) = _
  exact (ConcreteCategory.id_apply _).trans
    ((Scheme.Hom.pullbackSections_apply i M (p ⁻¹ᵁ U) s).symm.trans
      (Scheme.Hom.pullbackSectionsLE_self i M (p ⁻¹ᵁ U) s).symm)

set_option backward.isDefEq.respectTransparency false in
theorem curveEvaluationSource_comp_relativeDivisorRestriction :
    curveEvaluationSource c h L ≫ relativeDivisorRestriction c h L i ≫
      (pushforward (i ≫ p)).map ((pullbackComp i g).hom.app L.obj) =
    curveEvaluationSquare (divisorEvaluationSquare c h i) L := by
  refine pullback_hom_ext fun U v ↦ ?_
  let N : (Spec (.of k)).Modules := tilde (curveEvaluationSections c L)
  let φ : N ⟶ (pushforward c).obj L.obj := ((pushforward c).obj L.obj).fromTildeΓ
  have h₁ := evaluationSquare_app_pullbackSectionsLE
    (IsPullback.of_hasPullback h c).flip.toCommSq L.obj N φ U (h ⁻¹ᵁ U) le_rfl v
  have h₂ := evaluationSquare_app_pullbackSectionsLE
    (divisorEvaluationSquare c h i) L.obj N φ U (h ⁻¹ᵁ U) le_rfl v
  have h₃ := Scheme.Hom.pullbackSectionsLE_comp_hom g L.obj (c ⁻¹ᵁ U) i
    (p ⁻¹ᵁ h ⁻¹ᵁ U) (by
      rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage])
    (W := (i ≫ p) ⁻¹ᵁ h ⁻¹ᵁ U) le_rfl (φ.app U v)
  simp only [← Scheme.Hom.pullbackSectionsLE_self, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  have he : (curveEvaluationSource c h L).app (h ⁻¹ᵁ U)
      (h.pullbackSectionsLE N U (h ⁻¹ᵁ U) le_rfl v) = _ := h₁
  rw [he, relativeDivisorRestriction_app]
  exact h₃.trans h₂.symm

end Restriction

#print axioms curveEvaluationSquare_baseChange
#print axioms relativeDivisorRestriction_app
#print axioms curveEvaluationSource_comp_relativeDivisorRestriction

end
end GonalityDensity
