import DensityDivisorEvaluationTest

/-! # Kernels of evaluation on arbitrary affine tests -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open scoped TensorProduct

namespace GonalityDensity

noncomputable section
universe u
set_option maxHeartbeats 1800000

section General

variable {W : Scheme.{u}} {F G P : W.Modules} (U : W.Opens)

private theorem comp_app_eq_zero_iff (f : F ⟶ G) (g : G ⟶ P) [IsIso g] (v : Γ(F, U)) :
    (f ≫ g).app U v = 0 ↔ f.app U v = 0 := by
  have h := ConcreteCategory.bijective_of_isIso (g.app U)
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact map_eq_zero_iff _ h.injective

variable {k : Type u} [Field k] {C T D : Scheme.{u}}
  {c : C ⟶ Spec (.of k)} {p : D ⟶ T}
  {h₁ h₂ : T ⟶ Spec (.of k)} {z₁ z₂ : D ⟶ C}
  (w₁ : CommSq z₁ p c h₁) (w₂ : CommSq z₂ p c h₂) (L : InvertibleSheaf C)

theorem curveEvaluationSquare_congr (hh : h₂ = h₁) (hz : z₁ = z₂) :
    (pullbackCongr hh).hom.app (tilde (curveEvaluationSections c L)) ≫
      curveEvaluationSquare w₁ L ≫ (pushforward p).map ((pullbackCongr hz).hom.app L.obj) =
    curveEvaluationSquare w₂ L := by
  subst h₂
  subst z₂
  simp [pullbackCongr]

end General

section Test

variable {k : Type u} [Field k] {C H D T D' : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (h : H ⟶ Spec (.of k)) (L : InvertibleSheaf C)
  (i : D ⟶ Limits.pullback h c)
  [IsFinite (i ≫ pullback.fst h c)] [Flat (i ≫ pullback.fst h c)]
  [LocallyOfFinitePresentation (i ≫ pullback.fst h c)]
  {b : T ⟶ Spec (.of k)} {a : T ⟶ H} (ha : b = a ≫ h)
  (j : D' ⟶ Limits.pullback b c) (δ : D' ⟶ D)

local notation "p" => pullback.fst h c
local notation "g" => pullback.snd h c
local notation "p'" => pullback.fst b c
local notation "g'" => pullback.snd b c
local notation "V" => curveEvaluationSections c L
local notation "E" => divisorEvaluationBundle c h L i
local notation "π" => divisorEvaluation c h L i

variable (hP : IsPullback δ (j ≫ pullback.fst b c) (i ≫ pullback.fst h c) a)
  (hz : δ ≫ i ≫ pullback.snd h c = j ≫ pullback.snd b c)

include hP hz in
set_option backward.isDefEq.respectTransparency false in
/-- A section vanishes in the pulled-back evaluation quotient exactly when the corresponding
relative section vanishes on the divisor of the test. -/
theorem divisorEvaluation_test_eq_zero_iff
    (s : Γ((Scheme.Modules.pullback b).obj (tilde V), ⊤)) :
    (evaluationPullback h V E π a).app ⊤
        (((pullbackCongr ha).hom.app (tilde V)).app ⊤ s) = 0 ↔
      (relativeDivisorRestriction c b L j).app ⊤ ((curveEvaluationSource c b L).app ⊤ s) = 0 := by
  let M := (Scheme.Modules.pullback g).obj L.obj
  let e := (pushforward (i ≫ p)).mapIso ((pullbackComp i g).app L.obj)
  let β := (pushforwardBaseChange hP.toCommSq).app
    ((Scheme.Modules.pullback (i ≫ g)).obj L.obj)
  have hβ : IsIso β := isIso_affine_pushforwardBaseChange_app hP _
  let τ := (pushforward (j ≫ p')).mapIso ((pullbackComp δ (i ≫ g)).app L.obj)
  let ω := (pushforward (j ≫ p')).mapIso ((pullbackCongr hz).app L.obj)
  let ν := (pushforward (j ≫ p')).mapIso ((pullbackComp j g').app L.obj)
  let ξ := (pullbackCongr ha).hom.app (tilde V)
  let Q := evaluationPullback h V E π a
  have hEv : π ≫ e.hom = curveEvaluationSquare (divisorEvaluationSquare c h i) L :=
    curveEvaluationSource_comp_relativeDivisorRestriction c h L i
  have hMatch :
      ξ ≫ Q ≫ (Scheme.Modules.pullback a).map e.hom ≫ β ≫ τ.hom ≫ ω.hom =
      curveEvaluationSource c b L ≫ relativeDivisorRestriction c b L j ≫ ν.hom := by
    calc
      _ = ξ ≫ (pullbackComp a h).inv.app (tilde V) ≫
          (Scheme.Modules.pullback a).map (π ≫ e.hom) ≫ β ≫ τ.hom ≫ ω.hom := by
        simp only [Q, evaluationPullback, Functor.map_comp, Category.assoc]
      _ = ξ ≫ curveEvaluationSquare (hP.toCommSq.horiz_comp (divisorEvaluationSquare c h i)) L ≫
          ω.hom := by
        rw [hEv, ← reassoc_of% (curveEvaluationSquare_baseChange
          (divisorEvaluationSquare c h i) L hP.toCommSq)]
        rfl
      _ = curveEvaluationSquare (divisorEvaluationSquare c b j) L :=
        curveEvaluationSquare_congr _ _ L ha hz
      _ = _ := (curveEvaluationSource_comp_relativeDivisorRestriction c b L j).symm
  have hL : IsIso ((Scheme.Modules.pullback a).map e.hom ≫ β ≫ τ.hom ≫ ω.hom) := inferInstance
  have h₁ := comp_app_eq_zero_iff (⊤ : T.Opens) (ξ ≫ Q)
    ((Scheme.Modules.pullback a).map e.hom ≫ β ≫ τ.hom ≫ ω.hom) s
  have h₂ := comp_app_eq_zero_iff (⊤ : T.Opens)
    (curveEvaluationSource c b L ≫ relativeDivisorRestriction c b L j) ν.hom s
  rw [Category.assoc, hMatch] at h₁
  have hIff := h₁.symm.trans h₂
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using hIff

end Test

#print axioms curveEvaluationSquare_congr
#print axioms divisorEvaluation_test_eq_zero_iff

end
end GonalityDensity
