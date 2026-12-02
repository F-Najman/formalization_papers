import DensityCubeProductCech

/-! # The same rational faces and product covers after base change -/

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Cube

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {Z T S X Y Q : Scheme.{u}}
    (r : T ⟶ Z) {f : X ⟶ Z} {g : Y ⟶ Z} (j : X ⟶ Y) (hj : j ≫ g = f)

/-- The literal map of the chosen pullbacks over the same new base. -/
def cubeBaseChangeMap :
    pullback f r ⟶ pullback g r :=
  pullback.lift (pullback.fst f r ≫ j) (pullback.snd f r) (by
    rw [Category.assoc, hj, pullback.condition])

@[reassoc (attr := simp)]
theorem cubeBaseChangeMap_fst :
    cubeBaseChangeMap r j hj ≫ pullback.fst g r = pullback.fst f r ≫ j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem cubeBaseChangeMap_snd :
    cubeBaseChangeMap r j hj ≫ pullback.snd g r = pullback.snd f r :=
  pullback.lift_snd _ _ _

/-- Changing the base of a morphism gives a cartesian square above its old source and target. -/
theorem isPullback_cubeBaseChangeMap :
    IsPullback (cubeBaseChangeMap r j hj) (pullback.fst f r) (pullback.fst g r) j := by
  have h : IsPullback (cubeBaseChangeMap r j hj ≫ pullback.snd g r)
      (pullback.fst f r) r (j ≫ g) := by
    simpa only [cubeBaseChangeMap_snd, hj] using (IsPullback.of_hasPullback f r).flip
  exact h.of_right (cubeBaseChangeMap_fst r j hj) (IsPullback.of_hasPullback g r).flip

variable (s : S ⟶ T)

/-- Comparison between the base changes along `S → T → Z` and along `T → Z`. -/
def cubeNestedBaseChange (f : X ⟶ Z) :
    pullback f (s ≫ r) ⟶ pullback f r :=
  pullback.lift (pullback.fst f (s ≫ r)) (pullback.snd f (s ≫ r) ≫ s) (by
    rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem cubeNestedBaseChange_fst (f : X ⟶ Z) :
    cubeNestedBaseChange r s f ≫ pullback.fst f r = pullback.fst f (s ≫ r) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem cubeNestedBaseChange_snd (f : X ⟶ Z) :
    cubeNestedBaseChange r s f ≫ pullback.snd f r = pullback.snd f (s ≫ r) ≫ s :=
  pullback.lift_snd _ _ _

/-- This is the actual cartesian comparison needed to specialize the modules. -/
theorem isPullback_cubeNestedBaseChange (f : X ⟶ Z) :
    IsPullback (cubeNestedBaseChange r s f) (pullback.snd f (s ≫ r)) (pullback.snd f r) s := by
  have h := IsPullback.of_hasPullback f (s ≫ r)
  rw [← cubeNestedBaseChange_fst r s f] at h
  exact h.of_right (cubeNestedBaseChange_snd r s f) (IsPullback.of_hasPullback f r)

/-- Comparison of the same base-changed morphism at two successive changes of base. -/
theorem cubeNestedBaseChange_naturality :
    cubeNestedBaseChange r s f ≫ cubeBaseChangeMap r j hj =
      cubeBaseChangeMap (s ≫ r) j hj ≫ cubeNestedBaseChange r s g := by
  apply pullback.hom_ext <;> simp

variable {pX : Q ⟶ X} {pY : Q ⟶ Y}
    (H : IsPullback pX pY f g)

local notation "q" => pX ≫ f
local notation "px" r => cubeBaseChangeMap r pX (rfl : pX ≫ f = pX ≫ f)
local notation "py" r => cubeBaseChangeMap r pY H.w.symm

include H in
/-- For the same base-change of the displayed product, the changed projection maps give a
pullback square of schemes. -/
theorem isPullback_cubeBaseChangedProduct :
    IsPullback (px r) (py r) (pullback.snd f r) (pullback.snd g r) := by
  have h := (isPullback_cubeBaseChangeMap r (g := f) pX rfl).paste_vert H
  have h₁ : (py r) ≫ pullback.fst g r = pullback.fst (q) r ≫ pY :=
    cubeBaseChangeMap_fst r pY H.w.symm
  have h₂ : pullback.snd f r ≫ r = pullback.fst f r ≫ f := pullback.condition.symm
  rw [← h₁, ← h₂] at h
  exact h.of_bot (by simp) (IsPullback.of_hasPullback g r).flip

/-- A section of a structure morphism stays a section after the same base change. -/
def cubeBaseChangedPoint (x : Z ⟶ X) (hx : x ≫ f = 𝟙 _) : T ⟶ pullback f r :=
  pullback.lift (r ≫ x) (𝟙 T) (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem cubeBaseChangedPoint_fst (x : Z ⟶ X) (hx : x ≫ f = 𝟙 _) :
    cubeBaseChangedPoint r x hx ≫ pullback.fst f r = r ≫ x :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem cubeBaseChangedPoint_snd (x : Z ⟶ X) (hx : x ≫ f = 𝟙 _) :
    cubeBaseChangedPoint r x hx ≫ pullback.snd f r = 𝟙 _ :=
  pullback.lift_snd _ _ _

variable {k κ : Type u} [Field k] [Field κ]
    {A B P : Scheme.{u}}
    {a : A ⟶ Spec (.of k)} {b : B ⟶ Spec (.of k)}
    {u : P ⟶ A} {v : P ⟶ B} (H₀ : IsPullback u v a b)
    (α : Spec (.of κ) ⟶ Spec (.of k))
    (x : Spec (.of k) ⟶ A) (hx : x ≫ a = 𝟙 _)
    (y : Spec (.of k) ⟶ B) (hy : y ≫ b = 𝟙 _)

local notation "Hα" => isPullback_cubeBaseChangedProduct α H₀

include H₀ in
/-- The base change of the first coordinate face is the coordinate face defined by the
base-changed point. -/
theorem cubeBaseChangeMap_faceX :
    cubeBaseChangeMap α (faceX H₀ y hy) (faceX_pr H₀ y hy) =
      faceX (Hα) (cubeBaseChangedPoint α y hy) (cubeBaseChangedPoint_snd α y hy) := by
  symm
  let pXA :=  cubeBaseChangeMap α u (rfl : u ≫ a = u ≫ a)
  let pYA :=  cubeBaseChangeMap α v H₀.w.symm
  let e := faceX (Hα) (cubeBaseChangedPoint α y hy) (cubeBaseChangedPoint_snd α y hy)
  have hpX : e ≫ pXA = 𝟙 _ := faceX_fst (Hα) _ _
  have hpY : e ≫ pYA = pullback.snd a α ≫ cubeBaseChangedPoint α y hy :=
    faceX_snd (Hα) _ _
  apply pullback.hom_ext
  · rw [cubeBaseChangeMap_fst]
    apply H₀.hom_ext
    · change (e ≫ pullback.fst (u ≫ a) α) ≫ u =
        (pullback.fst a α ≫ faceX H₀ y hy) ≫ u
      rw [Category.assoc, Category.assoc, ← cubeBaseChangeMap_fst α u (rfl : u ≫ a = u ≫ a),
        ← Category.assoc, hpX, Category.id_comp, faceX_fst, Category.comp_id]
    · change (e ≫ pullback.fst (u ≫ a) α) ≫ v =
        (pullback.fst a α ≫ faceX H₀ y hy) ≫ v
      rw [Category.assoc, Category.assoc, ← cubeBaseChangeMap_fst α v H₀.w.symm,
        ← Category.assoc, hpY, Category.assoc, cubeBaseChangedPoint_fst,
        faceX_snd]
      simp only [pullback.condition_assoc]
  · rw [cubeBaseChangeMap_snd]
    change e ≫ pullback.snd (u ≫ a) α = pullback.snd a α
    rw [← cubeBaseChangeMap_snd α u (rfl : u ≫ a = u ≫ a), ← Category.assoc, hpX,
      Category.id_comp]

include H₀ in
/-- The base change of the second coordinate face is the coordinate face defined by the
base-changed point. -/
theorem cubeBaseChangeMap_faceY :
    cubeBaseChangeMap α (faceY H₀ x hx) (faceY_pr H₀ x hx) =
      faceY (Hα) (cubeBaseChangedPoint α x hx) (cubeBaseChangedPoint_snd α x hx) := by
  symm
  let pXA :=  cubeBaseChangeMap α u (rfl : u ≫ a = u ≫ a)
  let pYA :=  cubeBaseChangeMap α v H₀.w.symm
  let e := faceY (Hα) (cubeBaseChangedPoint α x hx) (cubeBaseChangedPoint_snd α x hx)
  have hpX : e ≫ pXA = pullback.snd b α ≫ cubeBaseChangedPoint α x hx :=
    faceY_fst (Hα) _ _
  have hpY : e ≫ pYA = 𝟙 _ := faceY_snd (Hα) _ _
  apply pullback.hom_ext
  · rw [cubeBaseChangeMap_fst]
    apply H₀.hom_ext
    · change (e ≫ pullback.fst (u ≫ a) α) ≫ u =
        (pullback.fst b α ≫ faceY H₀ x hx) ≫ u
      rw [Category.assoc, Category.assoc, ← cubeBaseChangeMap_fst α u (rfl : u ≫ a = u ≫ a),
        ← Category.assoc, hpX, Category.assoc, cubeBaseChangedPoint_fst,
        faceY_fst]
      simp only [pullback.condition_assoc]
    · change (e ≫ pullback.fst (u ≫ a) α) ≫ v =
        (pullback.fst b α ≫ faceY H₀ x hx) ≫ v
      rw [Category.assoc, Category.assoc, ← cubeBaseChangeMap_fst α v H₀.w.symm,
        ← Category.assoc, hpY, Category.id_comp, faceY_snd, Category.comp_id]
  · rw [cubeBaseChangeMap_snd]
    change e ≫ pullback.snd (u ≫ a) α = pullback.snd b α
    rw [← cubeBaseChangeMap_snd α v H₀.w.symm, ← Category.assoc, hpY, Category.id_comp]

#print axioms isPullback_cubeBaseChangeMap
#print axioms isPullback_cubeNestedBaseChange
#print axioms cubeNestedBaseChange_naturality
#print axioms isPullback_cubeBaseChangedProduct
#print axioms cubeBaseChangeMap_faceX
#print axioms cubeBaseChangeMap_faceY

end
end GonalityDensity
