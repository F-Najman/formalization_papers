import DensityMordellLangCubicalPolarization
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Cubical weighted differences for actual line bundles

The cube relation on an abelian variety pulls back along any triple
of points of its functor. If the line-bundle class is symmetric, this
computes its pullback along every weighted difference.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] (J : AbelianVariety k)

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "Q" => (J.toOver ⊗ (J.toOver ⊗ J.toOver))

private abbrev cubeFirst : Q ⟶ G := CartesianMonoidalCategory.fst _ _

private abbrev cubeMiddle : Q ⟶ G :=
  CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _

private abbrev cubeLast : Q ⟶ G :=
  CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _

/-- The cube identity on the actual triple product of the abelian variety. -/
def CubicalLineBundleClass (L : LineBundleClass J.toScheme) : Prop :=
  let a := cubeFirst J
  let b := cubeMiddle J
  let c := cubeLast J
  let p (f : Q ⟶ G) := LineBundleClass.pullback f.left L
  p (a * b * c) * (p a * p b * p c) = p (a * b) * p (a * c) * p (b * c)

/-- Pullback of a line-bundle class along an actual morphism into the
abelian variety, with both group laws written additively. -/
def abelianPullbackClass (L : LineBundleClass J.toScheme) (T : Over B)
    (x : Additive (T ⟶ G)) : Additive (LineBundleClass T.left) :=
  Additive.ofMul (LineBundleClass.pullback x.toMul.left L)

private theorem pullback_one_toAbelian (L : LineBundleClass J.toScheme) (T : Over B) :
    LineBundleClass.pullback (1 : T ⟶ G).left L = 1 := by
  change LineBundleClass.pullback ((toUnit T ≫ η[G]).left) L = 1
  rw [Over.comp_left, ← LineBundleClass.pullback_comp]
  have hSub : Subsingleton (LineBundleClass (𝟙_ (Over B)).left) := by
    rw [Over.tensorUnit_left]
    infer_instance
  have h₀ : LineBundleClass.pullback (η[G]).left L = 1 := Subsingleton.elim _ _
  rw [h₀, LineBundleClass.pullback_one]

private theorem abelianPullbackClass_zero (L : LineBundleClass J.toScheme) (T : Over B) :
    abelianPullbackClass J L T 0 = 0 := pullback_one_toAbelian J L T

/-- Map from the double to the triple product with the given three coordinates. -/
abbrev abelianCubeFace (a b c : G ⊗ G ⟶ G) : G ⊗ G ⟶ Q :=
  CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c)

private def cubeObstruction (L : LineBundleClass J.toScheme) : LineBundleClass (Q).left :=
  let a := cubeFirst J
  let b := cubeMiddle J
  let c := cubeLast J
  let p (f : Q ⟶ G) := LineBundleClass.pullback f.left L
  (p (a * b * c) * (p a * p b * p c)) / (p (a * b) * p (a * c) * p (b * c))

set_option backward.isDefEq.respectTransparency false in
private theorem cubeObstruction_pullback (L : LineBundleClass J.toScheme) (a b c : G ⊗ G ⟶ G) :
    LineBundleClass.pullback (abelianCubeFace J a b c).left (cubeObstruction J L) =
      let p (f : G ⊗ G ⟶ G) := LineBundleClass.pullback f.left L
      (p (a * b * c) * (p a * p b * p c)) / (p (a * b) * p (a * c) * p (b * c)) := by
  let v := abelianCubeFace J a b c
  have ha : v ≫ cubeFirst J = a := by simp [v]
  have hb : v ≫ cubeMiddle J = b := by simp [v]
  have hc : v ≫ cubeLast J = c := by simp [v]
  have hV (s : Q ⟶ G) :
      LineBundleClass.pullback v.left (LineBundleClass.pullback s.left L) =
        LineBundleClass.pullback (v ≫ s).left L := LineBundleClass.pullback_comp _ _ _
  change LineBundleClass.pullback v.left (cubeObstruction J L) = _
  simp only [cubeObstruction, div_eq_mul_inv, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_inv, hV, MonObj.comp_mul, ha, hb, hc]

set_option backward.isDefEq.respectTransparency false in
/-- The cubical pullback relation follows from the geometric theorem
that a bundle trivial on the three identity faces is itself trivial. -/
theorem cubicalLineBundleClass_of_identityFaceTriviality
    (hFaces : ∀ M : LineBundleClass (Q).left,
      LineBundleClass.pullback (abelianCubeFace J 1 (fst _ _) (snd _ _)).left M = 1 →
      LineBundleClass.pullback (abelianCubeFace J (fst _ _) 1 (snd _ _)).left M = 1 →
      LineBundleClass.pullback (abelianCubeFace J (fst _ _) (snd _ _) 1).left M = 1 →
      M = 1)
    (L : LineBundleClass J.toScheme) : CubicalLineBundleClass J L := by
  have h : cubeObstruction J L = 1 := by
    apply hFaces
    all_goals
      rw [cubeObstruction_pullback]
      dsimp only
      simp only [_root_.one_mul, _root_.mul_one, pullback_one_toAbelian]
      rw [div_eq_one]
      ac_rfl
  exact div_eq_one.mp h

private theorem pullback_trivialClass_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : InvertibleSheaf Y) : LineBundleClass.pullback f (LineBundleClass.mk M) = 1 ↔
      Nonempty ((Scheme.Modules.pullback f).obj M.obj ≅ SheafOfModules.unit _) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
  exact ⟨fun ⟨e⟩ => ⟨(eqToIso (InvertibleSheaf.pullback_obj_obj f M)).symm ≪≫ e⟩,
    fun ⟨e⟩ => ⟨eqToIso (InvertibleSheaf.pullback_obj_obj f M) ≪≫ e⟩⟩

/-- The formulation of the geometric cube theorem on actual invertible sheaves
implies the Picard-group relation used in the weighted difference computation. -/
theorem cubicalLineBundleClass_of_identityFaceTriviality_modules
    (hFaces : ∀ M : InvertibleSheaf (Q).left,
      Nonempty ((Scheme.Modules.pullback (abelianCubeFace J 1 (fst _ _) (snd _ _)).left).obj M.obj ≅
        SheafOfModules.unit _) →
      Nonempty ((Scheme.Modules.pullback (abelianCubeFace J (fst _ _) 1 (snd _ _)).left).obj M.obj ≅
        SheafOfModules.unit _) →
      Nonempty ((Scheme.Modules.pullback (abelianCubeFace J (fst _ _) (snd _ _) 1).left).obj M.obj ≅
        SheafOfModules.unit _) →
      Nonempty (M.obj ≅ SheafOfModules.unit _))
    (L : LineBundleClass J.toScheme) : CubicalLineBundleClass J L := by
  refine cubicalLineBundleClass_of_identityFaceTriviality J ?_ L
  intro M h₁ h₂ h₃
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective M
  exact LineBundleClass.mk_eq_one_iff.mpr
    (hFaces N ((pullback_trivialClass_iff _ N).mp h₁)
      ((pullback_trivialClass_iff _ N).mp h₂) ((pullback_trivialClass_iff _ N).mp h₃))

private theorem abelianPullbackClass_neg (L : LineBundleClass J.toScheme) (T : Over B)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L)
    (x : Additive (T ⟶ G)) :
    abelianPullbackClass J L T (-x) = abelianPullbackClass J L T x := by
  have hi : x.toMul⁻¹ = x.toMul ≫ ι[G] := by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
  change LineBundleClass.pullback x.toMul⁻¹.left L = LineBundleClass.pullback x.toMul.left L
  rw [hi, Over.comp_left, ← LineBundleClass.pullback_comp, hSym]

set_option backward.isDefEq.respectTransparency false in
/-- The cube relation remains valid after any triple of scheme morphisms
into the abelian variety. -/
theorem abelianPullbackClass_cube (L : LineBundleClass J.toScheme) (hCube : CubicalLineBundleClass J L)
    (T : Over B) (x y z : Additive (T ⟶ G)) :
    abelianPullbackClass J L T (x + y + z) +
      (abelianPullbackClass J L T x + abelianPullbackClass J L T y + abelianPullbackClass J L T z) =
    abelianPullbackClass J L T (x + y) + abelianPullbackClass J L T (x + z) +
      abelianPullbackClass J L T (y + z) := by
  let v : T ⟶ Q := CartesianMonoidalCategory.lift x.toMul
    (CartesianMonoidalCategory.lift y.toMul z.toMul)
  let p (s : Q ⟶ G) := LineBundleClass.pullback s.left L
  have hx : v ≫ cubeFirst J = x.toMul := by simp [v]
  have hy : v ≫ cubeMiddle J = y.toMul := by simp [v]
  have hz : v ≫ cubeLast J = z.toMul := by simp [v]
  have hV (s : Q ⟶ G) : LineBundleClass.pullback v.left (p s) =
      LineBundleClass.pullback (v ≫ s).left L :=
    LineBundleClass.pullback_comp _ _ _
  have h := congrArg (LineBundleClass.pullback v.left) hCube
  change LineBundleClass.pullback v.left
    (p (cubeFirst J * cubeMiddle J * cubeLast J) *
      (p (cubeFirst J) * p (cubeMiddle J) * p (cubeLast J))) =
      LineBundleClass.pullback v.left
        (p (cubeFirst J * cubeMiddle J) * p (cubeFirst J * cubeLast J) *
          p (cubeMiddle J * cubeLast J)) at h
  simp only [LineBundleClass.pullback_mul, hV, MonObj.comp_mul, hx, hy, hz] at h
  exact h

/-- Pullback of a symmetric cubical line bundle along the sum and
difference of two actual morphisms satisfies the parallelogram identity. -/
theorem abelianPullbackClass_parallelogram (L : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L)
    (hCube : CubicalLineBundleClass J L) (T : Over B) (x y : Additive (T ⟶ G)) :
    abelianPullbackClass J L T (x + y) + abelianPullbackClass J L T (x - y) =
      2 • (abelianPullbackClass J L T x + abelianPullbackClass J L T y) := by
  have h := abelianPullbackClass_cube J L hCube T x y (-y)
  rw [add_neg_cancel_right, add_neg_cancel, abelianPullbackClass_neg J L T hSym,
    abelianPullbackClass_zero J L T, add_zero, ← sub_eq_add_neg] at h
  rw [← h]
  abel

/-- The actual line-bundle class of a weighted difference is computed
by the symmetric cube relation. -/
theorem abelianPullbackClass_weighted_difference (L : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L)
    (hCube : CubicalLineBundleClass J L) (T : Over B)
    (m n : ℕ) (x y : Additive (T ⟶ G)) :
    abelianPullbackClass J L T (m • x - n • y) =
      m ^ 2 • abelianPullbackClass J L T x + n ^ 2 • abelianPullbackClass J L T y -
        (m * n) • cubicalCross (abelianPullbackClass J L T) x y :=
  cubical_map_weighted_difference (abelianPullbackClass J L T)
    (abelianPullbackClass_zero J L T) (abelianPullbackClass_neg J L T hSym)
    (abelianPullbackClass_cube J L hCube T) m n x y

/-- Multiplying an actual map into the abelian variety by a natural
number scales the pullback of a symmetric cubical line by its square. -/
theorem abelianPullbackClass_natPow (L : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L)
    (hCube : CubicalLineBundleClass J L) (T : Over B) (f : T ⟶ G) (m : ℕ) :
    LineBundleClass.pullback (f ^ m).left L = (LineBundleClass.pullback f.left L) ^ (m ^ 2) :=
  cubical_map_nsmul (abelianPullbackClass J L T)
    (abelianPullbackClass_zero J L T) (abelianPullbackClass_neg J L T hSym)
    (abelianPullbackClass_cube J L hCube T) m (Additive.ofMul f)

end
end GonalityDensity

#print axioms GonalityDensity.abelianPullbackClass_cube
#print axioms GonalityDensity.abelianPullbackClass_weighted_difference
#print axioms GonalityDensity.abelianPullbackClass_natPow
#print axioms GonalityDensity.cubicalLineBundleClass_of_identityFaceTriviality
#print axioms GonalityDensity.cubicalLineBundleClass_of_identityFaceTriviality_modules
#print axioms GonalityDensity.abelianPullbackClass_parallelogram
