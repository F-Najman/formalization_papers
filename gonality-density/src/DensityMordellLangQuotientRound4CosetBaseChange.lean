import DensityMordellLangQuotientRound4ProperQuotient

/-!
# The abelian coset relation commutes with field extensions
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

local notation "B" => Spec (CommRingCat.of k)
local notation "B'" => Spec (CommRingCat.of L)
local notation "g" => Spec.algebraMap k L
local notation "F" => Over.pullback g

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the two relation projections detects the same cosets
as the abelian subvariety over the extension field. -/
theorem baseChange_abelianCosetRelation_iff {J C : AbelianVariety k}
    (i : C.toOver ⟶ J.toOver) {T : Over B'}
    (a b : T ⟶ (J.baseChange L).toOver) :
    Rel.ofPairHom ((F).map (cosetSliceFst i (𝟙 J.toOver)))
      ((F).map (cosetSliceSnd i (𝟙 J.toOver))) T a b ↔
        ∃ d : T ⟶ (C.baseChange L).toOver,
          b = ((d ≫ (F).map i) : T ⟶ (J.baseChange L).toOver) * a := by
  let p₁ := cosetSliceFst i (𝟙 J.toOver)
  let p₂ := cosetSliceSnd i (𝟙 J.toOver)
  let adj := Over.mapPullbackAdj g
  let eJ := GroupScheme.baseChangePointMulEquiv g (Grp.mk J.toOver) T
  let eC := GroupScheme.baseChangePointMulEquiv g (Grp.mk C.toOver) T
  have hcomp (d : T ⟶ (C.baseChange L).toOver) :
      eJ (d ≫ (F).map i) = eC d ≫ i := adj.homEquiv_naturality_right_symm d i
  have hRel : Rel.ofPairHom ((F).map p₁) ((F).map p₂) T a b ↔
      Rel.ofPairHom p₁ p₂ ((Over.map g).obj T) (eJ a) (eJ b) := by
    constructor
    · rintro ⟨w, h₁, h₂⟩
      refine ⟨(adj.homEquiv T _).symm w, ?_, ?_⟩
      · rw [← adj.homEquiv_naturality_right_symm, h₁]
        rfl
      · rw [← adj.homEquiv_naturality_right_symm, h₂]
        rfl
    · rintro ⟨w, h₁, h₂⟩
      refine ⟨adj.homEquiv T _ w, ?_, ?_⟩
      · rw [← adj.homEquiv_naturality_right, h₁]
        exact (adj.homEquiv T _).apply_symm_apply a
      · rw [← adj.homEquiv_naturality_right, h₂]
        exact (adj.homEquiv T _).apply_symm_apply b
  rw [hRel, abelianCosetRelation_iff i]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨eC.symm d, eJ.injective ?_⟩
    rw [map_mul, hcomp, eC.apply_symm_apply, hd]
  · rintro ⟨d, hd⟩
    refine ⟨eC d, ?_⟩
    rw [hd, map_mul, hcomp]

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a relation of schemes is an equivalence relation whenever
the original pair is an equivalence relation. -/
theorem isEquivalenceRelation_pullback_over {S S' : Scheme.{u}} (s : S' ⟶ S)
    {R X : Over S} (p₁ p₂ : R ⟶ X) (h : IsEquivalenceRelation p₁ p₂) :
    IsEquivalenceRelation ((Over.pullback s).map p₁) ((Over.pullback s).map p₂) := by
  let G := Over.pullback s
  let A := Over.mapPullbackAdj s
  have he := isEquivalenceRelation_iff.mp h
  have hRel (T : Over S') (a b : T ⟶ G.obj X) :
      Rel.ofPairHom (G.map p₁) (G.map p₂) T a b ↔
        Rel.ofPairHom p₁ p₂ ((Over.map s).obj T)
          ((A.homEquiv T X).symm a) ((A.homEquiv T X).symm b) := by
    constructor
    · rintro ⟨w, e₁, e₂⟩
      exact ⟨(A.homEquiv T R).symm w,
        (A.homEquiv_naturality_right_symm w p₁).symm.trans (congrArg _ e₁),
        (A.homEquiv_naturality_right_symm w p₂).symm.trans (congrArg _ e₂)⟩
    · rintro ⟨w, e₁, e₂⟩
      exact ⟨A.homEquiv T R w,
        (A.homEquiv_naturality_right w p₁).symm.trans
          ((congrArg (A.homEquiv T X) e₁).trans ((A.homEquiv T X).apply_symm_apply a)),
        (A.homEquiv_naturality_right w p₂).symm.trans
          ((congrArg (A.homEquiv T X) e₂).trans ((A.homEquiv T X).apply_symm_apply b))⟩
  refine isEquivalenceRelation_iff.mpr ⟨⟨fun T a b e₁ e₂ ↦ ?_⟩, fun T ↦ ⟨?_, ?_, ?_⟩⟩
  · apply (A.homEquiv T R).symm.injective
    apply h.hom_ext
    · exact (A.homEquiv_naturality_right_symm a p₁).symm.trans
        ((congrArg _ e₁).trans (A.homEquiv_naturality_right_symm b p₁))
    · exact (A.homEquiv_naturality_right_symm a p₂).symm.trans
        ((congrArg _ e₂).trans (A.homEquiv_naturality_right_symm b p₂))
  · intro x
    exact (hRel T x x).mpr ((he.2 _).refl _)
  · intro x y hxy
    exact (hRel T y x).mpr ((he.2 _).symm ((hRel T x y).mp hxy))
  · intro x y z hxy hyz
    exact (hRel T x z).mpr ((he.2 _).trans ((hRel T x y).mp hxy) ((hRel T y z).mp hyz))

#print axioms baseChange_abelianCosetRelation_iff
#print axioms isEquivalenceRelation_pullback_over

end
end GonalityDensity
