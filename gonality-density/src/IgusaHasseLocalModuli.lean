import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
import IgusaPrincipalMassQuotient

/-!
# Lifting a full level marking on a Henselian test family

The relative full-level basis scheme is étale when the level is invertible.
Its residue-field point lifts uniquely, giving a classifying morphism to the
actual full-level modular quotient.
-/

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace IgusaHasseLocal

noncomputable section

/-- The arrow from the closed point to the terminal test object over a local spectrum. -/
def closedPointTestHom (R : CommRingCat.{u}) [IsLocalRing R] :
    Over.mk (CommRingCat.localClosedPoint R) ⟶ Over.mk (𝟙 (Spec R)) :=
  Over.homMk (CommRingCat.localClosedPoint R) (Category.comp_id _)

variable (R : CommRingCat.{u}) [HenselianLocalRing R]
  {B : Scheme.{u}} (f : Spec R ⟶ B) (E : EllipticCurveGeom (Spec R))
  (N : ℕ) [NeZero N]

local notation "𝒳" => (EllObj.mk (Spec R) f E)

/-- A marking of the special fibre extends uniquely to full level on the Henselian
test family, as an actual Drinfeld basis in the modular moduli problem. -/
theorem existsUnique_fullLevel_lift (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (α : (ModuliProblem.gamma B N).obj
      (op ((𝒳).baseChangeFunctor.obj (Over.mk (CommRingCat.localClosedPoint R))))) :
    ∃! β : (ModuliProblem.gamma B N).obj
      (op ((𝒳).baseChangeFunctor.obj (Over.mk (𝟙 (Spec R))))),
      (ModuliProblem.gamma B N).map
        ((𝒳).baseChangeFunctor.map (closedPointTestHom R)).op β = α := by
  let C := Over.mk (CommRingCat.localClosedPoint R)
  let T := Over.mk (𝟙 (Spec R))
  let i := closedPointTestHom R
  let V := (𝒳).drinfeldBasisScheme N
  let eC := ModuliProblem.gammaBaseChangeEquiv (N := N) 𝒳 C
  let eT := ModuliProblem.gammaBaseChangeEquiv (N := N) 𝒳 T
  let s : C ⟶ V := eC α
  have hEt : Etale V.hom := ((ModuliProblem.gammaRelRepData B N).hasProperty_iff).mp
    (ModuliProblem.hasProperty_etale_gammaRelRepData B N hN) 𝒳
  obtain ⟨g, ⟨hg, hrs⟩, hunique⟩ :=
    CommRingCat.existsUnique_lift_localClosedPoint R V.hom s.left (Over.w s)
  let v : T ⟶ V := Over.homMk g hg
  refine ⟨eT.symm v, ?_, ?_⟩
  · apply eC.injective
    change eC ((ModuliProblem.gamma B N).map ((𝒳).baseChangeFunctor.map i).op (eT.symm v)) = s
    rw [show eC ((ModuliProblem.gamma B N).map ((𝒳).baseChangeFunctor.map i).op (eT.symm v)) =
      i ≫ eT (eT.symm v) from ModuliProblem.gammaBaseChangeEquiv_map 𝒳 i _,
      Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext hrs
  · intro β hβ
    apply eT.injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    change (eT β).left = g
    apply hunique
    refine ⟨Over.w (eT β), ?_⟩
    have h := ModuliProblem.gammaBaseChangeEquiv_map 𝒳 i β
    change eC ((ModuliProblem.gamma B N).map
      ((𝒳).baseChangeFunctor.map (closedPointTestHom R)).op β) = i ≫ eT β at h
    rw [hβ] at h
    exact congrArg (fun z : C ⟶ V ↦ z.left) h.symm

section Classification

open IgusaPrincipalMass

variable {K : Type u} [Field K]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
  (fK : Spec R ⟶ Spec (.of K))

local notation "𝒱" => (EllObj.mk (Spec R) fK E)

/-- The lifted full level on a test family gives an actual modular classifying morphism
whose restriction to the closed point classifies the prescribed special fibre. -/
theorem exists_fullLevel_classification
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op ((𝒱).baseChangeFunctor.obj (Over.mk (CommRingCat.localClosedPoint R))))) :
    ∃ (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
          (op ((𝒱).baseChangeFunctor.obj (Over.mk (𝟙 (Spec R))))))
      (g : Spec R ⟶ fullLevelScheme K N),
        g = classifyFullLevel β ∧
        CommRingCat.localClosedPoint R ≫ g = classifyFullLevel α ∧
        g ≫ (fullLevelSchemeOver K N hN hlevel).hom = fK := by
  obtain ⟨β, hβ, _⟩ := existsUnique_fullLevel_lift R fK E N
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN) α
  refine ⟨β, classifyFullLevel β, rfl, ?_, ?_⟩
  · have h := classifyFullLevel_map ((𝒱).baseChangeFunctor.map (closedPointTestHom R)) β
    rw [hβ] at h
    exact h.symm
  · have h := classifyFullLevel_comp_structure hN hlevel β
    change classifyFullLevel β ≫ (fullLevelSchemeOver K N hN hlevel).hom = (𝟙 _) ≫ fK at h
    rwa [Category.id_comp] at h

end Classification

/-- The pullback from the stalk at the image of the closed point of a test spectrum
to the local coefficient ring of the test family. -/
def testStalkMap {Y : Scheme.{u}} (g : Spec R ⟶ Y) :
    Y.presheaf.stalk (g (IsLocalRing.closedPoint R)) →+* R :=
  (g.stalkMap (IsLocalRing.closedPoint R) ≫ (stalkClosedPointIso R).hom).hom

instance isLocalHom_testStalkMap {Y : Scheme.{u}} (g : Spec R ⟶ Y) :
    IsLocalHom (testStalkMap R g) := by
  unfold testStalkMap
  exact @CommRingCat.isLocalHom_comp _ _ _
    (g.stalkMap (IsLocalRing.closedPoint R)) (stalkClosedPointIso R).hom
    (isLocalHom_of_iso _) (g.prop _)

end
end IgusaHasseLocal
