import DensityMordellLangSpreadClosedImmersion
import TauCeti.AlgebraicGeometry.Chow

/-! # Separatedness and properness spread from the generic fibre -/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem separated_pullback_iff_closed_diagonal {S T : Scheme.{u}} (X : Over S)
    (a : T ⟶ S) :
    IsSeparated ((Over.pullback a).obj X).hom ↔
      IsClosedImmersion ((Over.pullback a).map
        (Over.homMk (pullback.diagonal X.hom) :
          X ⟶ Over.mk (pullback.snd X.hom X.hom ≫ X.hom))).left := by
  change IsSeparated (pullback.snd X.hom a) ↔ _
  have he : (pullbackSymmetry X.hom a).hom ≫ pullback.fst a X.hom = pullback.snd X.hom a := by simp
  rw [← he, MorphismProperty.cancel_left_of_respectsIso @IsSeparated, isSeparated_iff,
    diagonal_pullback_fst, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
    MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion]

set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented morphism separated on the generic fibre becomes separated
over some open neighbourhood of the generic point. -/
theorem exists_open_baseChange_separated_of_generic
    {S T : Scheme.{u}} [IsNoetherian S] [IrreducibleSpace S]
    (a : T ⟶ S) [Flat a] (ha : Set.range a = {genericPoint S})
    (X : Over S) [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (h : IsSeparated ((Over.pullback a).obj X).hom) :
    ∃ W : S.Opens, genericPoint S ∈ W ∧ IsSeparated ((Over.pullback W.ι).obj X).hom := by
  let Y := Over.mk (pullback.snd X.hom X.hom ≫ X.hom)
  let d : X ⟶ Y := Over.homMk (pullback.diagonal X.hom)
  have hd : IsImmersion d.left := inferInstanceAs (IsImmersion (pullback.diagonal X.hom))
  have hdq : QuasiCompact d.left := inferInstanceAs (QuasiCompact (pullback.diagonal X.hom))
  have hF := (separated_pullback_iff_closed_diagonal X a).mp h
  have hYfp : LocallyOfFinitePresentation Y.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd X.hom X.hom ≫ X.hom))
  have hYqc : QuasiCompact Y.hom :=
    inferInstanceAs (QuasiCompact (pullback.snd X.hom X.hom ≫ X.hom))
  have hY : IsNoetherian Y.left := isNoetherian_of_finiteType Y.hom
  obtain ⟨W, hW, hD⟩ := exists_open_baseChange_closedImmersion_of_generic a ha d hF
  exact ⟨W, hW, (separated_pullback_iff_closed_diagonal X W.ι).mpr hD⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For a separated finite-type model over an affine Noetherian integral base,
properness of the generic fibre spreads to a neighbourhood of the generic point. -/
theorem exists_open_baseChange_proper_of_generic_of_separated
    {S T : Scheme.{u}} [IsAffine S] [IsNoetherian S] [IrreducibleSpace S]
    (a : T ⟶ S) [Flat a] (ha : Set.range a = {genericPoint S})
    (X : Over S) [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (h : IsProper ((Over.pullback a).obj X).hom) :
    ∃ W : S.Opens, genericPoint S ∈ W ∧ IsProper ((Over.pullback W.ι).obj X).hom := by
  have : IsNoetherian X.left := isNoetherian_of_finiteType X.hom
  let R := Γ(S, ⊤)
  let f : X.left ⟶ Spec R := X.hom ≫ S.isoSpec.hom
  have hfSep : IsSeparated f := inferInstanceAs (IsSeparated (X.hom ≫ S.isoSpec.hom))
  have hfType : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (X.hom ≫ S.isoSpec.hom))
  obtain ⟨Y, p, σ, hσ, i, w, hp, hsurj, hi, _⟩ :=
    exists_chowModification_of_finite_irreducibleComponents f
      (finite_irreducibleComponents_of_isNoetherian (X := X.left))
  have : Finite σ := hσ
  have : IsNoetherian Y := isNoetherian_of_finiteType p
  let pr := Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R)
  have hpr : IsProper pr :=
    inferInstanceAs (IsProper (Proj (MvPolynomial.homogeneousSubmodule σ R) ↘ Spec (.of (↥R))))
  let P := Over.mk (pr ≫ S.isoSpec.inv)
  let Z := Over.mk (p ≫ X.hom)
  have hP : IsProper P.hom := inferInstanceAs (IsProper (pr ≫ S.isoSpec.inv))
  have hPnoeth : IsNoetherian P.left := isNoetherian_of_finiteType P.hom
  let p' : Z ⟶ X := Over.homMk p rfl
  let i' : Z ⟶ P := Over.homMk i (by
    change i ≫ pr ≫ S.isoSpec.inv = p ≫ X.hom
    rw [← Category.assoc, ← w]
    simp [f])
  have hp' : IsProper p'.left := inferInstanceAs (IsProper p)
  have hi' : IsImmersion i'.left := hi
  have hi'qc : QuasiCompact i'.left := inferInstanceAs (QuasiCompact i)
  let p_a := (Over.pullback a).map p'
  let i_a := (Over.pullback a).map i'
  have hpa : IsProper p_a.left :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (Over.isPullback_pullback_map_left a p').flip inferInstance
  have hiz : IsProper ((Over.pullback a).obj Z).hom := by
    rw [← Over.w p_a]
    infer_instance
  have hPa : IsProper ((Over.pullback a).obj P).hom :=
    inferInstanceAs (IsProper (pullback.snd P.hom a))
  have hiap : IsProper i_a.left := by
    have : IsProper (i_a.left ≫ ((Over.pullback a).obj P).hom) := by
      rw [Over.w i_a]
      exact hiz
    exact IsProper.of_comp _ ((Over.pullback a).obj P).hom
  have hiaI : IsImmersion i_a.left :=
    MorphismProperty.of_isPullback (P := @IsImmersion)
      (Over.isPullback_pullback_map_left a i').flip inferInstance
  have hia : IsClosedImmersion i_a.left :=
    IsClosedImmersion.of_isPreimmersion _ i_a.left.isClosedMap.isClosed_range
  obtain ⟨W, hW, hI⟩ := exists_open_baseChange_closedImmersion_of_generic a ha i' hia
  let p_W := (Over.pullback W.ι).map p'
  let i_W := (Over.pullback W.ι).map i'
  have hiW : IsClosedImmersion i_W.left := hI
  have hPW : IsProper ((Over.pullback W.ι).obj P).hom :=
    inferInstanceAs (IsProper (pullback.snd P.hom W.ι))
  have hZ : IsProper ((Over.pullback W.ι).obj Z).hom := by
    rw [← Over.w i_W]
    infer_instance
  have hs : Surjective p_W.left :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (Over.isPullback_pullback_map_left W.ι p').flip hsurj
  have hZ' : UniversallyClosed (p_W.left ≫ ((Over.pullback W.ι).obj X).hom) := by
    rw [Over.w p_W]
    infer_instance
  have hX := UniversallyClosed.of_comp_surjective p_W.left ((Over.pullback W.ι).obj X).hom
  have hsep : IsSeparated ((Over.pullback W.ι).obj X).hom :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom W.ι))
  have hft : LocallyOfFiniteType ((Over.pullback W.ι).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom W.ι))
  have hqc : QuasiCompact ((Over.pullback W.ι).obj X).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd X.hom W.ι))
  exact ⟨W, hW, ⟨⟩⟩

#print axioms exists_open_baseChange_separated_of_generic
#print axioms exists_open_baseChange_proper_of_generic_of_separated

end
end GonalityDensity
