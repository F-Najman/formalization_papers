import Theorem13bGeneric
import FiniteProjectiveDVRClosedFiber

/-! # The connected closed fibre and its dense modular open -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open SectionFive.GoodPrime NajmanSupersingular.YOneModel
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
local notation "R" => DVR p
local notation "κ" => ResidueField (DVR p)
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "u" => arithmeticOpenStructure N p G hg hl
local notation "ι" => Scheme.Hom.toNormalization (coarseProjectiveJ N p G hg hl)
local notation "b" => Spec.algebraMap R κ

include hd in
/-- Connectedness of the entire ordinary closed fibre follows from flatness,
properness, and geometric integrality of the generic fibre. -/
theorem arithmeticXG_closed_connected : ConnectedSpace (pullback f b : Scheme) := by
  let X := arithmeticXG N p G hg hl
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  let j := (coarseProjectiveJ N p G hg hl).fromNormalization
  have : IsFinite j := arithmeticXG_finite N p G hg hl
  have : j.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : Flat (X ↘ Spec (.of R)) := arithmeticXG_flat N p G hg hl
  have : IsProper (X ↘ Spec (.of R)) := arithmeticXG_proper N p G hg hl
  let η := Spec.algebraMap R ℚ
  have H := arithmeticXG_generic_geometricallyIntegral N p G hg hl hd
  have : GeometricallyIntegral (pullback.snd (X ↘ Spec (.of R)) η) := by
    change GeometricallyIntegral (pullback.snd f η)
    rw [← pullbackSymmetry_hom_comp_fst f η, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
    exact H
  exact finiteToProjectiveLine_principalClosedFiber_connectedSpace R ℚ j (residue_surjective («R» := R))

private def openInModel : Over.mk u ⟶ Over.mk f := Over.homMk ι (by
  change ι ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _ = _
  rw [Scheme.Hom.toNormalization_fromNormalization_assoc, coarseProjectiveJ, Category.assoc, projectiveLine.polynomialChartι_over]
  rfl)

include hd in
/-- The noncuspidal open is dense in the smooth closed fibre. -/
private theorem closedOpen_dominant [Smooth (pullback.snd f b)] :
    IsDominant ((Over.pullback b).map (openInModel N p G hg hl)).left := by
  let a := openInModel N p G hg hl
  let i := ((Over.pullback b).map a).left
  have h := arithmeticXG_closed_connected N p G hg hl hd
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f b)
  have := isRegularLocalRing_stalk_of_smooth (pullback.snd f b)
  have : IsIntegral (pullback f b) := isIntegral_of_connected_of_isRegularLocalRing_stalk _
  have : IsOpenImmersion a.left := arithmeticXG_openImmersion N p G hg hl
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left b a).flip (inferInstance : IsOpenImmersion a.left)
  let L := AlgebraicClosure κ
  let c := Spec.algebraMap κ L
  let _ : CharP κ p := charP_of_injective_ringHom («f» := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap κ L).injective p
  have hL : IrreducibleSpace (pullback u (c ≫ b) : Scheme) := arithmeticOpenSpecial_irreducible N p G hg hl (c ≫ b) hd
  let e := pullbackLeftPullbackSndIso u b c
  have : Nonempty (pullback u b : Scheme) := Nonempty.map (e.inv ≫ pullback.fst (pullback.snd u b) c) hL.toNonempty
  exact isDominant_of_isOpenImmersion (X := pullback f b) (U := pullback u b) i

include hd in
private theorem closed_geom_irreducible [Smooth (pullback.snd f b)] {L : Type} [Field L] [IsAlgClosed L]
    (c : Spec (.of L) ⟶ Spec (.of κ)) [CharP L p] :
    IrreducibleSpace (pullback (pullback.snd f b) c : Scheme) := by
  let a := openInModel N p G hg hl
  let a₀ := (Over.pullback b).map a
  let i := ((Over.pullback c).map a₀).left
  have : IsDominant a₀.left := closedOpen_dominant N p G hg hl hd
  have : IsDominant i := IsDominant.of_isPullback_of_isOpenMap (Over.isPullback_pullback_map_left c a₀).flip
    (pullback.fst (pullback.snd f b) c).isOpenMap
  have H := arithmeticOpenSpecial_irreducible N p G hg hl (c ≫ b) hd
  have : IrreducibleSpace ((Over.pullback c).obj ((Over.pullback b).obj (Over.mk u))).left :=
    (pullbackLeftPullbackSndIso u b c).hom.homeomorph.irreducibleSpace_iff.mpr H
  exact i.irreducibleSpace_of_isDominant

include hd in
/-- Smoothness of the closed fibre suffices for its geometric integrality. -/
theorem arithmeticXG_closed_geometricallyIntegral [Smooth (pullback.snd f b)] :
    GeometricallyIntegral (pullback.snd f b) := by
  have : AlgebraicGeometry.IsReduced (pullback f b) := (pullback.snd f b).isReduced_of_smooth
  have : GeometricallyReduced (pullback.snd f b) := inferInstance
  suffices GeometricallyIrreducible (pullback.snd f b) by exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ _
  let c := Spec.algebraMap κ K
  let L := AlgebraicClosure K
  let v := Spec.algebraMap K L
  let _ : CharP κ p := charP_of_injective_ringHom («f» := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap κ K).injective p
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have H := closed_geom_irreducible N p G hg hl hd (v ≫ c)
  let s := pullback.snd f b
  let e := pullbackLeftPullbackSndIso s c v
  have : IrreducibleSpace (pullback (pullback.snd s c) v : Scheme) := e.hom.homeomorph.irreducibleSpace_iff.mpr H
  have : Surjective v := inferInstanceAs (Surjective (Spec.algebraMap K L))
  let j := pullback.fst (pullback.snd s c) v
  exact j.surjective.irreducibleSpace j.continuous

#print axioms arithmeticXG_closed_connected
#print axioms arithmeticXG_closed_geometricallyIntegral
end
end Theorem13
