import IgusaPrescribedMarkedTrait
import IgusaPrescribedMarkedBaseMaps

/-! # Good-reduction specialization of the prescribed Weil pairing -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem MonoidalCategory MonObj
open IgusaTameGenus WeierstrassCurve

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 3500

attribute [local instance] Classical.decEq

private abbrev model {A : Type} [CommRing A] {S : Scheme}
    (W : WeierstrassCurve A) [W.IsElliptic] (b : Spec (.of A) ⟶ S) :=
  EllObj.mk _ b W.toEllipticCurveGeom

private abbrev Level {A : Type} [CommRing A] {S : Scheme}
    (W : WeierstrassCurve A) [W.IsElliptic] (b : Spec (.of A) ⟶ S)
    (N : ℕ) [NeZero N] :=
  (gamma S N).obj (op (model W b))

private abbrev after {A D : Type} [CommRing A] [CommRing D]
    {S : Scheme} (b : Spec (.of A) ⟶ S) (f : A →+* D) :=
  Spec.map (CommRingCat.ofHom f) ≫ b

private def changeGround {A : Type} [CommRing A] {S T : Scheme}
    (W : WeierstrassCurve A) [W.IsElliptic]
    (b : Spec (.of A) ⟶ S) (c : Spec (.of A) ⟶ T)
    (N : ℕ) [NeZero N] (α : Level W b N) :
    Level W c N :=
  (gammaEquiv (model W c)).symm (gammaEquiv (model W b) α)

private theorem fullMarkingSections_changeGround {A : Type} [CommRing A] {S T : Scheme}
    (W : WeierstrassCurve A) [W.IsElliptic]
    (b : Spec (.of A) ⟶ S) (c : Spec (.of A) ⟶ T)
    (N : ℕ) [NeZero N] (α : Level W b N) :
    fullMarkingSections N (model W c) (changeGround W b c N α) =
      fullMarkingSections N (model W b) α :=
  congrArg Subtype.val (Equiv.apply_symm_apply (gammaEquiv (model W c)) _)

private theorem fullMarkingSections_pow_level {A : Type} [CommRing A] {S : Scheme}
    (W : WeierstrassCurve A) [W.IsElliptic]
    (b : Spec (.of A) ⟶ S) (N : ℕ) [NeZero N] (α : Level W b N)
    (r : ZMod N × ZMod N) :
    fullMarkingSections N (model W b) α (Multiplicative.ofAdd r) ^ N = 1 := by
  have H : ((Multiplicative.ofAdd r : Multiplicative (ZMod N × ZMod N))) ^ N = 1 := by
    apply Multiplicative.toAdd.injective
    change N • r = 0
    ext <;> simp [nsmul_eq_mul]
  rw [← map_pow, H, map_one]

private theorem exists_markedDivisionFibre {A K : Type} [CommRing A] [IsDomain A] [Field K]
    (W : WeierstrassCurve A) [W.IsElliptic] (b : Spec (.of A) ⟶ Spec (.of K))
    {S : Scheme} (c : Spec (.of A) ⟶ S) {N : ℕ} [NeZero N] [NeZero (N * N)]
    (hN : IsUnit (N : A)) (α : Level W b N) (β : Level W c (N * N)) :
    ∃ (β' : Level W b (N * N)) (r : ZMod (N * N) × ZMod (N * N)),
      ∀ {F : Type} [Field F] (f : A →+* F),
        (N : ℤ) • basisPoint (localMarkBaseChange W b β' f) r =
          basisPoint (localMarkBaseChange W b α f) (0, 1) := by
  let Q := fullMarkingSections N (model W b) α (Multiplicative.ofAdd (0, 1))
  have hQ : Q ^ N = 1 := fullMarkingSections_pow_level W b N α (0, 1)
  let β' := changeGround W c b (N * N) β
  let β₀ := changeGround W b (𝟙 (Spec (.of A))) (N * N) β'
  obtain ⟨r, hr⟩ := exists_integral_division_index_of_squareMarking W N hN β₀ Q hQ
  have hr' : fullMarkingSections (N * N) (model W b) β' (Multiplicative.ofAdd r) ^ N = Q := by
    rw [← fullMarkingSections_changeGround W b (𝟙 (Spec (.of A))) (N * N) β']
    exact hr
  refine ⟨β', r, ?_⟩
  intro F _ f
  let E := localWeierstrassBaseChange W b f
  have H := division_index_specializes (N * N) E N β' r Q hr'
  have QF : fullMarkingSections N (model (W.map f) (after b f))
      (localMarkBaseChange W b α f) (Multiplicative.ofAdd (0, 1)) =
      EllipticCurveGeom.pointsPullback E.isPullback E.zero_total Q := by
    rw [localMarkBaseChange, fullMarkingSections_baseChange]
    rfl
  rw [← QF] at H
  rw [natCast_zsmul]
  apply Multiplicative.ofAdd.injective
  change ((W.map f).toEllipticCurveGeomPointsMulEquiv
    (fullMarkingSections (N * N) (model (W.map f) (after b f))
      (localMarkBaseChange W b β' f) (Multiplicative.ofAdd r))) ^ N =
    (W.map f).toEllipticCurveGeomPointsMulEquiv
      (fullMarkingSections N (model (W.map f) (after b f))
        (localMarkBaseChange W b α f) (Multiplicative.ofAdd (0, 1)))
  rw [← map_pow]
  exact congrArg (W.map f).toEllipticCurveGeomPointsMulEquiv H

/-- The actual field-level Weil pairing specializes across an arbitrary
good-reduction trait carrying the tame full marking. A common étale trait
provides the square-level sections used to compare both fibres. -/
theorem hasGoodReductionWeilSpecialization
    {K : Type} [Field K] [IsAlgClosed K] {N : ℕ} [NeZero N]
    (hN : (N : K) ≠ 0) (h3 : 3 ≤ N) (ζ : Additive (rootsOfUnity N K)) :
    HasGoodReductionWeilSpecialization hN ζ := by
  intro A _ _ _ F _ _ b W _ α j s hj hs
  let : IsLocalHom s := hs
  dsimp only
  intro hG
  have hNA : IsUnit (N : A) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hN).map (Spec.preimage b).hom
  let : NeZero (N * N) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne N)⟩
  have hNA' : IsUnit ((N * N : ℕ) : A) := by
    simpa only [Nat.cast_mul] using hNA.mul hNA
  obtain ⟨S, hRing, hAlg, _, _, g, hDomain, hDVR, hLocal, hEtale, _, ⟨β⟩⟩ :=
    exists_splitMarking_over_etale_trait W (N * N) hNA'
  let : CommRing S := hRing
  let : Algebra A S := hAlg
  let B := Localization.Away g
  let : IsDomain B := hDomain
  let : IsDiscreteValuationRing B := hDVR
  let : IsLocalHom (algebraMap A B) := hLocal
  let : Algebra.Etale A B := hEtale
  obtain ⟨jB, sB, jF, sK, _, _, _, hjB, hsB, hjF, hsK⟩ :=
    exists_generic_and_residue_lifts_of_etale_trait (B := B) j hj s
  let f := algebraMap A B
  let V := W.map f
  let : V.IsElliptic := WeierstrassCurve.instIsEllipticMap W f
  let c := after b f
  let α' := localMarkBaseChange W b α f
  have hNB : IsUnit (N : B) := by
    simpa only [map_natCast] using hNA.map f
  obtain ⟨β', r, hdiv⟩ := exists_markedDivisionFibre V c (Spec.algebraMap A B) hNB α' β
  let fF := algebraMap B (FractionRing B)
  let fK := residue B
  let J := jF.comp fF
  let S' := sK.comp fK
  have hJ : J.comp f = j := by
    change (jF.comp fF).comp (algebraMap A B) = j
    rw [show jF.comp fF = jB from hjF, hjB]
  have hS : S'.comp f = s := by
    change (sK.comp fK).comp (algebraMap A B) = s
    rw [show sK.comp fK = sB from hsK, hsB]
  have hNF : (N : FractionRing B) ≠ 0 := by
    simpa only [map_natCast] using (hNB.map fF).ne_zero
  have hNK : (N : ResidueField B) ≠ 0 := by
    simpa only [map_natCast] using (hNB.map fK).ne_zero
  have hLF : (N : F) ≠ 0 := by
    simpa only [map_natCast] using (_root_.map_ne_zero jF).mpr hNF
  let zB := restrictRootsOfUnity (Spec.preimage c).hom N ζ.toMul
  have hgValue := (markedFieldWeilValue_localMarkBaseChange_comp hN h3
    V c α' fF jF hLF).trans
    (markedFieldWeilValue_localMarkBaseChange_comp hN h3 W b α f J hLF)
  rw [hJ] at hgValue
  have hsValue := (markedFieldWeilValue_localMarkBaseChange_comp hN h3
    V c α' fK sK hN).trans
    (markedFieldWeilValue_localMarkBaseChange_comp hN h3 W b α f S' hN)
  rw [hS] at hsValue
  have hgRoot := (markedFieldWeilRoot_localBaseChange_comp b f J ζ).symm.trans
    (markedFieldWeilRoot_localBaseChange_restrict c J ζ)
  rw [hJ] at hgRoot
  have hsRoot := (markedFieldWeilRoot_localBaseChange_comp b f S' ζ).symm.trans
    (markedFieldWeilRoot_localBaseChange_restrict c S' ζ)
  rw [hS] at hsRoot
  have hresult := markedFieldWeilValue_specializes_of_markedSplitTrait V c jF sK α' β' r
    hNF hNK hLF hN zB (hdiv fF) (hdiv fK) (hgValue.trans (hG.trans hgRoot))
  exact hsValue.symm.trans (hresult.trans hsRoot.symm)

#print axioms exists_markedDivisionFibre
#print axioms hasGoodReductionWeilSpecialization

end
end IgusaPrescribedPairing
