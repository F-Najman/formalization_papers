import IgusaPrescribedSplitTrait
import IgusaPrescribedSplitSections
import IgusaPrescribedMarkedBaseMaps

/-! # Weil-pairing specialization for the actual marked section families -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny
open MonoidalCategory MonObj ModuliProblem WeierstrassCurve WeierstrassCurve.Affine
open IgusaTameCuspInertia IgusaTameGenus

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

attribute [local instance] Classical.decEq

private abbrev markedModel {R K : Type} [CommRing R] [Field K]
    (W : WeierstrassCurve R) [W.IsElliptic] (b : Spec (.of R) ⟶ Spec (.of K)) :=
  EllObj.mk _ b W.toEllipticCurveGeom

private abbrev Mark {R K : Type} [CommRing R] [Field K]
    (W : WeierstrassCurve R) [W.IsElliptic] (b : Spec (.of R) ⟶ Spec (.of K))
    (N : ℕ) [NeZero N] := (gamma (Spec (.of K)) N).obj (op (markedModel W b))

private abbrev after {R F K : Type} [CommRing R] [CommRing F] [Field K]
    (f : R →+* F) (b : Spec (.of R) ⟶ Spec (.of K)) := Spec.map (CommRingCat.ofHom f) ≫ b

private abbrev markedTorsion {F K : Type} [Field F] [Field K]
    (V : WeierstrassCurve F) [V.IsElliptic] (b : Spec (.of F) ⟶ Spec (.of K))
    {N : ℕ} [NeZero N] (α : Mark V b N) (hn : (N : F) ≠ 0) (v : ZMod N × ZMod N) :
    Submodule.torsionBy ℤ V.toAffine.Point (N : ℤ) :=
  markedFieldTorsionEquiv N V b α hn v

private theorem markedTorsion_coe {F K : Type} [Field F] [Field K]
    (V : WeierstrassCurve F) [V.IsElliptic] (b : Spec (.of F) ⟶ Spec (.of K))
    {N : ℕ} [NeZero N] (α : Mark V b N) (hn : (N : F) ≠ 0) (v : ZMod N × ZMod N) :
    (markedTorsion V b α hn v : V.toAffine.Point) = basisPoint α v :=
  markedFieldTorsionEquiv_apply_coe N V b α hn v

private abbrev markedProjectiveSection {R K : Type} [CommRing R] [Field K]
    (W : WeierstrassCurve R) [W.IsElliptic] (b : Spec (.of R) ⟶ Spec (.of K))
    {N : ℕ} [NeZero N] (α : Mark W b N) (v : ZMod N × ZMod N) :
    𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver :=
  markedWeilKernelSection W b α v ≫ W.toEllipticCurveGeomOverIso.hom

private theorem markedProjectiveSection_baseChange {R F K : Type} [CommRing R] [Field F] [Field K]
    (W : WeierstrassCurve R) [W.IsElliptic] (b : Spec (.of R) ⟶ Spec (.of K))
    {N : ℕ} [NeZero N] (α : Mark W b N) (v : ZMod N × ZMod N) (φ : R →+* F) :
    projModelSectionBaseChange W φ (markedProjectiveSection W b α v) =
      projModelSectionOfPoint (W.map φ) (basisPoint (localMarkBaseChange W b α φ) v) := by
  let V := W.map φ
  let a := localMarkBaseChange W b α φ
  let x := markedWeilKernelSection W b α v
  let y := markedWeilKernelSection V (after φ b) a v
  let G := localWeierstrassBaseChange W b φ
  have hy : y = EllipticCurveGeom.pointsPullback G.isPullback G.zero_total x := by
    change (gammaEquiv _ ((gamma (Spec (.of K)) N).map G.op α)).val (.ofAdd v) = _
    rw [gammaEquiv_map, MonoidHom.comp_apply]
  have hyc : y.left ≫ W.projModelBaseChange φ = Spec.map (CommRingCat.ofHom φ) ≫ x.left := by
    have H := EllipticCurveGeom.pointsPullback_left_comp G.isPullback G.zero_total x
    rw [← hy] at H
    simpa [G, localWeierstrassBaseChange, WeierstrassCurve.toEllipticCurveGeomIso,
      WeierstrassCurve.toEllipticCurveGeom] using H
  have hleft : (projModelSectionOfPoint V (basisPoint a v)).left = y.left := by
    let e := V.toEllipticCurveGeomPointsMulEquiv
    have he := V.toEllipticCurveGeomPointsMulEquiv_symm_apply_left (e y)
    rw [show V.toEllipticCurveGeomPointsMulEquiv.symm (e y) = y from e.symm_apply_apply y] at he
    change (V.projModelPointsMulEquiv.symm (e y)).left = _
    rw [projModelPointsMulEquiv_symm_apply_left]
    simpa [V, WeierstrassCurve.toEllipticCurveGeomIso, WeierstrassCurve.toEllipticCurveGeom] using he.symm
  apply Over.OverMorphism.ext
  apply (W.isPullback_projModelBaseChange φ).hom_ext
  · rw [projModelSectionBaseChange_comp, hleft, hyc]
    change Spec.map (CommRingCat.ofHom φ) ≫ (x ≫ W.toEllipticCurveGeomOverIso.hom).left =
      Spec.map (CommRingCat.ofHom φ) ≫ x.left
    simp [WeierstrassCurve.toEllipticCurveGeomIso, WeierstrassCurve.toEllipticCurveGeom]
  · exact (Over.w _).trans (Over.w _).symm

private theorem marked_divisor_on_fibre {R F K : Type} [CommRing R] [Field F] [Field K]
    (W : WeierstrassCurve R) [W.IsElliptic] (b : Spec (.of R) ⟶ Spec (.of K))
    {N : ℕ} [NeZero N] (α : Mark W b N) (β : Mark W b (N * N))
    (r : ZMod (N * N) × ZMod (N * N)) (φ : R →+* F) (hn : (N : F) ≠ 0) :
    let I := W.toEllipticCurveGeom.pointsDivisor (markedWeilTranslateSection W b α β r)
    let J := W.toEllipticCurveGeom.pointsDivisor (markedWeilKernelSection W b α)
    ∃ (hI : (I.comap (W.projModelBaseChange φ)).IsEffectiveCartier)
      (hJ : (J.comap (W.projModelBaseChange φ)).IsEffectiveCartier),
      projModelCartierToAffineDivisor (W.map φ) (hI.toCartierDivisor - hJ.toCartierDivisor) =
        splitWeilDivisor (W.map φ) (n := (N : ℤ)) (by exact_mod_cast hn)
          (basisPoint (localMarkBaseChange W b β φ) r) := by
  dsimp only
  let V := W.map φ
  let a := localMarkBaseChange W b α φ
  let c := localMarkBaseChange W b β φ
  let hA := (V.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor
    (markedWeilTranslateSection V (after φ b) a c r)).isEffectiveCartier
  let hB := (V.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor
    (markedWeilKernelSection V (after φ b) a)).isEffectiveCartier
  let I : W.projModel.IdealSheafData :=
    W.toEllipticCurveGeom.pointsDivisor (markedWeilTranslateSection W b α β r)
  let J : W.projModel.IdealSheafData :=
    W.toEllipticCurveGeom.pointsDivisor (markedWeilKernelSection W b α)
  let g := W.projModelBaseChange φ
  obtain ⟨eqJ, eqI⟩ := markedWeilSectionIdeals_comap W b α β r φ
  let hIg : (I.comap g).IsEffectiveCartier := eqI.symm ▸ hA
  let hJg : (J.comap g).IsEffectiveCartier := eqJ.symm ▸ hB
  have hCI : hIg.toCartierDivisor = hA.toCartierDivisor :=
    (hIg.toCartierDivisor_eq_iff hA).mpr eqI
  have hCJ : hJg.toCartierDivisor = hB.toCartierDivisor :=
    (hJg.toCartierDivisor_eq_iff hB).mpr eqJ
  exact ⟨hIg, hJg, (congrArg (projModelCartierToAffineDivisor V)
    (congrArg₂ (· - ·) hCI hCJ)).trans
      (projModelCartierToAffineDivisor_markedWeil_ideals V (after φ b) a c r hn)⟩

private theorem marked_torsion_surjectivity {F K L : Type} [Field F] [Field K]
    [Field L] [IsSepClosed L] (V : WeierstrassCurve F) [V.IsElliptic]
    (b : Spec (.of F) ⟶ Spec (.of K)) {N : ℕ} [NeZero N] (α : Mark V b N)
    (hn : (N : F) ≠ 0) (φ : F →+* L)
    (A : (V.map φ).toAffine.Point) (hA : (N : ℤ) • A = 0) :
    ∃ B : V.toAffine.Point, (N : ℤ) • B = 0 ∧ Point.mapAlong φ φ.injective B = A := by
  apply splitTorsion_surjective_of_natCard V φ (show ((N : ℤ) : F) ≠ 0 by exact_mod_cast hn) _ A hA
  let e : (AddSubgroup.torsionBy V.toAffine.Point (N : ℤ)) ≃
      {S : V.toAffine.Point // (N : ℤ) • S = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ Submodule.mem_torsionBy_iff ..
  rw [← Nat.card_congr e, Int.natAbs_natCast]
  exact card_torsion_of_fullMarking N V b α hn

variable {R K F L k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field L] [IsSepClosed L]
    [Field k] [IsSepClosed k]

/-- On a trait carrying both marked lattices, the geometric Weil value specializes
when the chosen square-level point divides the second marked vector on both fibres. -/
theorem weilPairing_specializes_of_markedSplitTrait
    (W : WeierstrassCurve R) [W.IsElliptic] (b : Spec (.of R) ⟶ Spec (.of K))
    (j : F →+* L) (s : ResidueField R →+* k) {N : ℕ} [NeZero N]
    (α : Mark W b N) (β : Mark W b (N * N)) (r : ZMod (N * N) × ZMod (N * N))
    (hn : (N : F) ≠ 0) (hn' : (N : ResidueField R) ≠ 0) (hL : (N : L) ≠ 0) (hk : (N : k) ≠ 0)
    (ζ : rootsOfUnity N R) :
    let f := algebraMap R F
    let q := residue R
    let αG := localMarkBaseChange W b α f
    let αS := localMarkBaseChange W b α q
    (N : ℤ) • basisPoint (localMarkBaseChange W b β f) r = basisPoint αG (0, 1) →
    (N : ℤ) • basisPoint (localMarkBaseChange W b β q) r = basisPoint αS (0, 1) →
    rootValue N (W.map f) j hL
        (markedTorsion (W.map f) (after f b) αG hn (1, 0))
        (markedTorsion (W.map f) (after f b) αG hn (0, 1)) =
      Additive.ofMul (restrictRootsOfUnity (j.comp f) N ζ) →
    rootValue N (W.map q) s hk
        (markedTorsion (W.map q) (after q b) αS hn' (1, 0))
        (markedTorsion (W.map q) (after q b) αS hn' (0, 1)) =
      Additive.ofMul (restrictRootsOfUnity (s.comp q) N ζ) := by
  dsimp only
  intro hD hD' hζ
  let f := algebraMap R F
  let q := residue R
  let V := W.map f
  let U := W.map q
  let αG := localMarkBaseChange W b α f
  let αS := localMarkBaseChange W b α q
  let P := markedTorsion V (after f b) αG hn (1, 0)
  let Q := markedTorsion V (after f b) αG hn (0, 1)
  let P' := markedTorsion U (after q b) αS hn' (1, 0)
  let Q' := markedTorsion U (after q b) αS hn' (0, 1)
  let D := basisPoint (localMarkBaseChange W b β f) r
  let D' := basisPoint (localMarkBaseChange W b β q) r
  let x := markedWeilTranslateSection W b α β r
  let y := markedWeilKernelSection W b α
  let I := W.toEllipticCurveGeom.pointsDivisor x
  let J := W.toEllipticCurveGeom.pointsDivisor y
  let hI := (W.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor x).isEffectiveCartier
  let hJ := (W.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor y).isEffectiveCartier
  obtain ⟨hIg, hJg, hG⟩ := marked_divisor_on_fibre W b α β r f hn
  obtain ⟨hIs, hJs, hC⟩ := marked_divisor_on_fibre W b α β r q hn'
  refine weilPairing_specializes_of_splitTrait W F j s N
    (by exact_mod_cast hn) (by exact_mod_cast hn') hL hk
    (markedProjectiveSection W b α (1, 0)) P Q P' Q' ?_ ?_ D D' ?_ ?_
    (marked_torsion_surjectivity V (after f b) αG hn j)
    (marked_torsion_surjectivity U (after q b) αS hn' s)
    I J hI hJ hIg hJg hIs hJs hG hC ζ hζ
  · rw [show (P : V.toAffine.Point) = basisPoint αG (1, 0) from markedTorsion_coe ..]
    exact markedProjectiveSection_baseChange W b α (1, 0) f
  · rw [show (P' : U.toAffine.Point) = basisPoint αS (1, 0) from markedTorsion_coe ..]
    exact markedProjectiveSection_baseChange W b α (1, 0) q
  · rw [show (Q : V.toAffine.Point) = basisPoint αG (0, 1) from markedTorsion_coe ..]
    exact hD
  · rw [show (Q' : U.toAffine.Point) = basisPoint αS (0, 1) from markedTorsion_coe ..]
    exact hD'

/-- The actual marked Weil value on the geometric generic fibre specializes
to the corresponding marked value on the geometric closed fibre. -/
theorem markedFieldWeilValue_specializes_of_markedSplitTrait
    (W : WeierstrassCurve R) [W.IsElliptic] (b : Spec (.of R) ⟶ Spec (.of K))
    (j : F →+* L) (s : ResidueField R →+* k) {N : ℕ} [NeZero N]
    (α : Mark W b N) (β : Mark W b (N * N)) (r : ZMod (N * N) × ZMod (N * N))
    (hn : (N : F) ≠ 0) (hn' : (N : ResidueField R) ≠ 0) (hL : (N : L) ≠ 0) (hk : (N : k) ≠ 0)
    (ζ : rootsOfUnity N R) :
    let f := algebraMap R F
    let q := residue R
    let αG := localMarkBaseChange W b α f
    let αS := localMarkBaseChange W b α q
    (N : ℤ) • basisPoint (localMarkBaseChange W b β f) r = basisPoint αG (0, 1) →
    (N : ℤ) • basisPoint (localMarkBaseChange W b β q) r = basisPoint αS (0, 1) →
    markedFieldWeilValue ((W.map f).map j) (after j (after f b)) hL
        (localMarkBaseChange (W.map f) (after f b) αG j) =
      Additive.ofMul (restrictRootsOfUnity (j.comp f) N ζ) →
    markedFieldWeilValue ((W.map q).map s) (after s (after q b)) hk
        (localMarkBaseChange (W.map q) (after q b) αS s) =
      Additive.ofMul (restrictRootsOfUnity (s.comp q) N ζ) := by
  dsimp only
  intro hD hD' hζ
  rw [markedFieldWeilValue_localMarkBaseChange_basis _ _ _ j hn hL] at hζ
  rw [markedFieldWeilValue_localMarkBaseChange_basis _ _ _ s hn' hk]
  exact weilPairing_specializes_of_markedSplitTrait W b j s α β r hn hn' hL hk ζ hD hD' hζ

#print axioms markedFieldWeilValue_specializes_of_markedSplitTrait

#print axioms weilPairing_specializes_of_markedSplitTrait

end
end IgusaPrescribedPairing
