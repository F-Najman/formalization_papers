import TateCuspSignAtTwo
import TatePuncturedSchemeSignQuotient

/-!
# The modular pullback over strictly henselian test rings at three
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom ModuliProblem

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (E : EllObj (levelInvertBase N))

private abbrev cover := naiveLevelCover N E
private abbrev torsionPoint := E.curve.torsionPointHom N
private abbrev Y := levelFamily N (levelInvertBase N)

private def markingSection {S : Over E.base} (a : S ⟶ cover N E) :
    𝟙_ (Over (E.baseChangeFunctor.obj S).base) ⟶
      Over.mk (E.baseChangeFunctor.obj S).curve.structureMap :=
  naiveLocusHom (torsionPoint N E) a (.ofAdd 1)

private theorem markingSection_surj {S : Over E.base}
    (P : 𝟙_ (Over (E.baseChangeFunctor.obj S).base) ⟶
      Over.mk (E.baseChangeFunctor.obj S).curve.structureMap)
    (hP : (E.baseChangeFunctor.obj S).curve.IsOfNaiveExactOrder P N) :
    ∃ a : S ⟶ cover N E, markingSection N E a = P := by
  let H := E.baseChangeFunctor.obj S
  let φ := (zmodMonoidHomEquiv N _).symm ⟨P, hP.pow_eq_one⟩
  have hφ : φ (.ofAdd 1) = P := zmodMonoidHomEquiv_symm_apply_ofAdd_one _
  have hφ' : H.curve.IsFiberwiseInjective φ :=
    isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (hφ.symm ▸ hP)
  let α := (naiveLevelEquiv H).symm ⟨φ, hφ'⟩
  let e := naiveLocusEquiv (X := E) (torsionPoint N E)
    (fun _ psi ↦ E.curve.existsUnique_comp_torsionPointHom N psi) S
  obtain ⟨a, ha⟩ := e.surjective α
  refine ⟨a, ?_⟩
  change naiveLocusHom (torsionPoint N E) a (.ofAdd 1) = P
  have h := congrArg (fun x ↦ (naiveLevelEquiv H x).val (.ofAdd 1)) ha
  rwa [naiveLevelEquiv_naiveLocusEquiv, Equiv.apply_symm_apply, hφ] at h

private theorem markingSection_inj {S : Over E.base} :
    Function.Injective (markingSection N E (S := S)) := by
  intro a b h
  have h' := congrArg (E.baseChangePointsEquiv S) h
  simp only [markingSection, baseChangePointsEquiv_naiveLocusHom, ← Category.assoc,
    torsionPointHom_ofAdd_one] at h'
  exact (cancel_mono (naiveLocusι (torsionPoint N E))).mp (E.curve.torsion_hom_ext h')

private theorem markingSection_comp {S T : Over E.base}
    (a : S ⟶ T) (b : T ⟶ cover N E) :
    let g := E.baseChangeFunctor.map a
    markingSection N E (a ≫ b) =
      pointsPullback g.isPullback g.zero_total (markingSection N E b) := by
  apply (E.baseChangePointsEquiv S).injective
  rw [EllObj.baseChangePointsEquiv_pointsPullback]
  simp only [markingSection, baseChangePointsEquiv_naiveLocusHom, Category.assoc]

private theorem markingSection_sign {S : Over E.base} (a : S ⟶ cover N E) :
    markingSection N E (a ≫ naiveLevelSign N E) = (markingSection N E a)⁻¹ := by
  apply (E.baseChangePointsEquiv S).injective
  rw [map_inv]
  simp only [markingSection, baseChangePointsEquiv_naiveLocusHom, Category.assoc,
    naiveLevelSign_eval, map_inv, GrpObj.comp_inv]

private theorem pullbackPoint_comp {B : Scheme} {X Y Z : EllObj B} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap) :
    pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total P =
      pointsPullback f.isPullback f.zero_total (pointsPullback g.isPullback g.zero_total P) :=
  pointsPullback_comp g.isPullback g.zero_total f.isPullback f.zero_total P

private def universalCoverMarking (hN : 4 ≤ N) : E.baseChangeFunctor.obj (cover N E) ⟶ Y N :=
  (EllObj.existsUnique_hom_yOne hN (E.isOfNaiveExactOrder_naiveExactOrderPoint N)).exists.choose

private theorem classifyCoverMarking {S : Over E.base} (a : S ⟶ cover N E) (hN : 4 ≤ N) :
    let g := E.baseChangeFunctor.map a ≫ universalCoverMarking N E hN
    pointsPullback g.isPullback g.zero_total EllObj.yOnePoint = markingSection N E a := by
  let c := universalCoverMarking N E hN
  have hc := (EllObj.existsUnique_hom_yOne hN (E.isOfNaiveExactOrder_naiveExactOrderPoint N)).exists.choose_spec
  change pointsPullback (c ≫ EllObj.yOneι _ _).isPullback (c ≫ EllObj.yOneι _ _).zero_total
    (EllObj.universalTatePoint _) = _ at hc
  rw [pullbackPoint_comp] at hc
  change pointsPullback c.isPullback c.zero_total EllObj.yOnePoint =
    markingSection N E (𝟙 (cover N E)) at hc
  let g := E.baseChangeFunctor.map a ≫ c
  change pointsPullback g.isPullback g.zero_total EllObj.yOnePoint = markingSection N E a
  dsimp only [g]
  rw [pullbackPoint_comp, hc, ← markingSection_comp, Category.comp_id]

private theorem classifying_base {S : Over E.base} (a : S ⟶ cover N E) (hN : 4 ≤ N) :
    (E.baseChangeFunctor.map a ≫ universalCoverMarking N E hN).base =
      a.left ≫ naiveLevelCoverToModularPullback N E hN ≫ pullback.fst _ _ := by
  have h : naiveLevelCoverToModularPullback N E hN ≫ pullback.fst _ _ =
      (universalCoverMarking N E hN).base := by
    unfold naiveLevelCoverToModularPullback
    exact pullback.lift_fst _ _ _
  rw [h]
  rfl

private theorem classifying_snd (hN : 4 ≤ N) :
    naiveLevelCoverToModularPullback N E hN ≫ pullback.snd _ _ = (cover N E).hom := by
  unfold naiveLevelCoverToModularPullback
  exact pullback.lift_snd _ _ _

private theorem yOne_arrow_unique {X : EllObj (levelInvertBase N)}
    {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap} (hN : 4 ≤ N)
    (hP : X.curve.IsOfNaiveExactOrder P N) (c d : X ⟶ Y N)
    (hc : pointsPullback c.isPullback c.zero_total EllObj.yOnePoint = P)
    (hd : pointsPullback d.isPullback d.zero_total EllObj.yOnePoint = P) : c = d := by
  apply (EllObj.existsUnique_hom_yOne hN hP).unique
  · rw [pullbackPoint_comp]
    exact hc
  · rw [pullbackPoint_comp]
    exact hd

set_option backward.isDefEq.respectTransparency false in
/-- A point of the modular j-pullback on a strictly Henselian local test with
nonexceptional j lifts to a marking of the given elliptic family. -/
theorem modularPullback_strictHenselian_lifts_to_marking_of_nonexceptional_j (hN : 4 ≤ N)
    {R : Type} [CommRing R] [IsStrictlyHenselianLocalRing R]
    (f : Spec (.of R) ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E))
    (h0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((f ≫ pullback.snd _ _).appTop E.curve.j)))
    (h1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((f ≫ pullback.snd _ _).appTop E.curve.j) - 1728)) :
    ∃ a : Spec (.of R) ⟶ (cover N E).left,
      a ≫ naiveLevelCoverToModularPullback N E hN = f := by
  let a := f ≫ pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let u := f ≫ pullback.fst (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let T := Over.mk a
  let X := E.baseChangeFunctor.obj T
  let V := (Y N).baseChangeFunctor.obj (Over.mk u)
  let k := E.baseChangeFunctorHom T
  let b := (Y N).baseChangeFunctorHom (Over.mk u)
  have hu : u ≫ primeToLevelModularJMap N = a ≫ ellipticFamilyJMap N E := by
    simp only [u, a, Category.assoc, pullback.condition]
  obtain ⟨hb, hj⟩ := (ellipticFamilyJMap_pullback_iff N E u a).mp hu
  have hkJ := appTop_j_of_isPullback k.isPullback k.zero_total
  have hbJ := appTop_j_of_isPullback b.isPullback b.zero_total
  change a.appTop E.curve.j = X.curve.j at hkJ
  change u.appTop (Y N).curve.j = V.curve.j at hbJ
  have hJV : V.curve.j = X.curve.j := hbJ.symm.trans (hj.trans hkJ)
  have hV0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom V.curve.j) := by
    rw [hJV, ← hkJ]
    exact h0
  have hV1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom V.curve.j - 1728) := by
    rw [hJV, ← hkJ]
    exact h1728
  obtain ⟨e, ho, hz⟩ := exists_pointedEllipticIso_of_j_eq V.curve X.curve
    hJV hV0 hV1728
  let i : X ⟶ V :=
    { base := 𝟙 _
      base_structureMap := by
        change (𝟙 (Spec (.of R))) ≫ (u ≫ levelStructure N (levelInvertBase N)) = a ≫ E.structureMap
        exact (Category.id_comp _).trans hb
      total := e.hom
      isPullback := IsPullback.of_horiz_isIso ⟨by simpa using ho⟩
      zero_total := by simpa using hz }
  let g := i ≫ b
  let P := pointsPullback g.isPullback g.zero_total EllObj.yOnePoint
  have hP : X.curve.IsOfNaiveExactOrder P N :=
    EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback g.isPullback g.zero_total
  obtain ⟨m, hm⟩ := markingSection_surj N E P hP
  have hm' := classifyCoverMarking N E m hN
  let c := E.baseChangeFunctor.map m ≫ universalCoverMarking N E hN
  have hc : pointsPullback c.isPullback c.zero_total EllObj.yOnePoint = P := hm'.trans hm
  have heq : c = g := yOne_arrow_unique N hN hP c g hc rfl
  have hg : g.base = u := by
    change 𝟙 _ ≫ u = u
    exact Category.id_comp _
  refine ⟨m.left, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, ← classifying_base N E m hN]
    exact (congrArg EllObj.Hom.base heq).trans hg
  · rw [Category.assoc, classifying_snd]
    exact Over.w m

/-- The nonexceptional marking lift over a local test with two invertible. -/
theorem modularPullback_strictHenselian_lifts_to_marking_of_two_isUnit (hN : 4 ≤ N)
    {R : Type} [CommRing R] [IsStrictlyHenselianLocalRing R]
    (_h2 : IsUnit (2 : R))
    (f : Spec (.of R) ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E))
    (h0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((f ≫ pullback.snd _ _).appTop E.curve.j)))
    (h1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((f ≫ pullback.snd _ _).appTop E.curve.j) - 1728)) :
    ∃ a : Spec (.of R) ⟶ (cover N E).left,
      a ≫ naiveLevelCoverToModularPullback N E hN = f := by
  exact modularPullback_strictHenselian_lifts_to_marking_of_nonexceptional_j N E hN f h0 h1728

set_option backward.isDefEq.respectTransparency false in
/-- On a local test ring with nonexceptional j, two markings with the same modular image
differ by sign. The comparison allows nilpotents in the test ring. -/
theorem modularPullback_markings_eq_or_sign_of_nonexceptional_j (hN : 4 ≤ N)
    {R : Type} [CommRing R] [IsLocalRing R]
    (a b : Spec (.of R) ⟶ (cover N E).left)
    (h0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((a ≫ (cover N E).hom).appTop E.curve.j)))
    (h1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((a ≫ (cover N E).hom).appTop E.curve.j) - 1728))
    (h : a ≫ naiveLevelCoverToModularPullback N E hN =
      b ≫ naiveLevelCoverToModularPullback N E hN) :
    a = b ∨ b = a ≫ (naiveLevelSign N E).left := by
  have hbase : a ≫ (cover N E).hom = b ≫ (cover N E).hom := by
    have he := congrArg (· ≫ pullback.snd _ _) h
    simpa only [Category.assoc, classifying_snd] using he
  let T := Over.mk (a ≫ (cover N E).hom)
  let a' : T ⟶ cover N E := Over.homMk a
  let b' : T ⟶ cover N E := Over.homMk b hbase.symm
  let X := E.baseChangeFunctor.obj T
  let ca := E.baseChangeFunctor.map a' ≫ universalCoverMarking N E hN
  let cb := E.baseChangeFunctor.map b' ≫ universalCoverMarking N E hN
  have hcbase : ca.base = cb.base := by
    rw [classifying_base, classifying_base]
    change a ≫ naiveLevelCoverToModularPullback N E hN ≫ pullback.fst _ _ =
      b ≫ naiveLevelCoverToModularPullback N E hN ≫ pullback.fst _ _
    simpa only [Category.assoc] using congrArg (· ≫ pullback.fst _ _) h
  have hb : IsPullback cb.total X.curve.structureMap (Y N).curve.structureMap ca.base :=
    hcbase.symm ▸ cb.isPullback
  let e := ca.isPullback.isoIsPullback _ _ hb
  have heo : e.hom ≫ X.curve.structureMap = X.curve.structureMap :=
    ca.isPullback.isoIsPullback_hom_snd _ _ hb
  have het : e.hom ≫ cb.total = ca.total := ca.isPullback.isoIsPullback_hom_fst _ _ hb
  have hez : X.curve.zero ≫ e.hom = X.curve.zero := by
    apply cb.isPullback.hom_ext
    · simp only [Category.assoc, het, EllObj.Hom.zero_total, hcbase]
    · rw [Category.assoc, heo]
  let P := markingSection N E a'
  let Q := markingSection N E b'
  have hePQ : P.left ≫ e.hom = Q.left := by
    apply cb.isPullback.hom_ext
    · rw [Category.assoc, het]
      have hPa : P.left ≫ ca.total = ca.base ≫ EllObj.yOnePoint.left := by
        have hl : pointsPullback ca.isPullback ca.zero_total EllObj.yOnePoint = P :=
          classifyCoverMarking N E a' hN
        exact (congrArg (·.left ≫ ca.total) hl.symm).trans (pointsPullback_left_comp _ _ _)
      have hQb : Q.left ≫ cb.total = cb.base ≫ EllObj.yOnePoint.left := by
        have hl : pointsPullback cb.isPullback cb.zero_total EllObj.yOnePoint = Q :=
          classifyCoverMarking N E b' hN
        exact (congrArg (·.left ≫ cb.total) hl.symm).trans (pointsPullback_left_comp _ _ _)
      rw [hPa, hQb, hcbase]
    · rw [Category.assoc, heo]
      exact (Over.w P).trans (Over.w Q).symm
  have hj : X.curve.j = (a ≫ (cover N E).hom).appTop E.curve.j :=
    (appTop_j_of_isPullback (E.baseChangeFunctorHom T).isPullback
      (E.baseChangeFunctorHom T).zero_total).symm
  have hX0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom X.curve.j) := by rw [hj]; exact h0
  have hX1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom X.curve.j - 1728) := by rw [hj]; exact h1728
  rcases pointedElliptic_aut_eq_id_or_neg X.curve hX0 hX1728 e heo hez with hid | hn
  · left
    have heq : P = Q := by
      ext1
      have hh := hePQ
      rw [hid] at hh
      exact (Category.comp_id P.left).symm.trans hh
    exact congrArg Over.Hom.left (markingSection_inj N E heq)
  · right
    have heq : markingSection N E (a' ≫ naiveLevelSign N E) = Q := by
      rw [markingSection_sign]
      ext1
      simpa only [hom_inv_left, hn] using hePQ
    exact (congrArg Over.Hom.left (markingSection_inj N E heq)).symm

/-- The nonexceptional sign comparison over a local test with two invertible. -/
theorem modularPullback_markings_eq_or_sign_of_two_isUnit (hN : 4 ≤ N)
    {R : Type} [CommRing R] [IsLocalRing R] (_h2 : IsUnit (2 : R))
    (a b : Spec (.of R) ⟶ (cover N E).left)
    (h0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((a ≫ (cover N E).hom).appTop E.curve.j)))
    (h1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((a ≫ (cover N E).hom).appTop E.curve.j) - 1728))
    (h : a ≫ naiveLevelCoverToModularPullback N E hN =
      b ≫ naiveLevelCoverToModularPullback N E hN) :
    a = b ∨ b = a ≫ (naiveLevelSign N E).left := by
  exact modularPullback_markings_eq_or_sign_of_nonexceptional_j N E hN a b h0 h1728 h

theorem modularPullback_strictHenselian_lifts_to_marking (hN : 4 ≤ N)
    {R : Type} [CommRing R] [IsStrictlyHenselianLocalRing R]
    (h2 : IsUnit (2 : R)) (_h3 : IsLocalRing.residue R (3 : R) = 0)
    (f : Spec (.of R) ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E))
    (h0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((f ≫ pullback.snd _ _).appTop E.curve.j)))
    (h1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((f ≫ pullback.snd _ _).appTop E.curve.j) - 1728)) :
    ∃ a : Spec (.of R) ⟶ (cover N E).left,
      a ≫ naiveLevelCoverToModularPullback N E hN = f :=
  modularPullback_strictHenselian_lifts_to_marking_of_two_isUnit N E hN h2 f h0 h1728

theorem modularPullback_markings_eq_or_sign_at_three (hN : 4 ≤ N)
    {R : Type} [CommRing R] [IsLocalRing R] (h2 : IsUnit (2 : R))
    (_h3 : IsLocalRing.residue R (3 : R) = 0)
    (a b : Spec (.of R) ⟶ (cover N E).left)
    (h0 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((a ≫ (cover N E).hom).appTop E.curve.j)))
    (h1728 : IsUnit ((Scheme.ΓSpecIso (.of R)).hom
      ((a ≫ (cover N E).hom).appTop E.curve.j) - 1728))
    (h : a ≫ naiveLevelCoverToModularPullback N E hN =
      b ≫ naiveLevelCoverToModularPullback N E hN) :
    a = b ∨ b = a ≫ (naiveLevelSign N E).left :=
  modularPullback_markings_eq_or_sign_of_two_isUnit N E hN h2 a b h0 h1728 h

#print axioms modularPullback_markings_eq_or_sign_of_two_isUnit
#print axioms modularPullback_strictHenselian_lifts_to_marking_of_two_isUnit
#print axioms modularPullback_markings_eq_or_sign_at_three
#print axioms modularPullback_strictHenselian_lifts_to_marking
#print axioms classifyCoverMarking

end
end NajmanSupersingular.YOneModel
