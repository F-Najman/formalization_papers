import TatePuncturedModularCover

/-!
# Sign descent for the punctured Tate level cover
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (E : EllObj (levelInvertBase N))

private abbrev U := E.curve.torsionPointHom N
private abbrev Z := naiveLevelCover N E

private def negatedTorsionPoints : Multiplicative (ZMod N) →*
    (Z N E ⟶ Over.mk E.curve.structureMap) where
  toFun a := naiveLocusι (U N E) ≫ U N E a⁻¹
  map_one' := by rw [inv_one, map_one, comp_one]
  map_mul' a b := by rw [mul_inv_rev, mul_comm b⁻¹ a⁻¹, map_mul, comp_mul]

private def negatedTorsionMap : Z N E ⟶ (E.curve.torsion N).X :=
  (E.curve.existsUnique_comp_torsionPointHom N (negatedTorsionPoints N E)).exists.choose

private theorem negatedTorsionMap_eval (a : Multiplicative (ZMod N)) :
    negatedTorsionMap N E ≫ U N E a = naiveLocusι (U N E) ≫ U N E a⁻¹ :=
  (E.curve.existsUnique_comp_torsionPointHom N _).exists.choose_spec a

private theorem negatedTorsionMap_range :
    Set.range (negatedTorsionMap N E).left ⊆ naiveLocus (U N E) := by
  rw [range_left_subset_naiveLocus_iff]
  intro a ha z
  rw [negatedTorsionMap_eval, Over.comp_left, Scheme.Hom.comp_apply]
  have h : (naiveLocusι (U N E)).left z ∈ naiveLocus (U N E) := by
    rw [← coe_naiveLocusOpens, ← Scheme.Opens.range_ι, ← naiveLocusι_left]
    exact ⟨z, rfl⟩
  exact h a⁻¹ (by simpa using ha)

/-- The sign involution on the scheme of exact-order markings. -/
def naiveLevelSign : Z N E ⟶ Z N E :=
  Over.homMk (IsOpenImmersion.lift (naiveLocusOpens (U N E)).ι (negatedTorsionMap N E).left
    (by rw [Scheme.Opens.range_ι, coe_naiveLocusOpens]; exact negatedTorsionMap_range N E)) (by simp)

private theorem naiveLevelSign_ι :
    naiveLevelSign N E ≫ naiveLocusι (U N E) = negatedTorsionMap N E := by
  ext1
  simp [naiveLevelSign]

theorem naiveLevelSign_eval (a : Multiplicative (ZMod N)) :
    naiveLevelSign N E ≫ naiveLocusι (U N E) ≫ U N E a =
      naiveLocusι (U N E) ≫ U N E a⁻¹ := by
  rw [← Category.assoc, naiveLevelSign_ι, negatedTorsionMap_eval]

@[simp]
theorem naiveLevelSign_sq : naiveLevelSign N E ≫ naiveLevelSign N E = 𝟙 (Z N E) := by
  apply (cancel_mono (naiveLocusι (U N E))).mp
  apply E.curve.torsion_hom_ext
  rw [← torsionPointHom_ofAdd_one (N := N) (E := E.curve)]
  rw [Category.assoc, Category.assoc, naiveLevelSign_eval, naiveLevelSign_eval, inv_inv]
  simp

private def negationHom {B : Scheme} (X : EllObj B) : X ⟶ X where
  base := 𝟙 _
  base_structureMap := Category.id_comp _
  total := X.curve.neg
  isPullback := IsPullback.of_horiz_isIso ⟨by simp⟩
  zero_total := by simp

private theorem naiveLevelSign_tautological (E : EllObj (levelInvertBase N)) :
    let P := E.naiveExactOrderPoint N
    let g := E.baseChangeFunctor.map (naiveLevelSign N E)
    pointsPullback g.isPullback g.zero_total P = P⁻¹ := by
  let Q := E.baseChangeFunctor.obj (Z N E)
  let g := E.baseChangeFunctor.map (naiveLevelSign N E)
  let b := E.baseChangeFunctorHom (Z N E)
  let P := E.naiveExactOrderPoint N
  change pointsPullback g.isPullback g.zero_total P = P⁻¹
  symm
  apply (eq_pointsPullback_iff g.isPullback g.zero_total).mpr
  apply b.isPullback.hom_ext
  · have hb : g.total ≫ b.total = b.total :=
      congrArg EllObj.Hom.total (E.baseChangeFunctor_map_baseChangeFunctorHom (naiveLevelSign N E))
    have hP : P.left ≫ b.total = (naiveLocusι (U N E) ≫ U N E (.ofAdd 1)).left := by
      rw [torsionPointHom_ofAdd_one, Over.comp_left, naiveLocusι_left]
      exact E.naiveExactOrderPoint_left_comp_total N
    have hσ : (naiveLevelSign N E).left ≫ (naiveLocusι (U N E) ≫ U N E (.ofAdd 1)).left =
        (naiveLocusι (U N E) ≫ U N E (.ofAdd 1)).left ≫ E.curve.neg := by
      simpa only [map_inv, Over.comp_left, hom_inv_left, Category.assoc] using
        congrArg (fun f => f.left) (naiveLevelSign_eval N E (.ofAdd 1))
    calc
      (P⁻¹).left ≫ g.total ≫ b.total = (P⁻¹).left ≫ b.total := by rw [hb]
      _ = (P.left ≫ b.total) ≫ E.curve.neg := by rw [hom_inv_left, Category.assoc, b.neg_total, Category.assoc]
      _ = g.base ≫ (P.left ≫ b.total) := by rw [hP]; exact hσ.symm
      _ = (g.base ≫ P.left) ≫ b.total := (Category.assoc _ _ _).symm
  · have hp : P.left ≫ Q.curve.structureMap = 𝟙 Q.base := Over.w P
    have hip : (P⁻¹).left ≫ Q.curve.structureMap = 𝟙 Q.base := Over.w (P⁻¹)
    rw [Category.assoc, Category.assoc, g.total_structureMap, ← Category.assoc, hip]
    exact (Category.id_comp g.base).trans ((congrArg (g.base ≫ ·) hp).trans
      (Category.comp_id g.base)).symm

private theorem negationHom_pullback_inv {B : Scheme} (X : EllObj B)
    (P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) :
    pointsPullback (negationHom X).isPullback (negationHom X).zero_total P⁻¹ = P := by
  symm
  apply (eq_pointsPullback_iff _ _).mpr
  change P.left ≫ X.curve.neg = 𝟙 _ ≫ (P⁻¹).left
  rw [Category.id_comp, hom_inv_left]

private theorem pointsPullback_ell_comp {B : Scheme} {X Y Z : EllObj B} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap) :
    pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total P =
      pointsPullback f.isPullback f.zero_total (pointsPullback g.isPullback g.zero_total P) :=
  pointsPullback_comp g.isPullback g.zero_total f.isPullback f.zero_total P

set_option backward.isDefEq.respectTransparency false in
/-- The actual modular classifying map identifies the two signs on the entire scheme of
exact-order markings, including on nonreduced test schemes. -/
theorem naiveLevelSign_comp_naiveLevelCoverToModularPullback (hN : 4 ≤ N) :
    (naiveLevelSign N E).left ≫ naiveLevelCoverToModularPullback N E hN =
      naiveLevelCoverToModularPullback N E hN := by
  let T := Z N E
  let Q := E.baseChangeFunctor.obj T
  let P := E.naiveExactOrderPoint N
  let g := E.baseChangeFunctor.map (naiveLevelSign N E)
  let d := negationHom Q
  let Y := levelFamily N (levelInvertBase N)
  have hP : Q.curve.IsOfNaiveExactOrder P N := E.isOfNaiveExactOrder_naiveExactOrderPoint N
  let c : Q ⟶ Y := (EllObj.existsUnique_hom_yOne hN hP).exists.choose
  let y := EllObj.yOneι (levelInvertBase N) N
  have hc : pointsPullback (c ≫ y).isPullback (c ≫ y).zero_total
      (EllObj.universalTatePoint (levelInvertBase N)) = P :=
    (EllObj.existsUnique_hom_yOne hN hP).exists.choose_spec
  have hdgc : pointsPullback (((d ≫ g) ≫ c) ≫ y).isPullback (((d ≫ g) ≫ c) ≫ y).zero_total
      (EllObj.universalTatePoint (levelInvertBase N)) = P := by
    rw [Category.assoc, Category.assoc]
    rw [pointsPullback_ell_comp, pointsPullback_ell_comp, hc]
    rw [naiveLevelSign_tautological]
    exact negationHom_pullback_inv Q P
  have h := (EllObj.existsUnique_hom_yOne hN hP).unique hdgc hc
  have hb : g.base ≫ c.base = c.base := by
    have hbase := congrArg EllObj.Hom.base h
    change ((𝟙 _ ≫ g.base) ≫ c.base) = c.base at hbase
    simpa only [Category.id_comp] using hbase
  have hf : naiveLevelCoverToModularPullback N E hN ≫ pullback.fst _ _ = c.base := by
    unfold naiveLevelCoverToModularPullback
    exact pullback.lift_fst _ _ _
  have hs : naiveLevelCoverToModularPullback N E hN ≫ pullback.snd _ _ = T.hom := by
    unfold naiveLevelCoverToModularPullback
    exact pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, hf]
    exact hb
  · rw [Category.assoc, hs]
    exact Over.w (naiveLevelSign N E)

/-- The sign involution on the exact-order scheme has no fixed field-valued point. -/
theorem naiveLevelSign_no_fixedPoint (hN : 4 ≤ N) {F : Type} [Field F]
    (a : Spec (.of F) ⟶ (Z N E).left) : a ≫ (naiveLevelSign N E).left ≠ a := by
  intro ha
  let T := Over.mk (a ≫ (Z N E).hom)
  let b : T ⟶ Z N E := Over.homMk a
  have hb : b ≫ naiveLevelSign N E = b := by
    ext1
    exact ha
  let v := U N E
  let i := naiveLocusι v
  let P := b ≫ i ≫ v (.ofAdd 1)
  have hP : P = P⁻¹ := by
    calc
      P = b ≫ (naiveLevelSign N E ≫ i ≫ v (.ofAdd 1)) := by
        rw [← Category.assoc, hb]
      _ = P⁻¹ := by
        rw [naiveLevelSign_eval, map_inv, GrpObj.comp_inv, GrpObj.comp_inv]
  have h2 : (Multiplicative.ofAdd (2 : ZMod N)) ≠ 1 := by
    intro h
    have hz : (2 : ZMod N) = 0 := congrArg Multiplicative.toAdd h
    have hd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp hz
    exact (by omega : ¬N ≤ 2) (Nat.le_of_dvd (by decide) hd)
  have hPow : (Multiplicative.ofAdd (1 : ZMod N)) ^ 2 = .ofAdd 2 := by
    apply Multiplicative.toAdd.injective
    change 2 • (1 : ZMod N) = 2
    simp
  have hP2 : P ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (P * ·) hP).trans (mul_inv_cancel P)
  have he : (b ≫ i) ≫ v (.ofAdd 2) = 1 := by
    rw [← hPow, map_pow, comp_pow, Category.assoc]
    exact hP2
  let x : Spec (.of F) := ⟨⊥, inferInstance⟩
  have hx : i.left (a x) ∈ naiveLocus v := by
    rw [← coe_naiveLocusOpens, ← Scheme.Opens.range_ι, ← naiveLocusι_left]
    exact ⟨a x, rfl⟩
  apply hx _ h2
  have hi : (E.curve.torsion N).X.hom (i.left (a x)) = T.hom x := by
    exact congrArg (fun f : Spec (.of F) ⟶ E.base ↦ f x) (Over.w (b ≫ i))
  rw [hi]
  have h := congrArg (fun f => f.left x) he
  simp only [Over.comp_left, Scheme.Hom.comp_apply, hom_one_left] at h
  have hb' : b.left x = a x := rfl
  rwa [hb'] at h

#print axioms naiveLevelSign
#print axioms naiveLevelSign_eval
#print axioms naiveLevelSign_sq
#print axioms naiveLevelSign_no_fixedPoint
#print axioms naiveLevelSign_comp_naiveLevelCoverToModularPullback

end
end NajmanSupersingular.YOneModel
