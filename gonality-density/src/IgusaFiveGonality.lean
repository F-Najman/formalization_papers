import IgusaFiveSections
import IgusaAllTameExactMass
import IgusaGonalityRemarks
import IgusaPrincipalSignQuotient
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-! # Rationality and Igusa gonality for actual full-level-five components -/

attribute [local instance] Classical.decEq

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open MonoidalCategory MonObj
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower IgusaTameAction IgusaTameComponents
open IgusaAuxiliaryCurve IgusaGonality

namespace IgusaLevelFive

noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K]

private abbrev F := RatFunc K
private abbrev baseMap : Spec (.of (F (K := K))) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (F (K := K))))

private def root (h5 : (5 : K) ≠ 0) : K :=
  letI : NeZero (5 : K) := ⟨h5⟩
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 5).choose

private theorem root_relation (h5 : (5 : K) ≠ 0) :
    root h5 ^ 4 + root h5 ^ 3 + root h5 ^ 2 + root h5 + 1 = 0 := by
  let : NeZero (5 : K) := ⟨h5⟩
  have hζ : IsPrimitiveRoot (root h5) 5 :=
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 5).choose_spec
  have h := hζ.geom_sum_eq_zero (by decide : 1 < 5)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  linear_combination h

variable (h5 : (5 : K) ≠ 0)

private abbrev W := equation (tateB (root h5))
private instance : (W h5).IsElliptic := secondElliptic _ (root_relation h5) h5

private abbrev model := EllObj.mk (Spec (.of (F (K := K)))) baseMap (W h5).toEllipticCurveGeom

private def fullMark : (ModuliProblem.gamma (Spec (.of K)) 5).obj (op (model h5)) := by
  let hm := exists_injective_mark (root h5) (root_relation h5) h5
  let φ := hm.choose
  have hφ := hm.choose_spec
  let e := (W h5).toEllipticCurveGeomPointsMulEquiv
  have hF : (5 : F (K := K)) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K (F (K := K)))).mpr h5
  exact (ModuliProblem.gammaEquiv (model h5)).symm
    ⟨e.symm.toMonoidHom.comp φ.toMultiplicative,
      ((model h5).curve.isDrinfeldBasis_iff_injective hF).mpr (e.symm.injective.comp hφ)⟩

private abbrev Y := fullLevelScheme K 5
private abbrev m : Y (K := K) ⟶ Spec (.of K) := (fullLevelSchemeOver K 5 h5 (by decide)).hom

private def u : Spec (.of (F (K := K))) ⟶ Y (K := K) := classifyFullLevel (fullMark h5)

abbrev rationalComponent := component K 5 h5 (by decide) (u h5 (closedPoint (F (K := K))))

private abbrev i : rationalComponent h5 ⟶ Y (K := K) :=
  componentInclusion K 5 h5 (by decide) (u h5 (closedPoint (F (K := K))))

private def rationalComponentPoint : Spec (.of (F (K := K))) ⟶ rationalComponent h5 :=
  IsOpenImmersion.lift (i h5) (u h5) (by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (closedPoint (F (K := K)))]
    exact ⟨⟨_,mem_connectedComponent⟩,rfl⟩)

private theorem rationalComponentPoint_fac : rationalComponentPoint h5 ≫ i h5 = u h5 :=
  IsOpenImmersion.lift_fac _ _ _

private theorem rationalComponentPoint_over : rationalComponentPoint h5 ≫ (i h5 ≫ m h5) = baseMap := by
  rw [← Category.assoc, rationalComponentPoint_fac]
  exact classifyFullLevel_comp_structure (K := K) (N := 5) h5 (by decide)
    (X := model h5) (fullMark h5)

instance rationalComponentOver : (rationalComponent h5).Over (Spec (.of K)) := ⟨i h5 ≫ m h5⟩

private theorem rationalComponentPoint_dominant : IsDominant (rationalComponentPoint h5) := by
  let q := i h5 ≫ m h5
  let _ : LocallyOfFiniteType q := (component_finiteType_quasiSeparated K 5 h5 (by decide) _).1
  let _ : SmoothOfRelativeDimension 1 q := component_smooth K 5 h5 (by decide) _
  have hd : topologicalKrullDim (rationalComponent h5) ≤ 1 := by
    exact_mod_cast (topologicalKrullDim_eq_of_smoothOfRelativeDimension q).le
  let U := universalFamily K 5 h5 (by decide)
  apply IgusaLevelFour.dominant_of_transcendental_section q hd (rationalComponentPoint h5)
    (rationalComponentPoint_over h5) ((i h5).appTop U.curve.j)
  obtain ⟨g,⟨hg,_⟩,_⟩ := existsUnique_universalFamily K 5 h5 (by decide) (X := model h5) (fullMark h5)
  have hj : (u h5).appTop U.curve.j = (W h5).toEllipticCurveGeom.j := by
    have H : g.base.appTop U.curve.j = (W h5).toEllipticCurveGeom.j :=
      EllipticCurveGeom.appTop_j_of_isPullback g.isPullback g.zero_total
    exact (congrArg (fun q : Spec (.of (F (K := K))) ⟶ Y (K := K) => q.appTop U.curve.j) hg).symm.trans H
  have hc := congrArg (fun f : Spec (.of (F (K := K))) ⟶ Y (K := K) => f.appTop U.curve.j)
    (rationalComponentPoint_fac h5)
  change (rationalComponentPoint h5).appTop ((i h5).appTop U.curve.j) = _ at hc
  rw [hc,hj,WeierstrassCurve.j_toEllipticCurveGeom]
  simpa only [Iso.inv_hom_id_apply] using j_transcendental (tateB_transcendental _ (root_relation h5) h5)

/-- The full-level-five component reached by the rational marked family has field `K(t)`. -/
def rationalComponentField : (rationalComponent h5).functionField ≃ₐ[K] RatFunc K := by
  let Z := Spec (.of (F (K := K)))
  let _ : Z.Over (Spec (.of K)) := ⟨baseMap⟩
  let f := rationalComponentPoint h5
  let _ : f.IsOver (Spec (.of K)) := ⟨rationalComponentPoint_over h5⟩
  let _ : IsDominant f := rationalComponentPoint_dominant h5
  let e := Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion (k := K) (R := F (K := K))
    (Y := Z) (𝟙 Z) (Category.id_comp _) (F (K := K))
  let a := e.toAlgHom.comp (f.functionFieldAlgHom K)
  have hc : IsFunctionField K (rationalComponent h5).functionField := by
    let q := i h5 ≫ m h5
    let _ : LocallyOfFiniteType (rationalComponent h5 ↘ Spec (.of K)) :=
      (component_finiteType_quasiSeparated K 5 h5 (by decide) _).1
    let _ : SmoothOfRelativeDimension 1 q := component_smooth K 5 h5 (by decide) _
    exact (isFunctionField_functionField_iff K).mpr
      (by exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension q)
  have hn : a.fieldRange ≠ ⊥ := by
    obtain ⟨z,hz⟩ := hc.exists_transcendental
    intro h
    have hm : a z ∈ a.fieldRange := ⟨z,rfl⟩
    rw [h, IntermediateField.mem_bot] at hm
    obtain ⟨b,hb⟩ := hm
    exact hz (a.injective ((a.commutes b).trans hb) ▸ isAlgebraic_algebraMap b)
  exact (AlgEquiv.ofInjectiveField a).trans (RatFunc.Luroth.algEquiv hn).symm

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Every marked tame component at level five has rational function field in every good prime
characteristic. The full-level component transports this family by a diagonal basis change. -/
def rationalBase (T : Mark K p 5) : T.base.functionField ≃ₐ[K] RatFunc K := by
  let x := u T.tame (closedPoint (F (K := K)))
  let hc := IgusaAllTame.exists_diagonalOrbit (p := p) T.tame (by decide)
  let hd := diagonal_moves_into T.tame T.fine hc.choose_spec x T.point
  let d := hd.choose
  have hdx := hd.choose_spec
  let a := diagIso T.tame T.fine d
  let j := i T.tame
  have hj : Set.range j = connectedComponent x := by
    change Set.range (componentOpen K 5 T.tame T.fine x).ι = _
    rw [Scheme.Opens.range_ι, componentOpen_coe]
  have hr : Set.range (j ≫ a.hom) = Set.range T.inclusion := by
    change Set.range (a.hom ∘ j) = Set.range (componentOpen K 5 T.tame T.fine T.point).ι
    rw [Set.range_comp, hj, Scheme.Opens.range_ι, componentOpen_coe, connectedComponent_eq hdx]
    exact a.hom.homeomorph.image_connectedComponent x
  let e := IsOpenImmersion.isoOfRangeEq (j ≫ a.hom) T.inclusion hr
  have he : e.hom ≫ T.inclusion = j ≫ a.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let : e.hom.IsOver (Spec (.of K)) := ⟨by
    change e.hom ≫ T.inclusion ≫ m T.tame = j ≫ m T.tame
    rw [← Category.assoc,he,Category.assoc,schemeIso_over]⟩
  let b : T.base.functionField ≃ₐ[K] (rationalComponent T.tame).functionField :=
    { __ := e.hom.functionFieldEquiv, commutes' := e.hom.functionFieldMap_algebraMap K }
  exact b.trans (rationalComponentField T.tame)

theorem base_gonality (T : Mark K p 5) : gonality K T.base.functionField = 1 :=
  (rationalBase T).gonality_eq.trans gonality_ratFunc

/-- Remark 7.7(a) on the actual positive-level Igusa curves. -/
theorem gonality_positive (T : Mark K p 5) (n : ℕ) :
    gonality K (T.positive n).functionField = (p ^ (n + 1)).totient := by
  have hb := base_gonality T
  have hmass := IgusaAllTame.exact_component_mass T
  rw [IgusaGonality.principalIndex_five] at hmass
  have hm : 2 * ((p-1) * gonality K T.base.functionField) ≤ T.supersingularCount := by
    rw [hb,_root_.mul_one]
    omega
  have he := T.gonality_eq_of_mass hm n
  simpa only [hb,_root_.mul_one] using he

theorem base_genus (T : Mark K p 5) : genus K T.base.functionField = 0 := by
  let e := rationalBase T
  exact (genus_eq_of_ringEquiv (RingEquiv.refl K) e.toRingEquiv e.commutes).symm.trans
    (genus_ratFunc K)

/-- The diagonal-sign quotient has exact gonality at every exponent, including zero. -/
theorem signQuotient_gonality (T : Mark K p 5) (e : ℕ) :
    gonality K (quotientCurve T (dvd_refl 5) e (signs p e 5)).toScheme.functionField = (p^e).totient := by
  cases e with
  | zero =>
    exact (signTameFunctionField T).gonality_eq.trans (by simpa using base_gonality T)
  | succ n =>
    exact (signPositiveFunctionField T n).gonality_eq.trans (gonality_positive T n)

/-- Sharpness of the geometric lower bound on the actual level-five sign quotients. -/
theorem sharp_signQuotient (T : Mark K p 5) (e : ℕ) (hp : p = 2 ∨ p = 3) :
    (p-1) * (signs p e 5).index =
      12 * (p^2+1) * gonality K (quotientCurve T (dvd_refl 5) e (signs p e 5)).toScheme.functionField := by
  rw [signs_index T.fine, signQuotient_gonality T, principalIndex_five]
  rcases hp with rfl | rfl <;> ring

#print axioms rationalComponentField
#print axioms rationalBase
#print axioms gonality_positive
#print axioms base_genus
#print axioms sharp_signQuotient

end
end IgusaLevelFive
