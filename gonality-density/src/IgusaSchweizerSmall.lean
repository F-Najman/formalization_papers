import IgusaSchweizer
import IgusaArithmeticOrbitExistence
import IgusaGammaOneRational
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-! # Pure Igusa quotients from rational elliptic torsion

A point of order `p^e` yields an Igusa generator after iterated relative Frobenius.
The resulting arithmetic orbit descends to a generic point of the pure quotient.
The order-seven, order-eight, and order-nine Tate families give the remaining recurrence
steps in characteristics seven, two, and three respectively.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaOrdinaryScheme MonoidalCategory MonObj
open scoped WeierstrassCurve MatrixGroups

namespace IgusaSchweizer

noncomputable section

set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

private theorem universallyInjective_comp_points {S : Scheme} {F : Type} [Field F]
    (a : Spec (.of F) ⟶ S) {X Y : Over S} (f : X ⟶ Y) [UniversallyInjective f.left] :
    Function.Injective fun g : Over.mk a ⟶ X ↦ g ≫ f := by
  intro g h hgh
  have heq : g.left ≫ f.left = h.left ≫ f.left := congrArg (fun x ↦ x.left) hgh
  let q := pullback.snd f.left (h.left ≫ f.left)
  let g' := pullback.lift g.left (𝟙 _) (by simpa using heq)
  let h' := pullback.lift (f := f.left) (g := h.left ≫ f.left) h.left (𝟙 _) (by simp)
  have : UniversallyInjective q := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback f.left (h.left ≫ f.left)) ‹UniversallyInjective f.left›
  have hg' : g' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hh' : h' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hpt : g' (closedPoint F) = h' (q (g' (closedPoint F))) := by
    apply q.injective
    exact (congrArg (fun t : Spec (.of F) ⟶ Spec (.of F) ↦ t (q (g' (closedPoint F)))) hh').symm
  have hsec : g' = h' :=
    ((eq_comp_comp_iff_of_section hh' g' (closedPoint F)).mpr hpt).trans
      (by rw [hg']; exact Category.id_comp h')
  apply Over.OverMorphism.ext
  simpa [g', h'] using congrArg (fun t ↦ t ≫ pullback.fst f.left (h.left ≫ f.left)) hsec

section RationalGenerator

variable {S : Scheme} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0) {F : Type} [Field F] (a : Spec (.of F) ⟶ S)

private abbrev twistPoints (n : ℕ) := Over.mk a ⟶ Over.mk (twist E p hS n).structureMap

private def geometricFrobeniusStep (n : ℕ) :
    twistPoints E p hS a n →* twistPoints E p hS a (n+1) :=
  IsMonHom.monoidHom ((twist E p hS n).relativeFrobenius p hS).hom.hom.hom (Over.mk a)

private theorem geometricFrobeniusStep_injective (n : ℕ) :
    Function.Injective (geometricFrobeniusStep E p hS a n) := by
  let f := ((twist E p hS n).relativeFrobenius p hS).hom.hom.hom
  let : UniversallyInjective f.left := by
    change UniversallyInjective ((twist E p hS n).relativeFrobenius p hS).hom.hom.hom.left
    rw [EllipticCurveGeom.relativeFrobenius_left]
    infer_instance
  exact universallyInjective_comp_points a f

private def geometricFrobeniusIter : (n : ℕ) → twistPoints E p hS a 0 →*
    twistPoints E p hS a n
  | 0 => MonoidHom.id _
  | n+1 => (geometricFrobeniusStep E p hS a n).comp (geometricFrobeniusIter n)

private theorem geometricFrobeniusIter_injective (n : ℕ) :
    Function.Injective (geometricFrobeniusIter E p hS a n) := by
  induction n with
  | zero => exact fun _ _ h ↦ h
  | succ n ih => exact (geometricFrobeniusStep_injective E p hS a n).comp ih

private theorem frobeniusStep_step (n : ℕ) (x : twistPoints E p hS a n) :
    geometricFrobeniusStep E p hS a n x ≫ (step E p hS n).hom.hom.hom = x ^ p := by
  let T := twist E p hS n
  have h := congrArg (fun f : T.toCommGrp ⟶ T.toCommGrp ↦ f.hom.hom.hom)
    (T.relativeFrobenius_verschiebung p hS)
  change (x ≫ (T.relativeFrobenius p hS).hom.hom.hom) ≫ (T.verschiebung p hS).hom.hom.hom = _
  rw [Category.assoc]
  change (T.relativeFrobenius p hS).hom.hom.hom ≫ (T.verschiebung p hS).hom.hom.hom =
      (p : End T.toCommGrp).asHom.hom.hom.hom at h
  rw [T.natCast_hom_hom_hom] at h
  rw [h, T.comp_mulBy, zpow_natCast]

private theorem frobeniusIter_iterate (n : ℕ) (x : twistPoints E p hS a 0) :
    geometricFrobeniusIter E p hS a n x ≫ (iterate E p hS n).hom.hom.hom = x ^ (p ^ n) := by
  induction n generalizing x with
  | zero => change x ≫ 𝟙 _ = x ^ (p ^ 0 : ℕ); rw [Category.comp_id, pow_zero, pow_one]
  | succ n ih =>
    let y := geometricFrobeniusIter E p hS a n x
    change geometricFrobeniusStep E p hS a n y ≫
      ((step E p hS n).hom.hom.hom ≫ (iterate E p hS n).hom.hom.hom) = _
    rw [← Category.assoc, frobeniusStep_step, ← map_pow, ih, ← pow_mul, pow_succ']

private def rationalVerschiebungPoint (n : ℕ) (x : twistPoints E p hS a 0)
    (hx : orderOf x = p ^ n) : Over.mk a ⟶ (levelKernel E p hS n).X :=
  (GroupScheme.kernelPointsMulEquiv (iterate E p hS n).hom _).symm
    ⟨geometricFrobeniusIter E p hS a n x, by
      change geometricFrobeniusIter E p hS a n x ≫ (iterate E p hS n).hom.hom.hom = 1
      rw [frobeniusIter_iterate, ← hx, pow_orderOf_eq_one]⟩

private theorem rationalVerschiebungPoint_order (n : ℕ) (x : twistPoints E p hS a 0)
    (hx : orderOf x = p ^ n) :
    orderOf (rationalVerschiebungPoint E p hS a n x hx) = p ^ n := by
  rw [rationalVerschiebungPoint, MulEquiv.orderOf_eq, Subgroup.orderOf_mk]
  exact (orderOf_injective _ (geometricFrobeniusIter_injective E p hS a n) x).trans hx

end RationalGenerator

open IgusaArithmetic IgusaChartAction IgusaAllTame IgusaAuxiliaryCurve IgusaGonality
open IgusaTameCuspInertia IgusaGenericOrientation

section WildScalar

variable {F L : Type} [Field F] [Field L] [IsSepClosed L] [Algebra F L]
  (E : EllipticCurveGeom (Spec (.of F))) (p : ℕ) [Fact p.Prime]
  (hF : (p : Γ(Spec (.of F), ⊤)) = 0) (e : ℕ)

private theorem wildScalar_of_rational_order (hOrd : IsGeometricallyOrdinary E p)
    (P : 𝟙_ (Over (Spec (.of F))) ⟶ Over.mk E.structureMap)
    (hP : orderOf P = p^e) (σ : L ≃ₐ[F] L) :
    ordinaryVerschiebungAction E p hF e hOrd σ = 1 := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap F L))
  let P' := rationalVerschiebungPoint E p hF (𝟙 _) e P hP
  let g : Over.mk a ⟶ 𝟙_ (Over (Spec (.of F))) := Over.homMk a (by simp)
  let ext : (𝟙_ (Over (Spec (.of F))) ⟶ (levelKernel E p hF e).X) →*
      VerschiebungPoints (L := L) E p hF e :=
    { toFun := fun x ↦ g ≫ x
      map_one' := MonObj.comp_one g
      map_mul' := MonObj.comp_mul g }
  have hext : Function.Injective ext := by
    intro x y h
    apply Over.OverMorphism.ext
    exact (cancel_epi a).mp (congrArg (fun z ↦ z.left) h)
  let x := ext P'
  have hx : orderOf x = p^e := (orderOf_injective ext hext P').trans <|
    rationalVerschiebungPoint_order E p hF (𝟙 _) e P hP
  have hσ : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a := by
    rw [← Spec.map_comp, Spec.map_inj]
    ext c
    exact σ.commutes c
  have hfix : verschiebungGaloisAction E p hF e σ x = x := by
    apply Over.OverMorphism.ext
    rw [verschiebungGaloisAction_left]
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a ≫ P'.left = a ≫ P'.left
    rw [← Category.assoc, hσ]
  let u := ordinaryVerschiebungAction E p hF e hOrd σ
  have hp := ordinaryVerschiebungAction_apply E p hF e hOrd σ x
  rw [hfix, kernelUnits_hom, comp_kernelPower] at hp
  have hc' : u.val.val ≡ 1 [MOD orderOf x] :=
    pow_eq_pow_iff_modEq.mp (hp.symm.trans (pow_one x).symm)
  have hc : u.val.val ≡ 1 [MOD p^e] := by simpa only [hx] using hc'
  let : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  apply Units.ext
  apply ZMod.val_injective
  change u.val.val = (1 : ZMod (p^e)).val
  rw [ZMod.val_one_eq_one_mod]
  exact (Nat.mod_eq_of_lt (ZMod.val_lt u.val)).symm.trans hc

end WildScalar

section PureDescent

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (p : ℕ) [Fact p.Prime] [CharP K p] (E : WeierstrassCurve F) [E.IsElliptic]

private local instance presentationNeZero : NeZero (presentationLevel p 1) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

private local instance levelOneSLSubsingleton : Subsingleton SL(2, ZMod 1) :=
  ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩

/-- A nonisotrivial elliptic curve with an actual rational point of order `p^e`
gives a rational generic point on the pure Igusa quotient. -/
theorem pureIgusaFunctionField_embed_of_rational_torsion (hE : Transcendental K E.j) (e : ℕ)
    (P : 𝟙_ (Over (Spec (.of F))) ⟶ Over.mk E.toEllipticCurveGeom.structureMap)
    (hP : orderOf P = p^e) :
    Nonempty ((pureIgusaCurve K p e).toScheme.functionField →ₐ[K] F) := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let L := SeparableClosure F
  let hN : 0 < (1 : ℕ) := by decide
  let ht : ¬ p ∣ 1 := Nat.not_dvd_of_pos_of_lt hN (Fact.out : p.Prime).one_lt
  let M := presentationLevel p 1
  let T := presentationMark K p 1 hN ht
  have h4 : 4 ≤ M := by unfold M presentationLevel; split_ifs <;> omega
  obtain ⟨B, a, ha, hj, horbit⟩ :=
    exists_arithmeticPresentationOrbit (L := L) E hE hN ht h4 e
  let ρ : (L ≃ₐ[F] L) →* LevelGroup p e 1 := 1
  have hρ : IgusaPoonen.signEnlargement ρ.range = signs p e 1 := by
    simp [ρ, IgusaPoonen.signEnlargement, signs]
  let r := IgusaGonality.tameReduction p e (one_dvd M)
  have horbit' : ∀ σ : L ≃ₐ[F] L, ∃ g : LevelGroup p e M,
      r g ∈ ρ.range ∧ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a =
        a ≫ (chartAction T e g).asIso.hom := by
    intro σ
    have hM : (M : L) ≠ 0 := by
      simpa only [map_natCast] using (map_ne_zero (algebraMap K L)).mpr T.tame
    let g := (arithmeticOrientedLevelAction (p := p) E hE B hM e σ)⁻¹
    refine ⟨g, ⟨σ, ?_⟩, horbit σ⟩
    change 1 = r g
    apply Prod.ext
    · have hw := wildScalar_of_rational_order E.toEllipticCurveGeom p
        (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)) e
        (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE) P hP σ
      change 1 = ((ordinaryVerschiebungAction E.toEllipticCurveGeom p _ e _ σ)⁻¹)⁻¹
      simp only [inv_inv, hw]
    · exact Subsingleton.elim _ _
  have j := modularQuotientFieldDescendOfNonconstantJ hN ht (one_dvd M) e ρ a ha hj horbit'
  rw [hρ] at j
  exact ⟨j⟩

end PureDescent

section Gonality

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [DecidableEq F]
  (p : ℕ) [Fact p.Prime] [CharP K p] (E : WeierstrassCurve F) [E.IsElliptic]

/-- An elliptic curve over a function field with transcendental j-invariant and a rational
point of order `p^e` bounds the gonality of the pure Igusa quotient. -/
theorem pureGonality_le_of_rational_torsion (hE : Transcendental K E.j) (e : ℕ)
    (P : E.toAffine.Point) (hP : addOrderOf P = p^e) (hF : IsFunctionField K F) :
    pureGonality K p e ≤ gonality K F := by
  let P' := E.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd P)
  have hP' : orderOf P' = p^e := (E.toEllipticCurveGeomPointsMulEquiv.symm.orderOf_eq _).trans
    ((orderOf_ofAdd_eq_addOrderOf _).trans hP)
  let Q := (pureIgusaCurve K p e).toScheme.functionField
  obtain ⟨j⟩ := pureIgusaFunctionField_embed_of_rational_torsion p E hE e P' hP'
  let : Algebra Q F := j.toRingHom.toAlgebra
  let : IsScalarTower K Q F := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have hQ : IsFunctionField K Q := Scheme.IsCurveOver.isFunctionField
  let : Algebra.IsAlgebraic Q F := IsFunctionField.isAlgebraic_of_isFunctionField hQ hF
  let : Algebra.EssFiniteType K F := hF.essFiniteType
  let : Algebra.EssFiniteType Q F := Algebra.EssFiniteType.of_comp K _ _
  let : FiniteDimensional Q F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact gonality_le_gonality_of_finiteDimensional (k := K) (F := Q) (F' := F)

/-- The projective pure curve at level `p^e` has gonality one when such a rational torsion family
exists over `K(t)`. -/
theorem pureGonality_eq_one_of_rational_torsion {K : Type} [Field K] [IsAlgClosed K]
    [DecidableEq (RatFunc K)] (p : ℕ) [Fact p.Prime] [CharP K p] (E : WeierstrassCurve (RatFunc K))
    [E.IsElliptic] (hE : Transcendental K E.j) (e : ℕ) (P : E.toAffine.Point)
    (hP : addOrderOf P = p^e) : pureGonality K p e = 1 := by
  have h := pureGonality_le_of_rational_torsion p E hE e P hP (IsFunctionField.ratFunc K)
  rw [gonality_ratFunc] at h
  exact Nat.le_antisymm h (gonality_pos Scheme.IsCurveOver.isFunctionField)

end Gonality

section BinarySeed

variable (K : Type) [Field K] [IsAlgClosed K] [CharP K 2]

local instance primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The projective pure curve of level eight is rational in characteristic two. -/
theorem pureGonality_binary_three : pureGonality K 2 3 = 1 := by
  classical
  exact pureGonality_eq_one_of_rational_torsion 2 _ (IgusaGammaOne.tateEight_j_transcendental K)
    3 _ (IgusaGammaOne.tateEight_order K)

/-- Schweizer’s recurrence holds at every binary step of upper exponent at least four. -/
theorem pureIgusa_gonality_recurrence_char_two (n : ℕ) (hn : 2 ≤ n) :
    pureGonality K 2 (n+2) = 2 * pureGonality K 2 (n+1) :=
  pureIgusa_gonality_recurrence_binary K (pureGonality_binary_three K) n hn

end BinarySeed

section TernarySeed

variable (K : Type) [Field K] [IsAlgClosed K] [CharP K 3]

local instance primeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The projective pure curve of level nine is rational in characteristic three. -/
theorem pureGonality_ternary_two : pureGonality K 3 2 = 1 := by
  classical
  exact pureGonality_eq_one_of_rational_torsion 3 _ (IgusaGammaOne.tateNine_j_transcendental K)
    2 _ (IgusaGammaOne.tateNine_order K)

/-- Schweizer’s recurrence holds at every ternary step of upper exponent at least three. -/
theorem pureIgusa_gonality_recurrence_char_three (n : ℕ) (hn : 1 ≤ n) :
    pureGonality K 3 (n+2) = 3 * pureGonality K 3 (n+1) :=
  pureIgusa_gonality_recurrence_ternary K (pureGonality_ternary_two K) n hn

end TernarySeed

section SeptenarySeed

variable (K : Type) [Field K] [IsAlgClosed K] [CharP K 7]

local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The projective pure curve of level seven is rational in characteristic seven. -/
theorem pureGonality_seven_one : pureGonality K 7 1 = 1 := by
  classical
  exact pureGonality_eq_one_of_rational_torsion 7 _ (IgusaGammaOne.tateSeven_j_transcendental K)
    1 _ (IgusaGammaOne.tateSeven_order K)

/-- Schweizer’s recurrence holds at every characteristic-seven step. -/
theorem pureIgusa_gonality_recurrence_char_seven (n : ℕ) :
    pureGonality K 7 (n+2) = 7 * pureGonality K 7 (n+1) :=
  pureIgusa_gonality_recurrence_of_prime_level K 7 (by decide)
    (by rw [pureGonality_seven_one]) n

end SeptenarySeed

#print axioms pureIgusaFunctionField_embed_of_rational_torsion
#print axioms pureGonality_le_of_rational_torsion
#print axioms pureGonality_binary_three
#print axioms pureIgusa_gonality_recurrence_char_two
#print axioms pureIgusa_gonality_recurrence_char_three
#print axioms pureIgusa_gonality_recurrence_char_seven

end
end IgusaSchweizer
