import DensityPicardNonspecialLocus
import DensityRationalFiberDegree

/-!
# Euler degree on field-valued fibres of a constant curve

The line bundle need not descend from either factor. Its degree on a
projective curve fibre is independent of the point of an integral parameter,
including field extensions of the residue fields.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme

namespace GonalityDensity

universe u

noncomputable section

set_option maxHeartbeats 900000

set_option backward.isDefEq.respectTransparency false in
private theorem eulerDegree_fieldFibre_eq_residue
    {R F : Type u} [CommRing R] [Field F] {T Y : Scheme.{u}}
    [T.Over (Spec (.of R))] [T.IsProjectiveOver R] [Y.Over (Spec (.of F))]
    (φ : R →+* F) (j : Y ⟶ T)
    (H : IsPullback j (Y ↘ Spec (.of F)) (T ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom φ))) (M : LineBundleClass T) :
    let t : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
    letI : t.asIdeal.IsPrime := t.isPrime
    letI : (projectiveResidueFiber (X := T) t).Over (Spec (.of t.asIdeal.ResidueField)) :=
      ⟨pullback.snd (T ↘ Spec (.of R)) (Spec.algebraMap R t.asIdeal.ResidueField)⟩
    LineBundleClass.eulerDegree F (LineBundleClass.pullback j M) =
      LineBundleClass.eulerDegree t.asIdeal.ResidueField
        (LineBundleClass.pullback (projectiveResidueFiberMap (X := T) t) M) := by
  dsimp only
  let t : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have : t.asIdeal.IsPrime := t.isPrime
  let : Algebra R F := φ.toAlgebra
  let r := T ↘ Spec (.of R)
  let s := Spec.algebraMap R t.asIdeal.ResidueField
  let d := Y ↘ Spec (.of F)
  have hunit : t.asIdeal.primeCompl ≤ (IsUnit.submonoid F).comap (Algebra.ofId R F) := by
    intro z hz
    change IsUnit (φ z)
    exact isUnit_iff_ne_zero.mpr hz
  let β := Ideal.ResidueField.liftₐ t.asIdeal (Algebra.ofId R F) (by
    change RingHom.ker φ ≤ RingHom.ker φ
    exact le_rfl) hunit
  let : Algebra t.asIdeal.ResidueField F := β.toRingHom.toAlgebra
  let v := Spec.algebraMap t.asIdeal.ResidueField F
  have hv : v ≫ s = Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact Ideal.ResidueField.liftₐ_algebraMap t.asIdeal (Algebra.ofId R F) _ hunit z
  let j' := pullback.lift j (d ≫ v) (by rw [Category.assoc, hv]; exact H.w)
  let T' := pullback r s
  let : T'.Over (Spec (.of t.asIdeal.ResidueField)) := ⟨pullback.snd r s⟩
  have hj' : j' ≫ pullback.fst r s = j := pullback.lift_fst _ _ _
  have hpb : IsPullback j' d (pullback.snd r s) v := by
    refine IsPullback.of_right (h₁₂ := pullback.fst r s) ?_ ?_ (IsPullback.of_hasPullback r s)
    · rw [hj', hv]
      exact H
    · exact pullback.lift_snd _ _ _
  have : T'.IsProjectiveOver t.asIdeal.ResidueField :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (IsPullback.of_hasPullback r s)
  have : CompactSpace T' := QuasiCompact.compactSpace_of_compactSpace (pullback.snd r s)
  have : QuasiSeparatedSpace T' := quasiSeparatedSpace_of_quasiSeparated (pullback.snd r s)
  have HP : IsPullback j' (Y ↘ Spec (.of F)) (T' ↘ Spec (.of t.asIdeal.ResidueField))
      (Spec.map (CommRingCat.ofHom (algebraMap t.asIdeal.ResidueField F))) := hpb
  have heq := LineBundleClass.eulerDegree_pullback (k := t.asIdeal.ResidueField) (K := F)
    (X := T') (Y := Y) HP
    (LineBundleClass.pullback (pullback.fst r s) M)
  change _ = LineBundleClass.eulerDegree t.asIdeal.ResidueField
    (LineBundleClass.pullback (pullback.fst r s) M)
  simpa only [LineBundleClass.pullback_comp, hj'] using heq

variable {k : Type u} [Field k] {C B : Scheme.{u}}
  [C.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  [C.IsProjectiveOver k] [B.IsProjectiveOver k] [IsIntegral B]
  [RelativeDimensionLE 1 (C ↘ Spec (.of k))]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
local notation "b" => (B ↘ Spec (CommRingCat.of k))
local notation "ProdCB" => (pullback c b : Scheme)
local notation "p" => pullback.fst c b
local notation "q" => pullback.snd c b

set_option backward.isDefEq.respectTransparency false in
/-- The degrees of a line bundle on any two field-valued fibres of the
projection to an integral projective parameter agree. -/
theorem eulerDegree_fieldValued_productFibres_eq
    {F G : Type u} [Field F] [Field G] {Y Z : Scheme.{u}}
    [Y.Over (Spec (.of F))] [Z.Over (Spec (.of G))]
    (x : Spec (.of F) ⟶ B) (y : Spec (.of G) ⟶ B)
    (j : Y ⟶ ProdCB) (i : Z ⟶ ProdCB) (hj : IsPullback j (Y ↘ Spec (.of F)) q x)
    (hi : IsPullback i (Z ↘ Spec (.of G)) q y) (M : LineBundleClass ProdCB) :
    LineBundleClass.eulerDegree F (LineBundleClass.pullback j M) =
      LineBundleClass.eulerDegree G (LineBundleClass.pullback i M) := by
  let oF : Spec (.of F) := IsLocalRing.closedPoint F
  let oG : Spec (.of G) := IsLocalRing.closedPoint G
  let T : Set B := {x oF, y oG}
  have hT : T.Finite := by simp [T]
  obtain ⟨U, hU, hCover, _⟩ := B.exists_isAffineOpen_superset_of_isProjectiveOver k
    (W := ⊤) hT (by simp)
  let R := ↥Γ(B, U)
  let : Algebra k R := (b).sectionsAlgebra U
  let a : Spec (.of R) ⟶ B := hU.fromSpec
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have ha : a ≫ b = Spec.algebraMap k R := (b).fromSpec_toSpec hU
  have hLift {L : Type u} [Field L] (v : Spec (.of L) ⟶ B)
      (hv : v (IsLocalRing.closedPoint L) ∈ T) :
      ∃ w : Spec (.of L) ⟶ Spec (.of R), w ≫ a = v := by
    have hRange : Set.range v ⊆ Set.range a := by
      rintro _ ⟨z, rfl⟩
      rw [show Set.range a = U from hU.range_fromSpec,
        show z = IsLocalRing.closedPoint L from Subsingleton.elim _ _]
      exact hCover hv
    exact ⟨IsOpenImmersion.lift a v hRange, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨x', hx'⟩ := hLift x (by simp [T, oF])
  obtain ⟨y', hy'⟩ := hLift y (by simp [T, oG])
  obtain ⟨α, hα⟩ := Spec.map_surjective x'
  obtain ⟨β, hβ⟩ := Spec.map_surjective y'
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Nonempty (Spec (.of R)) := ⟨x' oF⟩
  have : IrreducibleSpace (PrimeSpectrum R) := a.isOpenEmbedding.irreducibleSpace
  let P := pullback q a
  let l : P ⟶ ProdCB := pullback.fst q a
  let r : P ⟶ Spec (.of R) := pullback.snd q a
  let : P.Over (Spec (.of R)) := ⟨r⟩
  let H := IsPullback.of_hasPullback q a
  have HP : IsPullback (l ≫ p) r c (Spec.algebraMap k R) :=
    ha ▸ H.paste_horiz (IsPullback.of_hasPullback c b)
  have : P.IsProjectiveOver R := isProjectiveOver_of_isPullbackSpecAlgebraMap HP
  have : Flat (P ↘ Spec (.of R)) := MorphismProperty.of_isPullback HP inferInstance
  have : RelativeDimensionLE 1 (P ↘ Spec (.of R)) := RelativeDimensionLE.of_isPullback HP
  let j' := H.lift j ((Y ↘ Spec (.of F)) ≫ x') (by rw [Category.assoc, hx']; exact hj.w)
  let i' := H.lift i ((Z ↘ Spec (.of G)) ≫ y') (by rw [Category.assoc, hy']; exact hi.w)
  have hj' : j' ≫ l = j := H.lift_fst _ _ _
  have hi' : i' ≫ l = i := H.lift_fst _ _ _
  have hJ : IsPullback j' (Y ↘ Spec (.of F)) r (Spec.map α) := by
    rw [hα]
    apply IsPullback.of_right (h₁₂ := l) _ (H.lift_snd _ _ _) H
    rw [hj', hx']
    exact hj
  have hI : IsPullback i' (Z ↘ Spec (.of G)) r (Spec.map β) := by
    rw [hβ]
    apply IsPullback.of_right (h₁₂ := l) _ (H.lift_snd _ _ _) H
    rw [hi', hy']
    exact hi
  have hdim (z : PrimeSpectrum R) : topologicalKrullDim (projectiveResidueFiber (X := P) z) ≤ 1 :=
    (relativeDimensionLE_iff_of_field (pullback.snd r
      (Spec.algebraMap R z.asIdeal.ResidueField))).mp inferInstance
  let N := LineBundleClass.pullback l M
  have hjd := eulerDegree_fieldFibre_eq_residue α.hom j' hJ N
  have hid := eulerDegree_fieldFibre_eq_residue β.hom i' hI N
  have hd := IsLocallyConstant.apply_eq_of_preconnectedSpace
    (isLocallyConstant_lineBundle_eulerDegree_residueFiber hdim N)
    (⟨RingHom.ker α.hom, RingHom.ker_isPrime α.hom⟩ : PrimeSpectrum R)
    (⟨RingHom.ker β.hom, RingHom.ker_isPrime β.hom⟩ : PrimeSpectrum R)
  simpa only [N, LineBundleClass.pullback_comp, hj', hi'] using hjd.trans (hd.trans hid.symm)

#print axioms eulerDegree_fieldValued_productFibres_eq

end
end GonalityDensity

