import DensityMordellLangQuotientRound4SliceCoordinates
import DensityMordellLangQuotientRound4ActionGraph
import DensityMordellLangQuotientRound4GraphSlice

/-!
# A transverse affine slice at the identity
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "E" => 𝟙_ (Over B)

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed abelian subvariety admits an affine slice with a rational point
over the identity at which the subgroup action is étale. -/
theorem exists_affine_slice_etale_near_unit {J C : AbelianVariety k}
    (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (T : Over B) (t : T ⟶ J.toOver) (s : E ⟶ T) (z : ↥B),
      IsAffine T.left ∧ LocallyOfFiniteType T.hom ∧ s ≫ t = η[J.toOver] ∧
      ∃ W : (C.toOver ⊗ T).left.Opens,
        (lift η[C.toOver] s).left z ∈ W ∧ Etale (W.ι ≫ (cosetSliceAction i t).left) := by
  have : Smooth (i.left ≫ J.toOver.hom) := i.w ▸ (inferInstance : Smooth C.toOver.hom)
  let z : ↥B := default
  let eC : E ⟶ C.toOver := η[C.toOver]
  let eJ : E ⟶ J.toOver := η[J.toOver]
  obtain ⟨U, n, coordinates, hU, hmem, hCoordinates, hEt⟩ :=
    exists_affineOpen_lift_etale_coordinates_of_closedImmersion i.left J.toOver.hom (eC.left z)
  let A := Over.mk (U.ι ≫ J.toOver.hom)
  let u : A ⟶ J.toOver := Over.homMk U.ι rfl
  let P := Over.mk (𝔸(ULift.{u} (Fin n); B) ↘ B)
  let g : A ⟶ P := Over.homMk coordinates hCoordinates
  have hUnit : eC ≫ i = eJ := IsMonHom.one_hom i
  have h0 : Set.range eJ.left ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : x = z := Subsingleton.elim (α := ↥(Spec (CommRingCat.of k))) x z
    rw [hx, U.range_ι]
    exact (congrArg (fun f : E ⟶ J.toOver ↦ f.left z) hUnit) ▸ hmem
  let u₀left := IsOpenImmersion.lift U.ι eJ.left h0
  have hu₀ : u₀left ≫ U.ι = eJ.left := IsOpenImmersion.lift_fac _ _ _
  let u₀ : E ⟶ A := Over.homMk u₀left (by
    change u₀left ≫ U.ι ≫ J.toOver.hom = _
    rw [← Category.assoc, hu₀]
    exact eJ.w)
  have huE : u₀ ≫ u = eJ := Over.OverMorphism.ext hu₀
  let V := pullback i u
  let a := pullback.fst i u
  let b := pullback.snd i u
  let v := pullback.lift eC u₀ (hUnit.trans huE.symm)
  have hA : IsAffine A.left := hU
  have hi : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hV := (IsPullback.of_hasPullback i u).map (Over.forget B)
  have hV' := (isPullback_morphismRestrict i.left U).flip
  let eV := hV'.isoPullback ≪≫ hV.isoPullback.symm
  have heV : eV.hom ≫ b.left = i.left ∣_ U := by
    change hV'.isoPullback.hom ≫ hV.isoPullback.inv ≫
      (Over.forget B).map (pullback.snd i u) = _
    rw [hV.isoPullback_inv_snd]
    exact hV'.isoPullback_hom_snd
  have : Etale (b ≫ g).left := by
    apply (MorphismProperty.cancel_left_of_respectsIso @Etale eV.hom _).mp
    rwa [Over.comp_left, ← Category.assoc, heV]
  have : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType (𝔸(ULift.{u} (Fin n); B) ↘ B))
  obtain ⟨W, hW, hWE⟩ := exists_etale_actionGraph_near_identity i u a b
    (IsPullback.of_hasPullback i u) g v z
  let c := u₀ ≫ g
  let T := pullback g c
  let r := pullback.fst g c
  let s : E ⟶ T := pullback.lift (f := g) (g := c) u₀ (𝟙 E) (by simp [c])
  have hc : IsClosedImmersion c.left := TauCeti.isClosedImmersion_section c
  have hr : IsClosedImmersion r.left :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback g c).map (Over.forget B)).flip hc
  have hT : IsAffine T.left := isAffine_of_isAffineHom r.left
  have hTft : LocallyOfFiniteType T.hom := by
    rw [← r.w]
    have : LocallyOfFiniteType r.left := inferInstance
    change LocallyOfFiniteType (r.left ≫ U.ι ≫ J.toOver.hom)
    infer_instance
  let m := 𝟙 C.toOver ⊗ₘ r
  have hK := (isPullback_cosetSliceAction_actionGraph i u g c r (pullback.snd g c)
    (IsPullback.of_hasPullback g c)).map (Over.forget B)
  have hη : eC = (1 : E ⟶ C.toOver) := by
    rw [CategoryTheory.Hom.one_def, toUnit_unique (toUnit E) (𝟙 E), Category.id_comp]
  have hComp : lift eC s ≫ m = v ≫ lift a⁻¹ b := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, m, tensorHom_fst, Category.comp_id, lift_fst, GrpObj.comp_inv,
        v, a, pullback.lift_fst, hη, inv_one]
      exact lift_fst _ _
    · simp only [Category.assoc, m, tensorHom_snd, lift_snd, s, r, v, b, pullback.lift_snd]
      rw [lift_snd_assoc, pullback.lift_fst]
  have hEq : m.left ((lift eC s).left z) = (lift a⁻¹ b).left (v.left z) :=
    congrArg (fun f : E ⟶ C.toOver ⊗ A ↦ f.left z) hComp
  have hKmem : m.left ((lift eC s).left z) ∈ W := hEq.symm ▸ hW
  have hSlice := exists_etale_of_isPullback_of_exists_etale
    (a := m.left) (f := (lift (cosetSliceAction i u) (snd C.toOver A ≫ g)).left)
    (f' := (cosetSliceAction i (r ≫ u)).left) hK ((lift eC s).left z) W hKmem
  exact ⟨T, r ≫ u, s, z, hT, hTft, by simpa [s, r, Category.assoc] using huE, hSlice⟩

#print axioms exists_affine_slice_etale_near_unit

end
end GonalityDensity
