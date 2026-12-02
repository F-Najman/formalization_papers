import DensityMordellLangSteinOperations
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Group law on a connected-fibre factor

The group axioms can be checked after precomposing with product powers of
the quotient map.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Lifted multiplication and inversion define a group object when the
quotient morphism and the product powers used by the axioms are epimorphisms. -/
theorem exists_grpObj_of_descended_operations {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory D] {J P : D} [GrpObj J] (q : J ⟶ P)
    [Epi q] [Epi (𝟙 (𝟙_ D) ⊗ₘ q)] [Epi (q ⊗ₘ 𝟙 (𝟙_ D))]
    [Epi ((q ⊗ₘ q) ⊗ₘ q)]
    (m : P ⊗ P ⟶ P) (n : P ⟶ P)
    (hm : (q ⊗ₘ q) ≫ m = μ[J] ≫ q) (hn : q ≫ n = ι[J] ≫ q) :
    ∃ G : GrpObj P, letI := G; IsMonHom q := by
  let o := η[J] ≫ q
  let M : MonObj P :=
    { one := o
      mul := m
      one_mul := by
        apply (cancel_epi (𝟙 (𝟙_ D) ⊗ₘ q)).mp
        rw [← tensorHom_id]
        calc
          _ = (η[J] ⊗ₘ 𝟙 J) ≫ (q ⊗ₘ q) ≫ m := by
            simp only [tensorHom_comp_tensorHom_assoc, o, Category.id_comp, Category.comp_id]
          _ = (λ_ J).hom ≫ q := by
            rw [hm, ← Category.assoc, tensorHom_id, MonObj.one_mul]
          _ = _ := by rw [id_tensorHom, leftUnitor_naturality]
      mul_one := by
        apply (cancel_epi (q ⊗ₘ 𝟙 (𝟙_ D))).mp
        rw [← id_tensorHom]
        calc
          _ = (𝟙 J ⊗ₘ η[J]) ≫ (q ⊗ₘ q) ≫ m := by
            simp only [tensorHom_comp_tensorHom_assoc, o, Category.id_comp, Category.comp_id]
          _ = (ρ_ J).hom ≫ q := by
            rw [hm, ← Category.assoc, id_tensorHom, MonObj.mul_one]
          _ = _ := by rw [tensorHom_id, rightUnitor_naturality]
      mul_assoc := by
        apply (cancel_epi ((q ⊗ₘ q) ⊗ₘ q)).mp
        rw [← tensorHom_id, ← id_tensorHom]
        calc
          _ = ((μ[J] ≫ q) ⊗ₘ q) ≫ m := by
            rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, hm]
          _ = (μ[J] ⊗ₘ 𝟙 J) ≫ μ[J] ≫ q := by
            rw [show (μ[J] ≫ q) ⊗ₘ q = (μ[J] ⊗ₘ 𝟙 J) ≫ (q ⊗ₘ q) by
              rw [tensorHom_comp_tensorHom, Category.id_comp]]
            rw [Category.assoc, hm]
          _ = (α_ J J J).hom ≫ (𝟙 J ⊗ₘ μ[J]) ≫ μ[J] ≫ q := by
            simpa only [Category.assoc, tensorHom_id, id_tensorHom] using
              congrArg (fun v ↦ v ≫ q) (MonObj.mul_assoc J)
          _ = _ := by
            symm
            calc
              _ = (α_ J J J).hom ≫ (q ⊗ₘ (q ⊗ₘ q)) ≫ (𝟙 P ⊗ₘ m) ≫ m := by
                simpa only [Category.assoc] using
                  congrArg (fun v ↦ v ≫ (𝟙 P ⊗ₘ m) ≫ m) (associator_naturality q q q)
              _ = (α_ J J J).hom ≫ (q ⊗ₘ (μ[J] ≫ q)) ≫ m := by
                rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, hm]
              _ = _ := by
                rw [show q ⊗ₘ (μ[J] ≫ q) = (𝟙 J ⊗ₘ μ[J]) ≫ (q ⊗ₘ q) by
                  rw [tensorHom_comp_tensorHom, Category.id_comp]]
                rw [Category.assoc, hm] }
  let G : GrpObj P :=
    { toMonObj := M
      inv := n
      left_inv := by
        change lift n (𝟙 P) ≫ m = toUnit P ≫ η[J] ≫ q
        apply (cancel_epi q).mp
        have hL : q ≫ lift n (𝟙 P) = lift ι[J] (𝟙 J) ≫ (q ⊗ₘ q) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [hn]
        rw [← Category.assoc, hL, Category.assoc, hm, ← Category.assoc, GrpObj.left_inv,
          Category.assoc, ← Category.assoc q (toUnit P), toUnit_unique (q ≫ toUnit P) (toUnit J)]
      right_inv := by
        change lift (𝟙 P) n ≫ m = toUnit P ≫ η[J] ≫ q
        apply (cancel_epi q).mp
        have hR : q ≫ lift (𝟙 P) n = lift (𝟙 J) ι[J] ≫ (q ⊗ₘ q) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [hn]
        rw [← Category.assoc, hR, Category.assoc, hm, ← Category.assoc, GrpObj.right_inv,
          Category.assoc, ← Category.assoc q (toUnit P), toUnit_unique (q ≫ toUnit P) (toUnit J)] }
  exact ⟨G, ⟨rfl, hm.symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_connected_tensorHom_left {S : Scheme.{u}} {W X Y Z : Over S}
    (f : W ⟶ X) (g : Y ⟶ Z) [Smooth f.left] [Smooth g.left]
    [GeometricallyConnected f.left] [GeometricallyConnected g.left] :
    Smooth (f ⊗ₘ g).left ∧ GeometricallyConnected (f ⊗ₘ g).left := by
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @GeometricallyConnected
  have hStable : P.IsStableUnderBaseChange := inferInstanceAs
    ((@Smooth ⊓ @GeometricallyConnected : MorphismProperty Scheme.{u}).IsStableUnderBaseChange)
  have hComp : P.IsStableUnderComposition := {
    comp_mem := fun f g hf hg ↦ by
      have hsF : Smooth f := hf.1
      have hsG : Smooth g := hg.1
      have hcF : GeometricallyConnected f := hf.2
      have hcG : GeometricallyConnected g := hg.2
      exact ⟨inferInstance, GeometricallyConnected.comp f g⟩ }
  exact morphismProperty_tensorHom_left P f g ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_kernelPair_hom {S : Scheme.{u}} {X Y : Over S}
    (q : X ⟶ Y) [Smooth X.hom] [Smooth q.left] : Smooth (pullback q q).hom := by
  let e := pullback.snd q q
  have hCart := (IsPullback.of_hasPullback q q).map (Over.forget S)
  have hSmooth : Smooth e.left := MorphismProperty.of_isPullback (P := @Smooth) hCart
    (inferInstanceAs (Smooth q.left))
  rw [← Over.w e]
  infer_instance

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- If a homomorphism factors as a smooth morphism with geometrically
connected fibres followed by a finite morphism, then the intermediate scheme
has a group law making both factors homomorphisms. -/
theorem exists_grpObj_of_smooth_connected_finite_factor [PerfectField k]
    {J A : AbelianVariety k} (P : Over B)
    (q : J.toOver ⟶ P) [Smooth q.left] [GeometricallyConnected q.left]
    (r : P ⟶ A.toOver) [IsFinite r.left] [IsMonHom (q ≫ r)] :
    ∃ G : GrpObj P, letI := G; IsMonHom q ∧ IsMonHom r := by
  have hSep : IsSeparated P.hom := by
    rw [← Over.w r]
    infer_instance
  have h2Smooth : Smooth (q ⊗ₘ q).left := (smooth_connected_tensorHom_left q q).1
  have h2Conn : GeometricallyConnected (q ⊗ₘ q).left := (smooth_connected_tensorHom_left q q).2
  have hEpiQ : EffectiveEpi q := inferInstance
  have hEpi2 : EffectiveEpi (q ⊗ₘ q) := inferInstance
  have hQ3S : Smooth ((q ⊗ₘ q) ⊗ₘ q).left :=
    (smooth_connected_tensorHom_left (q ⊗ₘ q) q).1
  have hQ3G : GeometricallyConnected ((q ⊗ₘ q) ⊗ₘ q).left :=
    (smooth_connected_tensorHom_left (q ⊗ₘ q) q).2
  have hQ3 : EffectiveEpi ((q ⊗ₘ q) ⊗ₘ q) := inferInstance
  have hId : Smooth (Over.Hom.left (𝟙 U)) := by
    rw [Over.id_left]
    infer_instance
  have hIdS : Surjective (Over.Hom.left (𝟙 U)) := by
    rw [Over.id_left]
    exact MorphismProperty.id_mem (W := @Surjective) _
  have hu₁ : Smooth (𝟙 U ⊗ₘ q).left :=
    morphismProperty_tensorHom_left (@Smooth) (𝟙 U) q hId inferInstance
  have hu₂ : Smooth (q ⊗ₘ 𝟙 U).left :=
    morphismProperty_tensorHom_left (@Smooth) q (𝟙 U) inferInstance hId
  have hs₁ : Surjective (𝟙 U ⊗ₘ q).left :=
    morphismProperty_tensorHom_left (@Surjective) (𝟙 U) q hIdS inferInstance
  have hs₂ : Surjective (q ⊗ₘ 𝟙 U).left :=
    morphismProperty_tensorHom_left (@Surjective) q (𝟙 U) inferInstance hIdS
  have hu₁' : EffectiveEpi (𝟙 U ⊗ₘ q) := inferInstance
  have hu₂' : EffectiveEpi (q ⊗ₘ 𝟙 U) := inferInstance
  have hJSmooth : Smooth (J.toOver ⊗ J.toOver).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have hK1 : Smooth (pullback q q).hom := smooth_kernelPair_hom q
  have hK2 : Smooth (pullback (q ⊗ₘ q) (q ⊗ₘ q)).hom := smooth_kernelPair_hom (q ⊗ₘ q)
  have hR1 : IsReduced (pullback q q).left := (pullback q q).hom.isReduced_of_smooth
  have hR2 : IsReduced (pullback (q ⊗ₘ q) (q ⊗ₘ q)).left :=
    (pullback (q ⊗ₘ q) (q ⊗ₘ q)).hom.isReduced_of_smooth
  have hm : (μ[J.toOver] ≫ q) ≫ r = (q ⊗ₘ q) ≫ (r ⊗ₘ r) ≫ μ[A.toOver] := by
    rw [Category.assoc, ← Category.assoc (q ⊗ₘ q), tensorHom_comp_tensorHom, IsMonHom.mul_hom]
  have hn : (ι[J.toOver] ≫ q) ≫ r = q ≫ r ≫ ι[A.toOver] := by
    rw [Category.assoc, GrpObj.inv_hom (q ≫ r), Category.assoc]
  obtain ⟨m, hM, _⟩ := existsUnique_lift_connected_factor (q ⊗ₘ q) r (μ[J.toOver] ≫ q)
    ((r ⊗ₘ r) ≫ μ[A.toOver]) hm
  obtain ⟨n, hN, _⟩ := existsUnique_lift_connected_factor q r (ι[J.toOver] ≫ q)
    (r ≫ ι[A.toOver]) hn
  obtain ⟨G, hq⟩ := exists_grpObj_of_descended_operations q m n hM hN
  let _ : GrpObj P := G
  refine ⟨G, hq, ?_⟩
  constructor
  · rw [← IsMonHom.one_hom q, Category.assoc, IsMonHom.one_hom (q ≫ r)]
  · apply (cancel_epi (q ⊗ₘ q)).mp
    rw [← Category.assoc, ← IsMonHom.mul_hom q, Category.assoc]
    simpa only [Category.assoc] using hm

set_option backward.isDefEq.respectTransparency false in
/-- A smooth connected-fibre factor of an abelian homomorphism through a
finite morphism is itself an abelian variety. -/
theorem exists_abelianVariety_of_smooth_connected_finite_factor [PerfectField k]
    {J A : AbelianVariety k} (P : Over B)
    (q : J.toOver ⟶ P) [Smooth q.left] [GeometricallyConnected q.left]
    (r : P ⟶ A.toOver) [IsFinite r.left] [IsMonHom (q ≫ r)] :
    ∃ (G : GrpObj P) (_ : IsProper P.hom) (_ : GeometricallyIntegral P.hom),
      letI := G; IsMonHom q ∧ IsMonHom r := by
  obtain ⟨G, hq, hr⟩ := exists_grpObj_of_smooth_connected_finite_factor P q r
  have hProper : IsProper P.hom := by rw [← Over.w r]; infer_instance
  have hComp : Smooth (q.left ≫ P.hom) := by rw [Over.w]; infer_instance
  have hSmooth : Smooth P.hom := Smooth.of_comp_surjective q.left P.hom
  have hRed : IsReduced P.left := P.hom.isReduced_of_smooth
  have hGeomRed : GeometricallyReduced P.hom := geometricallyReduced_of_perfectField P.hom
  have hGeomIrrComp : GeometricallyIrreducible (q.left ≫ P.hom) := by rw [Over.w]; infer_instance
  have hGeomIrr : GeometricallyIrreducible P.hom :=
    GeometricallyIrreducible.of_comp_of_surjective q.left P.hom
  exact ⟨G, hProper, GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible P.hom,
    hq, hr⟩

/-- Smoothness of a composite lifts through an étale second factor. -/
theorem smooth_of_comp_etale_second_factor {X P Y : Scheme.{u}} (q : X ⟶ P) (r : P ⟶ Y)
    [Etale r] [Smooth (q ≫ r)] : Smooth q := by
  let f := q ≫ r
  let s : X ⟶ pullback f r := pullback.lift (𝟙 X) q (by simp [f])
  have hs : s ≫ pullback.fst f r = 𝟙 X := pullback.lift_fst _ _ _
  have hp : Etale (pullback.fst f r) := inferInstanceAs (Etale (pullback.fst (q ≫ r) r))
  have hsp : Etale (s ≫ pullback.fst f r) := by rw [hs]; infer_instance
  have hsEtale : Etale s := Etale.of_comp s (pullback.fst f r)
  have hSmooth : Smooth (pullback.snd f r) := inferInstanceAs (Smooth (pullback.snd (q ≫ r) r))
  rw [← show s ≫ pullback.snd f r = q from pullback.lift_snd _ _ _]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem closed_identity_fibre_projection {X : Over B} {A : AbelianVariety k}
    (f : X ⟶ A.toOver) : IsClosedImmersion (pullback.fst f η[A.toOver]).left := by
  have he : IsClosedImmersion η[A.toOver].left :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id A.toOver.hom A.zeroSection
      A.zeroSection_comp_toOver_hom
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((IsPullback.of_hasPullback f η[A.toOver]).map (Over.forget B)).flip he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- An étale Stein second factor and a geometrically connected first factor
turn a smooth abelian homomorphism of the required kernel dimension into
the ordinary quotient by the given abelian subvariety. -/
theorem exists_abelianQuotient_of_stein_factor [PerfectField k]
    {J C A : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left]
    (P : Over B) (q : J.toOver ⟶ P) [GeometricallyConnected q.left]
    (r : P ⟶ A.toOver) [IsFinite r.left] [Etale r.left]
    [IsMonHom (q ≫ r)] [Smooth (q ≫ r).left] (hKill : i ≫ (q ≫ r) = 1)
    (hDim : topologicalKrullDim (pullback (q ≫ r) η[A.toOver]).left ≤ C.dim) :
    ∃ (I : AbelianVariety k) (p : J.toOver ⟶ I.toOver) (_ : IsMonHom p),
      Surjective p.left ∧ IsPullback i (toUnit C.toOver) p η[I.toOver] := by
  have hSmoothComp : Smooth (q.left ≫ r.left) := inferInstanceAs (Smooth (q ≫ r).left)
  have hSmoothQ : Smooth q.left := smooth_of_comp_etale_second_factor q.left r.left
  obtain ⟨G, hp, hGI, hMonQ, hMonR⟩ := exists_abelianVariety_of_smooth_connected_finite_factor P q r
  let I : AbelianVariety k := ⟨P, G, hp, hGI⟩
  let q' : J.toOver ⟶ I.toOver := q
  let r' : I.toOver ⟶ A.toOver := r
  have hQ : IsMonHom q' := hMonQ
  have hR : IsMonHom r' := hMonR
  have hSep : IsSeparated I.toOver.hom := inferInstanceAs (IsSeparated P.hom)
  let u : C.toOver ⟶ U := toUnit C.toOver
  have hU : u.left = C.toOver.hom := by
    let h : C.toScheme ⟶ B := u.left
    have hw := u.w
    change h ≫ 𝟙 B = C.toOver.hom at hw
    rw [Category.comp_id] at hw
    exact hw
  have hUSmooth : Smooth u.left := hU.symm ▸ C.smooth
  have hConn : GeometricallyConnected u.left := hU.symm ▸ C.geometricallyConnected
  have hUEpi : EffectiveEpi u := inferInstance
  have hSmoothR : Smooth (pullback u u).hom := smooth_kernelPair_hom u
  have hRed : IsReduced (pullback u u).left := (pullback u u).hom.isReduced_of_smooth
  have hComm : (i ≫ q') ≫ r' = u ≫ η[A.toOver] := by
    rw [Category.assoc]
    exact hKill
  obtain ⟨a, ha, _⟩ := existsUnique_lift_connected_factor u r' (i ≫ q') η[A.toOver] hComm
  have hA : a = η[I.toOver] := by
    have hU1 : η[C.toOver] ≫ u = 𝟙 U := toUnit_unique _ _
    calc
      a = η[C.toOver] ≫ u ≫ a := by rw [← Category.assoc, hU1, Category.id_comp]
      _ = η[C.toOver] ≫ i ≫ q' := by rw [ha]
      _ = _ := by rw [← Category.assoc, IsMonHom.one_hom i, IsMonHom.one_hom q']
  have hKillQ : i ≫ q' = 1 := by rw [← ha, hA]; rfl
  let KQ := pullback q' η[I.toOver]
  let KF := pullback (q ≫ r) η[A.toOver]
  let jQ : KQ ⟶ J.toOver := pullback.fst q' η[I.toOver]
  let jF : KF ⟶ J.toOver := pullback.fst (q ≫ r) η[A.toOver]
  let eQ : KQ ⟶ U := pullback.snd q' η[I.toOver]
  have hFactor : jQ ≫ (q ≫ r) = eQ ≫ η[A.toOver] := by
    change jQ ≫ q' ≫ r' = _
    rw [← Category.assoc, show jQ ≫ q' = eQ ≫ η[I.toOver] from pullback.condition,
      Category.assoc, IsMonHom.one_hom r']
  let m : KQ ⟶ KF := pullback.lift jQ eQ hFactor
  have hM : m ≫ jF = jQ := pullback.lift_fst _ _ _
  have hJM : m.left ≫ jF.left = jQ.left := congrArg Over.Hom.left hM
  have hClosedQ : IsClosedImmersion jQ.left := closed_identity_fibre_projection q'
  have hClosedF : IsClosedImmersion jF.left := closed_identity_fibre_projection (q ≫ r)
  have hClosedComp : IsClosedImmersion (m.left ≫ jF.left) := hJM.symm ▸ hClosedQ
  have hClosedM : IsClosedImmersion m.left := IsClosedImmersion.of_comp_isClosedImmersion m.left jF.left
  have hDimQ : topologicalKrullDim KQ.left ≤ C.dim :=
    m.left.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans hDim
  have hConnK : ConnectedSpace KQ.left := by
    let cart := (IsPullback.of_hasPullback q' η[I.toOver]).map (Over.forget B)
    exact GeometricallyConnected.geometrically_connectedSpace (f := q'.left)
      η[I.toOver].left (pullback.fst q' η[I.toOver]).left (pullback.snd q' η[I.toOver]).left cart
  exact ⟨I, q', hQ, inferInstanceAs (Surjective q.left),
    isPullback_of_smooth_connected_kernel_dimension i q' hKillQ hDimQ⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_grpObj_of_descended_operations

#print axioms GonalityDensity.exists_grpObj_of_smooth_connected_finite_factor
#print axioms GonalityDensity.exists_abelianVariety_of_smooth_connected_finite_factor

#print axioms GonalityDensity.smooth_of_comp_etale_second_factor

#print axioms GonalityDensity.exists_abelianQuotient_of_stein_factor
