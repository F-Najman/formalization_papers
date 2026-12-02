import DensityMordellLangAbelianQuotient
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Identifying the quotient by the connected kernel

Once an abelian image of a complement construction is available, a smooth
connected kernel of the appropriate dimension identifies the ordinary quotient.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- If a homomorphism kills an abelian subvariety and its kernel is smooth,
connected and of at most the dimension of the subvariety, the subvariety is
the scheme-theoretic kernel. -/
theorem isPullback_of_smooth_connected_kernel_hom_dimension {J C A : AbelianVariety k}
    (i : C.toOver ⟶ J.toOver) [IsClosedImmersion i.left]
    (q : J.toOver ⟶ A.toOver) (hKill : i ≫ q = 1)
    [Smooth (pullback q η[A.toOver]).hom] [ConnectedSpace (pullback q η[A.toOver]).left]
    (hDim : topologicalKrullDim (pullback q η[A.toOver]).left ≤ C.dim) :
    IsPullback i (toUnit C.toOver) q η[A.toOver] := by
  have hFin : C.dim ≠ ⊤ := topologicalKrullDim_ne_top_of_locallyOfFiniteType C.toOver.hom
  let K := pullback q η[A.toOver]
  let j : K ⟶ J.toOver := pullback.fst q η[A.toOver]
  let e : K ⟶ 𝟙_ (Over B) := pullback.snd q η[A.toOver]
  have hSquare : IsPullback j e q η[A.toOver] := IsPullback.of_hasPullback _ _
  have hj : IsClosedImmersion η[A.toOver].left :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id A.toOver.hom A.zeroSection
      A.zeroSection_comp_toOver_hom
  have hCart := hSquare.map (Over.forget B)
  have hjClosed : IsClosedImmersion j.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hCart.flip hj
  have hRed : IsReduced K.left := K.hom.isReduced_of_smooth
  have hIrr : IrreducibleSpace K.left := Smooth.irreducibleSpace_of_connectedSpace K.hom
  have hKill' : i ≫ q = toUnit C.toOver ≫ η[A.toOver] := hKill
  let m : C.toOver ⟶ K := pullback.lift i (toUnit C.toOver) hKill'
  have hm : m ≫ j = i := pullback.lift_fst _ _ _
  have hComp : m.left ≫ j.left = i.left := congrArg Over.Hom.left hm
  have hCompClosed : IsClosedImmersion (m.left ≫ j.left) := hComp.symm ▸ inferInstanceAs (IsClosedImmersion i.left)
  have hMClosed : IsClosedImmersion m.left := IsClosedImmersion.of_comp_isClosedImmersion _ j.left
  have hSurj : Surjective m.left := by
    constructor
    by_contra h
    have hd : ¬ DenseRange m.left := by
      intro hDense
      apply h
      exact Set.range_eq_univ.mp (m.left.isClosedEmbedding.isClosed_range.closure_eq.symm.trans hDense.closure_eq)
    exact (m.left.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_lt hd hFin).not_ge hDim
  have hIso : IsIso m.left := isIso_of_isClosedImmersion_of_surjective m.left
  have : IsIso ((Over.forget B).map m) := inferInstanceAs (IsIso m.left)
  have : IsIso m := isIso_of_reflects_iso m (Over.forget B)
  exact IsPullback.of_iso_pullback ⟨hKill'⟩ (asIso m) hm (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- A smooth homomorphism satisfies the smooth-fibre hypothesis in the
connected-kernel criterion. -/
theorem isPullback_of_smooth_connected_kernel_dimension {J C A : AbelianVariety k}
    (i : C.toOver ⟶ J.toOver) [IsClosedImmersion i.left]
    (q : J.toOver ⟶ A.toOver) [Smooth q.left] (hKill : i ≫ q = 1)
    [ConnectedSpace (pullback q η[A.toOver]).left]
    (hDim : topologicalKrullDim (pullback q η[A.toOver]).left ≤ C.dim) :
    IsPullback i (toUnit C.toOver) q η[A.toOver] := by
  let K := pullback q η[A.toOver]
  let j : K ⟶ J.toOver := pullback.fst q η[A.toOver]
  let e : K ⟶ 𝟙_ (Over B) := pullback.snd q η[A.toOver]
  have hSquare : IsPullback j e q η[A.toOver] := IsPullback.of_hasPullback _ _
  have hCart := hSquare.map (Over.forget B)
  have hESmooth : Smooth e.left :=
    MorphismProperty.of_isPullback (P := @Smooth) hCart (inferInstanceAs (Smooth q.left))
  have hHom : e.left = K.hom := by
    let h : K.left ⟶ B := e.left
    have hw := e.w
    change h ≫ 𝟙 B = K.hom at hw
    rw [Category.comp_id] at hw
    exact hw
  have : Smooth (pullback q η[A.toOver]).hom := hHom ▸ hESmooth
  exact isPullback_of_smooth_connected_kernel_hom_dimension i q hKill hDim

/-- If an abelian-image construction supplies a smooth surjective homomorphism
whose connected kernel has the dimension of the killed abelian subvariety, it
supplies the ordinary scheme-theoretic quotient used in Mordell–Lang. -/
theorem abelianSubvarietySchemeQuotients_of_smooth_connected_kernels
    (hHom : ∀ (J C : AbelianVariety k) (i : C.toOver ⟶ J.toOver),
      IsMonHom i → IsClosedImmersion i.left →
      ∃ (A : AbelianVariety k) (q : J.toOver ⟶ A.toOver) (_ : IsMonHom q),
        Surjective q.left ∧ Smooth q.left ∧ i ≫ q = 1 ∧
        ConnectedSpace (pullback q η[A.toOver]).left ∧
        topologicalKrullDim (pullback q η[A.toOver]).left ≤ C.dim) :
    AbelianSubvarietySchemeQuotients k := by
  intro J C i hMon hClosed
  obtain ⟨A, q, hq, hSurj, hSmooth, hKill, hConn, hDim⟩ := hHom J C i hMon hClosed
  exact ⟨A, q, hq, hSurj, isPullback_of_smooth_connected_kernel_dimension i q hKill hDim⟩

end
end GonalityDensity

#print axioms GonalityDensity.isPullback_of_smooth_connected_kernel_hom_dimension
#print axioms GonalityDensity.isPullback_of_smooth_connected_kernel_dimension

#print axioms GonalityDensity.abelianSubvarietySchemeQuotients_of_smooth_connected_kernels
