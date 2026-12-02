import DensityMordellLangExternalAmpleFinite
import DensityMordellLangIntegralProducts
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# Lower dimension of finite products over a field

Nonempty affine charts in irreducible factors have their full
dimensions. Their product is an open chart in the scheme product,
and its affine coordinate ring is their tensor product.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option linter.style.haveILetI false

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- Lower bound on the dimension of the actual fibre product of two
irreducible schemes locally of finite type over a field. -/
theorem sum_topologicalKrullDim_le_of_isPullback {X Y Z : Scheme.{u}}
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g)
    [IrreducibleSpace X] [IrreducibleSpace Y] [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim X + topologicalKrullDim Y ≤ topologicalKrullDim Z := by
  let x : X := Classical.choice inferInstance
  let y : Y := Classical.choice inferInstance
  obtain ⟨A, i, hi, a, α, hα, _, hA⟩ := f.exists_isOpenImmersion_finiteType x
  obtain ⟨B, j, hj, b, β, hβ, _, hB⟩ := g.exists_isOpenImmersion_finiteType y
  have ha : Nonempty (Spec A) := ⟨a⟩
  have hb : Nonempty (Spec B) := ⟨b⟩
  have hDimA : ringKrullDim A = topologicalKrullDim X :=
    (topologicalKrullDim_Spec A).symm.trans
      (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType f i.isOpenEmbedding)
  have hDimB : ringKrullDim B = topologicalKrullDim Y :=
    (topologicalKrullDim_Spec B).symm.trans
      (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType g j.isOpenEmbedding)
  letI : Algebra k A := α.hom.toAlgebra
  letI : Algebra k B := β.hom.toAlgebra
  have hFA : Algebra.FiniteType k A := hA
  have hFB : Algebra.FiniteType k B := hB
  have hNA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let i' : pullback (Spec.map α) (Spec.map β) ⟶ pullback f g :=
    pullback.map _ _ f g i j (𝟙 _) (by simpa using hα) (by simpa using hβ)
  have hi' : IsOpenImmersion i' := inferInstance
  have hBound : topologicalKrullDim (pullback (Spec.map α) (Spec.map β) : Scheme.{u}) ≤
      topologicalKrullDim (pullback f g : Scheme.{u}) :=
    i'.isOpenEmbedding.isInducing.topologicalKrullDim_le
  rw [h.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  apply le_trans ?_ hBound
  change topologicalKrullDim X + topologicalKrullDim Y ≤ topologicalKrullDim
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k B))) : Scheme.{u})
  rw [(pullbackSpecIso k A B).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_Spec]
  exact le_of_eq (by rw [ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType, hDimA, hDimB])

set_option backward.isDefEq.respectTransparency false in
/-- A finite product of geometrically integral schemes has dimension
at least the sum of the dimensions of the factors. -/
theorem sum_dim_le_actual_product {n : ℕ} (X : Fin n → Over S)
    (hX : ∀ i, IsProper (X i).hom) (hG : ∀ i, GeometricallyIntegral (X i).hom)
    (d : Fin n → ℕ) (hd : ∀ i, topologicalKrullDim (X i).left = (d i : WithBot ℕ∞)) :
    ((∑ i, d i : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (∏ᶜ X).left := by
  classical
  induction n with
  | zero =>
    have hP := geometricallyIntegral_finite_product_of_field X hG (fun i => Fin.elim0 i)
    have hI : IsIntegral (∏ᶜ X).left := GeometricallyIntegral.isIntegral_of_subsingleton (∏ᶜ X).hom
    have hNZ : Nonempty (IrreducibleCloseds (∏ᶜ X).left) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    unfold topologicalKrullDim
    exact Order.krullDim_nonneg
  | succ n ih =>
    let Y : Fin n → Over S := fun i => X i.succ
    let Q := ∏ᶜ Y
    let P := ∏ᶜ X
    let H := X 0
    have hY (i : Fin n) : IsProper (Y i).hom := hX i.succ
    have hYF (i : Fin n) : LocallyOfFinitePresentation (Y i).hom := by
      have : IsProper (Y i).hom := hY i
      rw [LocallyOfFinitePresentation.iff_locallyOfFiniteType]
      infer_instance
    have hQG := geometricallyIntegral_finite_product_of_field Y (fun i => hG i.succ) hYF
    have hQI : IsIntegral Q.left := GeometricallyIntegral.isIntegral_of_subsingleton Q.hom
    have hhG : GeometricallyIntegral H.hom := hG 0
    have hHI : IsIntegral H.left := GeometricallyIntegral.isIntegral_of_subsingleton H.hom
    have hHP : IsProper H.hom := hX 0
    have hProducts := Over.isClosedUnderFiniteProducts @IsProper (X := S)
    have hQP : IsProper Q.hom := (MorphismProperty.overObj @IsProper).prop_product hY
    let p : P ⟶ H := Pi.π X 0
    let q : P ⟶ Q := Pi.lift fun i => Pi.π X i.succ
    have hPB : IsPullback p.left q.left H.hom Q.hom :=
      Over.isPullback_of_binaryFan_isLimit _ (isLimit_consProduct X)
    have hLower := ih Y hY (fun i => hG i.succ) (fun i => d i.succ) (fun i => hd i.succ)
    change _ ≤ topologicalKrullDim P.left
    rw [Fin.sum_univ_succ, Nat.cast_add]
    exact (add_le_add (hd 0).ge hLower).trans (sum_topologicalKrullDim_le_of_isPullback hPB)

end
end GonalityDensity

#print axioms GonalityDensity.sum_topologicalKrullDim_le_of_isPullback
#print axioms GonalityDensity.sum_dim_le_actual_product
