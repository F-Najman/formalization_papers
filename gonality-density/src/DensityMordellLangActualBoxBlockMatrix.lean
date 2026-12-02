import DensityMordellLangActualBoxFunctionField
import DensityMordellLangBlockPolynomialRename

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube

namespace GonalityDensity

open MvPolynomial Finset Matrix
universe u v

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

set_option maxHeartbeats 2000000

/-- Inclusion of the parameter variables belonging to one factor in the
chosen ordering of all product parameters. -/
def boxParameterEmbedding {n N : ℕ} {r : Fin n → Type v}
    (index : Fin N ≃ (Σ i, r i)) (i : Fin n) : r i ↪ Fin N where
  toFun := fun j ↦ index.symm ⟨i,j⟩
  inj' := fun a b h ↦ by
    have hh := index.symm.injective h
    cases hh
    rfl

theorem mem_range_boxParameterEmbedding {n N : ℕ} {r : Fin n → Type v}
    (index : Fin N ≃ (Σ i, r i)) (i : Fin n) (j : Fin N) :
    j ∈ Set.range (boxParameterEmbedding index i) ↔ i = (index j).1 := by
  constructor
  · rintro ⟨l,rfl⟩
    change i = (index (index.symm ⟨i,l⟩)).1
    rw [Equiv.apply_symm_apply]
  · intro h
    refine ⟨h.symm ▸ (index j).2,?_⟩
    apply index.injective
    change index (index.symm ⟨i,h.symm ▸ (index j).2⟩) = index j
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext h
    subst i
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The factor interpolation polynomial has exactly the same value after
renaming its variables and evaluating in the actual product chart. -/
theorem reindexedBoxParameterMap_rename_factor {n N : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens)
    {r : Fin n → Type v} (index : Fin N ≃ (Σ i, r i))
    (f : ∀ i, MvPolynomial (r i) k →ₐ[k] Sec (X i).hom (U i))
    (i : Fin n) (P : MvPolynomial (r i) k) :
    reindexedBoxParameterMap X U index f (MvPolynomial.rename (boxParameterEmbedding index i) P) =
      boxFactorCoordinate X U i (f i P) := by
  let g := pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
    (finProductAffineBox_le X U i)
  have he : (reindexedBoxParameterMap X U index f).comp (MvPolynomial.rename (boxParameterEmbedding index i)) =
      g.comp (f i) := by
    apply MvPolynomial.algHom_ext
    intro l
    change reindexedBoxParameterMap X U index f ((MvPolynomial.rename (boxParameterEmbedding index i)) (MvPolynomial.X l)) =
      boxFactorCoordinate X U i (f i (MvPolynomial.X l))
    rw [MvPolynomial.rename_X,reindexedBoxParameterMap_X]
    rw [show index (boxParameterEmbedding index i l) = ⟨i,l⟩ from index.apply_symm_apply _]
  exact AlgHom.congr_fun he P

/-- Exact factor multiplication relations carry to the actual product
chart with the local denominator and entries renamed into their own blocks. -/
theorem reindexedBox_lift_matrix {n N : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens)
    {r : Fin n → Type v} (index : Fin N ≃ (Σ i, r i))
    (f : ∀ i, MvPolynomial (r i) k →ₐ[k] Sec (X i).hom (U i))
    {I σ : Fin n → Type u} [∀ i, Fintype (I i)]
    (v : ∀ i, I i → Sec (X i).hom (U i))
    (x : ∀ i, σ i → Sec (X i).hom (U i))
    (δ : ∀ i, MvPolynomial (r i) k)
    (M : ∀ i, σ i → Matrix (I i) (I i) (MvPolynomial (r i) k))
    (hM : ∀ i l j, f i (δ i) * (x i l * v i j) = ∑ a, f i (M i l a j) * v i a) :
    let g := reindexedBoxParameterMap X U index f
    let Δ := fun i ↦ MvPolynomial.rename (boxParameterEmbedding index i) (δ i)
    let T := fun i l a b ↦ MvPolynomial.rename (boxParameterEmbedding index i) (M i l a b)
    ∀ i l j, g (Δ i) * (boxFactorCoordinate X U i (x i l) * boxFactorCoordinate X U i (v i j)) =
      ∑ a, g (T i l a j) * boxFactorCoordinate X U i (v i a) := by
  intro g Δ T i l j
  simp only [g,Δ,T,reindexedBoxParameterMap_rename_factor]
  exact (by
    let F := pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
      (finProductAffineBox_le X U i)
    simpa only [map_mul,map_sum,F,boxFactorCoordinate] using congrArg F (hM i l j))

/-- After clearing the common polynomial denominator, a multiplication
relation in a selected generic field is already an exact relation in
its faithful affine coordinate ring. -/
theorem lift_matrix_descends_of_faithful_selected_field
    {R A K L I σ : Type*} [CommRing R] [CommRing A] [Field K] [Field L]
    [Algebra K L] [Fintype I] (f : R →+* A) (g : R →+* K)
    (j : A →+* L) (hj : Function.Injective j)
    (hcomm : ∀ a, j (f a) = algebraMap K L (g a))
    (v : I → A) (x : σ → A) (δ : R) (M : σ → Matrix I I R)
    (hM : ∀ l b, g δ • (j (x l) * j (v b)) =
      ∑ a, g (M l a b) • j (v a)) :
    ∀ l b, f δ * (x l * v b) = ∑ a, f (M l a b) * v a := by
  intro l b
  apply hj
  simpa only [map_mul,map_sum,hcomm,Algebra.smul_def] using hM l b

end GonalityDensity

#print axioms GonalityDensity.mem_range_boxParameterEmbedding
#print axioms GonalityDensity.reindexedBoxParameterMap_rename_factor
#print axioms GonalityDensity.reindexedBox_lift_matrix

#print axioms GonalityDensity.lift_matrix_descends_of_faithful_selected_field
