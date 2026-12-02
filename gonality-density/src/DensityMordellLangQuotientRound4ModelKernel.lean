import DensityMordellLangQuotientRound4ModelCertificate
import DensityMordellLangQuotientRound4KernelDescent

/-!
# Fppf kernel-pair descent for a structured scheme-map model
-/

open CategoryTheory Limits AlgebraicGeometry

namespace GonalityDensity

universe u

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {B : Scheme.{u}}

/-- A simultaneous model of a scheme and an fppf projection carries the
pulled-back relation as its kernel pair under an fpqc stage projection. -/
theorem SchemeMapStageModel.fppfKernelPair
    {c : Cone D} {t : D ⟶ (Functor.const I).obj B} {π : c.pt ⟶ B}
    {ht : ∀ i, c.π.app i ≫ t.app i = π}
    {R X : Over B} (p₁ p₂ : R ⟶ X) {P : Over c.pt}
    (q : (Over.pullback π).obj X ⟶ P) (M : SchemeMapStageModel c t π ht q)
    (hs : Surjective (c.π.app M.index)) (hf : Flat (c.π.app M.index))
    (hq : QuasiCompact (c.π.app M.index))
    (hFlat : Flat q.left) (hSurj : Surjective q.left) (hLFP : LocallyOfFinitePresentation q.left)
    (hK : IsKernelPair q ((Over.pullback π).map p₁) ((Over.pullback π).map p₂)) :
    Flat M.map.left ∧ Surjective M.map.left ∧ LocallyOfFinitePresentation M.map.left ∧
      IsKernelPair M.map ((Over.pullback (t.app M.index)).map p₁)
        ((Over.pullback (t.app M.index)).map p₂) :=
  @fppf_kernelPair_of_intermediateModel B (D.obj M.index) c.pt (t.app M.index)
    (c.π.app M.index) hs hf hq π (ht M.index) R X p₁ p₂ M.target P
    M.map q M.comparison M.comm hFlat hSurj hLFP hK

#print axioms SchemeMapStageModel.fppfKernelPair

end GonalityDensity
