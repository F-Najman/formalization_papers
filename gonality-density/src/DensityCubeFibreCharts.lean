import DensityCubeFibreTransport
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-! # Clopen propagation from the affine cube loci and a rational coordinate slice -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The underlying residue fibre at a rational point is trivial if the line bundle is
trivial on the entire coordinate slice over that rational point. -/
theorem mem_schemeTrivialFibreLocus_of_rational_slice
    {k : Type u} [Field k] {X Z A : Scheme.{u}} {q : X ⟶ Z}
    (r : Z ⟶ Spec (.of k)) (z : Spec (.of k) ⟶ Z) (hz : z ≫ r = 𝟙 _)
    {j : A ⟶ X} {v : A ⟶ Spec (.of k)} (H : IsPullback j v q z)
    (L : InvertibleSheaf X) (h : LineBundleClass.pullback j (LineBundleClass.mk L) = 1) :
    z (IsLocalRing.closedPoint k) ∈ schemeTrivialFibreLocus q L := by
  let p := IsLocalRing.closedPoint k
  let Hf := isPullback_fiberToSpecResidueField_of_isPullback H p
  have : IsIso (z.residueFieldMap p) := isIso_residueFieldMap_section hz p
  let d := pullback.map v ((Spec (.of k)).fromSpecResidueField p) q (Z.fromSpecResidueField (z p))
    j (Spec.map (z.residueFieldMap p)) z H.w.symm (by simp)
  have hd : d ≫ q.fiberι (z p) = v.fiberι p ≫ j := by
    simp [d, Scheme.Hom.fiberι, pullback.map]
  have hdIso : IsIso d := Hf.isIso_fst_of_isIso
  change LineBundleClass.pullback (q.fiberι (z p)) (LineBundleClass.mk L) = 1
  apply (pullback_eq_one_iff_of_isIso d _).mp
  rw [LineBundleClass.pullback_comp, hd, ← LineBundleClass.pullback_comp, h,
    LineBundleClass.pullback_one]

variable {X Z : Scheme.{u}} (q : X ⟶ Z) (L : InvertibleSheaf X)
    {I : Type u} (R : I → Type u) [∀ i, CommRing (R i)]
    (b : ∀ i, Spec (.of (R i)) ⟶ Z) [∀ i, IsOpenImmersion (b i)]

local notation "Xc" i => pullback q (b i)
local notation "vc" i => pullback.snd q (b i)
local notation "jc" i => pullback.fst q (b i)
local notation "Lc" i => (InvertibleSheaf.pullback (jc i)).obj L

theorem isOpen_of_openImmersion_cover (hCover : ⨆ i, (b i).opensRange = ⊤)
    (A : Set Z) (hA : ∀ i, IsOpen (b i ⁻¹' A)) : IsOpen A := by
  have he : A = ⋃ i, b i '' (b i ⁻¹' A) := by
    ext z
    constructor
    · intro hz
      have ht : z ∈ (⨆ i, (b i).opensRange) := by rw [hCover]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ht
      obtain ⟨t, ht⟩ := hi
      exact Set.mem_iUnion.mpr ⟨i, ⟨t, by change b i t ∈ A; rwa [ht], ht⟩⟩
    · intro hz
      obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp hz
      exact ht
  rw [he]
  exact isOpen_iUnion fun i ↦ (b i).isOpenMap _ (hA i)

private theorem chart_preimage_schemeTrivialFibreLocus (i : I) :
    letI : (Xc i).Over (Spec (.of (R i))) := ⟨vc i⟩
    b i ⁻¹' schemeTrivialFibreLocus q L = trivialInvertibleFibreLocus (R := R i) (Lc i) := by
  let : (Xc i).Over (Spec (.of (R i))) := ⟨vc i⟩
  rw [preimage_schemeTrivialFibreLocus_of_openImmersion (IsPullback.of_hasPullback q (b i)) L]
  ext p
  exact mem_schemeTrivialFibreLocus_iff_mem_affine (Lc i) p

/-- Local open and closed tests on genuine affine base charts give the global clopen
trivial-fibre locus of the original family. -/
theorem isClopen_schemeTrivialFibreLocus_of_affineCharts
    (hCover : ⨆ i, (b i).opensRange = ⊤)
    (hChart : ∀ i, letI : (Xc i).Over (Spec (.of (R i))) := ⟨vc i⟩
      IsClopen (trivialInvertibleFibreLocus (R := R i) (Lc i))) :
    IsClopen (schemeTrivialFibreLocus q L) := by
  have h (i : I) : IsClopen (b i ⁻¹' schemeTrivialFibreLocus q L) := by
    rw [chart_preimage_schemeTrivialFibreLocus q L R b i]
    exact hChart i
  refine ⟨?_, isOpen_of_openImmersion_cover R b hCover _ fun i ↦ (h i).2⟩
  apply isOpen_compl_iff.mp
  exact isOpen_of_openImmersion_cover R b hCover _ fun i ↦ (h i).1.isOpen_compl

#print axioms mem_schemeTrivialFibreLocus_of_rational_slice
#print axioms isClopen_schemeTrivialFibreLocus_of_affineCharts

end
end GonalityDensity
