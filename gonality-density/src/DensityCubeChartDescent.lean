import DensityCubeFibreCharts
import DensityCubeGluing
import DensityCubeAffineTriviality

/-! # Gluing the actual local trivializations over a cover by affine opens -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Chart

variable {X Z : Scheme.{u}} (q : X ⟶ Z) (U : Z.Opens) [IsAffine U.toScheme]

/-- The morphism from the spectrum of global functions of an affine chart to the base. -/
def cubeAffineChartBase : Spec (.of Γ(U.toScheme, ⊤)) ⟶ Z :=
  U.toScheme.isoSpec.inv ≫ U.ι

instance : IsOpenImmersion (cubeAffineChartBase U) := by
  unfold cubeAffineChartBase
  infer_instance

/-- The actual inverse image of a chart over the spectrum of the chart's global functions. -/
def cubeAffineChartProjection : (q ⁻¹ᵁ U).toScheme ⟶ Spec (.of Γ(U.toScheme, ⊤)) :=
  q ∣_ U ≫ U.toScheme.isoSpec.hom

theorem isPullback_cubeAffineChart :
    IsPullback (q ⁻¹ᵁ U).ι (cubeAffineChartProjection q U) q (cubeAffineChartBase U) :=
  (isPullback_morphismRestrict q U).flip.of_iso (.refl _) (.refl _) U.toScheme.isoSpec (.refl _)
    (by simp) (by simp [cubeAffineChartProjection]) (by simp) (by simp [cubeAffineChartBase])

theorem opensRange_cubeAffineChartBase :
    (cubeAffineChartBase U).opensRange = U := by
  ext z
  change z ∈ Set.range (U.toScheme.isoSpec.inv ≫ U.ι) ↔ z ∈ U
  constructor
  · rintro ⟨p, rfl⟩
    exact (U.toScheme.isoSpec.inv p).2
  · intro hz
    let u : U.toScheme := ⟨z, hz⟩
    let e := U.toScheme.isoSpec
    refine ⟨e.hom u, ?_⟩
    change U.ι (e.inv (e.hom u)) = z
    have he : e.inv (e.hom u) = u :=
      congrArg (fun f : U.toScheme ⟶ U.toScheme ↦ f u) e.hom_inv_id
    rw [he]
    rfl

end Chart

section Glue

variable {k : Type u} [Field k] {P X Z : Scheme.{u}} {q : X ⟶ Z}
    (π : P ⟶ Spec (.of k)) [IsProper π] [GeometricallyIntegral π] [Flat π]
    {p : X ⟶ P} {r : Z ⟶ Spec (.of k)} (H : IsPullback p q π r)
    (s : Z ⟶ X) (hs : s ≫ q = 𝟙 _) (L : InvertibleSheaf X)
    (hNorm : Nonempty ((Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ Z.Modules))
    {I : Type u} (U : I → Z.Opens) [∀ i, IsAffine (U i).toScheme]
    [∀ i, IsNoetherianRing Γ((U i).toScheme, ⊤)] [∀ i, IsReduced Γ((U i).toScheme, ⊤)]
    (hCover : ⨆ i, U i = ⊤)

local notation "ChartRing" i => Γ((U i).toScheme, ⊤)
local notation "BChart[" i "]" => cubeAffineChartBase (U i)
local notation "Xc" i => (q ⁻¹ᵁ U i).toScheme
local notation "qc" i => cubeAffineChartProjection q (U i)
local notation "jc" i => (q ⁻¹ᵁ U i).ι
local notation "Lc" i => (InvertibleSheaf.pullback (jc i)).obj L

include H s hs hNorm hCover in
set_option maxHeartbeats 13500000 in
/-- The geometric theorem of the cube glues over a connected base once the affine tests
are established on its actual open charts. The initial trivial fibre and normalization
are specified by scheme morphisms. -/
theorem nonempty_iso_unit_of_affineChartTests [PreconnectedSpace Z]
    (hProj : ∀ i, letI : (Xc i).Over (Spec (.of (ChartRing i))) := ⟨qc i⟩
      (Xc i).IsProjectiveOver (ChartRing i))
    (hOpen : ∀ i, letI : (Xc i).Over (Spec (.of (ChartRing i))) := ⟨qc i⟩
      IsOpen (trivialInvertibleFibreLocus (R := ChartRing i) (Lc i)))
    (z₀ : Z) (hz₀ : z₀ ∈ schemeTrivialFibreLocus q L) :
    Nonempty (L.obj ≅ 𝟙_ X.Modules) := by
  let T := schemeTrivialFibreLocus q L
  have hPre (i : I) :
      letI : (Xc i).Over (Spec (.of (ChartRing i))) := ⟨qc i⟩
      BChart[i] ⁻¹' T = trivialInvertibleFibreLocus (R := ChartRing i) (Lc i) := by
    let : (Xc i).Over (Spec (.of (ChartRing i))) := ⟨qc i⟩
    unfold T
    rw [preimage_schemeTrivialFibreLocus_of_openImmersion (isPullback_cubeAffineChart q (U i)) L]
    ext v
    exact mem_schemeTrivialFibreLocus_iff_mem_affine (Lc i) v
  have hf₁ : Flat q := MorphismProperty.of_isPullback (P := @Flat) H inferInstance
  have hg₁ : GeometricallyIntegral q := MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    H inferInstance
  have hP (i : I) : IsClopen (BChart[i] ⁻¹' T) := by
    let : (Xc i).Over (Spec (.of (ChartRing i))) := ⟨qc i⟩
    have : (Xc i).IsProjectiveOver (ChartRing i) := hProj i
    have Hc := isPullback_cubeAffineChart q (U i)
    have : Flat ((Xc i) ↘ Spec (.of (ChartRing i))) :=
      MorphismProperty.of_isPullback (P := @Flat) Hc hf₁
    have : GeometricallyIntegral ((Xc i) ↘ Spec (.of (ChartRing i))) :=
      MorphismProperty.of_isPullback (P := @GeometricallyIntegral) Hc hg₁
    have : IsSeparated (terminal.from (Xc i)) := by
      rw [← terminal.comp_from (qc i)]
      have : IsSeparated (qc i) := inferInstanceAs (IsSeparated ((Xc i) ↘ Spec (.of (ChartRing i))))
      infer_instance
    rw [hPre i]
    exact ⟨isClosed_trivialInvertibleFibreLocus_of_flat_projective (R := ChartRing i) (Lc i), hOpen i⟩
  have hCover' : ⨆ i, (BChart[i]).opensRange = ⊤ := by
    simpa only [opensRange_cubeAffineChartBase] using hCover
  have hClopen : IsClopen T :=
    ⟨isOpen_compl_iff.mp (isOpen_of_openImmersion_cover (fun i ↦ ChartRing i) (fun i ↦ BChart[i]) hCover' _ (fun i ↦ (hP i).1.isOpen_compl)),
      isOpen_of_openImmersion_cover (fun i ↦ ChartRing i) (fun i ↦ BChart[i]) hCover' T (fun i ↦ (hP i).2)⟩
  have hAll : T = Set.univ := hClopen.eq_univ ⟨z₀, hz₀⟩
  have hLoc (i : I) : Nonempty ((Scheme.Modules.pullback (jc i)).obj L.obj ≅ 𝟙_ (Xc i).Modules) := by
    let : (Xc i).Over (Spec (.of (ChartRing i))) := ⟨qc i⟩
    have : (Xc i).IsProjectiveOver (ChartRing i) := hProj i
    have Hc := isPullback_cubeAffineChart q (U i)
    have : Flat ((Xc i) ↘ Spec (.of (ChartRing i))) :=
      MorphismProperty.of_isPullback (P := @Flat) Hc hf₁
    have : GeometricallyIntegral ((Xc i) ↘ Spec (.of (ChartRing i))) :=
      MorphismProperty.of_isPullback (P := @GeometricallyIntegral) Hc hg₁
    have hp : IsProper ((Xc i) ↘ Spec (.of (ChartRing i))) := inferInstance
    have : CompactSpace (Xc i) := QuasiCompact.compactSpace_of_compactSpace ((Xc i) ↘ Spec (.of (ChartRing i)))
    have : IsSeparated (terminal.from (Xc i)) := by
      rw [← terminal.comp_from (qc i)]
      have : IsSeparated (qc i) := inferInstanceAs (IsSeparated ((Xc i) ↘ Spec (.of (ChartRing i))))
      infer_instance
    have hA (v : PrimeSpectrum (ChartRing i)) : v ∈ trivialInvertibleFibreLocus (R := ChartRing i) (Lc i) := by
      rw [← hPre i, hAll]
      trivial
    let 𝒰 := (Xc i).affineCover.finiteSubcover
    let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
    let W := fun j : 𝒰.I₀ ↦ (𝒰.f j).opensRange
    have hW (ss : Finset 𝒰.I₀) (hn : ss.Nonempty) : IsAffineOpen (ss.inf W) :=
      IsAffineOpen.finset_inf ss hn (fun j _ ↦ isAffineOpen_opensRange _)
    choose Vs hVs hLs using exists_localTrivialization_of_all_trivialFibres (Lc i) hA W hW 𝒰.iSup_opensRange
    have hCov : IsOpenCover Vs := by
      show (⨆ v, Vs v) = ⊤
      apply top_unique
      intro v _
      exact Opens.mem_iSup.mpr ⟨v, hVs v⟩
    let t := Hc.lift (BChart[i] ≫ s) (𝟙 _) (by simp [hs])
    have ht : t ≫ (qc i) = 𝟙 _ := Hc.lift_snd _ _ _
    have ht' : t ≫ (jc i) = BChart[i] ≫ s := Hc.lift_fst _ _ _
    have hBaseNorm : Nonempty ((Scheme.Modules.pullback t).obj (Lc i).obj ≅
        𝟙_ (Spec (.of (ChartRing i))).Modules) := by
      apply (LineBundleClass.mk_eq_one_iff (L := (InvertibleSheaf.pullback t).obj (Lc i))).mp
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
        ht', ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
        (LineBundleClass.mk_eq_one_iff (L := (InvertibleSheaf.pullback s).obj L)).mpr hNorm,
        LineBundleClass.pullback_one]
    exact nonempty_iso_unit_of_locallyTrivialProduct π (Hc.paste_horiz H) t ht (Lc i).obj
      Vs hCov hLs hBaseNorm
  exact nonempty_iso_unit_of_locallyTrivialProduct π H s hs L.obj U hCover hLoc hNorm

#print axioms isPullback_cubeAffineChart
#print axioms nonempty_iso_unit_of_affineChartTests

end Glue

end
end GonalityDensity
