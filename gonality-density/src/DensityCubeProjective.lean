import DensityCubeAffineProduct
import DensityCubeChartDescent

/-! # Triviality from the three actual coordinate faces of a projective cube -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k] {X Y Q Z : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} {pX : Q ⟶ X} {pY : Q ⟶ Y}
    [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g]
    (H : IsPullback pX pY f g)
    (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ g = 𝟙 _)
    (r : Z ⟶ Spec (.of k)) (z : Spec (.of k) ⟶ Z) (hz : z ≫ r = 𝟙 _)
    {I J : Type u} [Finite I] [Finite J] (U : I → X.Opens) (V : J → Y.Opens)
    (hUa : ∀ i, IsAffineOpen (U i)) (hVa : ∀ j, IsAffineOpen (V j))
    (hU : (⊤ : X.Opens) = ⨆ i, U i) (hV : (⊤ : Y.Opens) = ⨆ j, V j)
    (i₀ : I) (hi : Set.range x ⊆ U i₀) (j₀ : J) (hj : Set.range y ⊆ V j₀)

local notation "q" => pX ≫ f
local notation "C" => pullback (q) r
local notation "π" => pullback.snd (q) r
local notation "F1" => faceX H y hy
local notation "F2" => faceY H x hx
local notation "e1" => faceX_pr H y hy
local notation "e2" => faceY_pr H x hx
local notation "J1" => cubeBaseChangeMap r (F1) (e1)
local notation "J2" => cubeBaseChangeMap r (F2) (e2)

variable
    (hProjX : letI : X.Over (Spec (.of k)) := ⟨f⟩; X.IsProjectiveOver k)
    (hProjY : letI : Y.Over (Spec (.of k)) := ⟨g⟩; Y.IsProjectiveOver k)
    (hProjQ : @Scheme.IsProjectiveOver k _ Q ⟨pX ≫ f⟩)
    {B : Type u} (W : B → Z.Opens) [∀ b, IsAffine (W b).toScheme]
    [∀ b, IsNoetherianRing Γ((W b).toScheme, ⊤)] [∀ b, IsReduced Γ((W b).toScheme, ⊤)]
    (hW : ⨆ b, W b = ⊤)

include H hUa hVa hU hV hi hj hProjX hProjY hProjQ hW in
set_option maxHeartbeats 14000000 in
/-- The actual product line bundle is trivial if it is trivial on the three coordinate
faces through chosen rational points. The third factor can be any connected scheme over
the field furnished with reduced Noetherian affine charts. -/
theorem nonempty_iso_unit_projectiveProduct_of_threeFaces [PreconnectedSpace Z]
    (L : InvertibleSheaf (C))
    (h₁ : LineBundleClass.pullback (J1) (LineBundleClass.mk L) = 1)
    (h₂ : LineBundleClass.pullback (J2) (LineBundleClass.mk L) = 1)
    (h₃ : LineBundleClass.pullback (cubeRationalSlice (q) r z hz) (LineBundleClass.mk L) = 1) :
    Nonempty (L.obj ≅ 𝟙_ (C).Modules) := by
  let w := x ≫ (F1)
  have hw : w ≫ (q) = 𝟙 _ := by rw [Category.assoc, e1, hx]
  let s := cubeBaseChangedPoint r w hw
  have hs : s ≫ (π) = 𝟙 _ := cubeBaseChangedPoint_snd _ _ _
  have ht : s = cubeBaseChangedPoint r x hx ≫ (J1) := by
    apply pullback.hom_ext <;> simp [s, w]
  have hNorm : Nonempty ((Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ Z.Modules) := by
    apply (LineBundleClass.mk_eq_one_iff (L := (InvertibleSheaf.pullback s).obj L)).mp
    rw [← LineBundleClass.pullback_mk, ht, ← LineBundleClass.pullback_comp, h₁,
      LineBundleClass.pullback_one]
  let H₀ := IsPullback.of_hasPullback (q) r
  let : Q.Over (Spec (.of k)) := ⟨q⟩
  have : @Scheme.IsProjectiveOver k _ Q ⟨pX ≫ f⟩ := hProjQ
  have : IsProper (q) := inferInstanceAs (IsProper (Q ↘ Spec (.of k)))
  have : GeometricallyIntegral (q) := geometricallyIntegral_cubeProduct H
  have : Flat (q) := inferInstance
  have seed := mem_schemeTrivialFibreLocus_cubeRationalSlice (q) r z hz L h₃
  refine nonempty_iso_unit_of_affineChartTests (q) H₀ s hs L hNorm W hW ?_ ?_ _ seed
  · intro b
    let S := Γ((W b).toScheme, ⊤)
    let a := cubeAffineChartBase (W b) ≫ r
    let : Algebra k S := (Spec.preimage a).hom.toAlgebra
    have ha : Spec.algebraMap k S = a := by
      rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
    have HC : IsPullback (((π) ⁻¹ᵁ W b).ι ≫ pullback.fst (q) r)
        (cubeAffineChartProjection (π) (W b)) (q) (Spec.algebraMap k S) := by
      rw [ha]
      exact (isPullback_cubeAffineChart (π) (W b)).paste_horiz H₀
    let : (((π) ⁻¹ᵁ W b).toScheme).Over (Spec (.of S)) :=
      ⟨cubeAffineChartProjection (π) (W b)⟩
    exact isProjectiveOver_of_isPullbackSpecAlgebraMap (R := k) (S := S) HC
  · intro b
    let S := Γ((W b).toScheme, ⊤)
    let a := cubeAffineChartBase (W b) ≫ r
    let : Algebra k S := (Spec.preimage a).hom.toAlgebra
    have ha : Spec.algebraMap k S = a := by
      rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
    let A := ((π) ⁻¹ᵁ W b).toScheme
    let bA := ((π) ⁻¹ᵁ W b).ι
    let qA := cubeAffineChartProjection (π) (W b)
    let : A.Over (Spec (.of S)) := ⟨qA⟩
    let e := Spec.algebraMap k S
    let Qs := pullback (q) e
    let qs := pullback.snd (q) e
    let : Qs.Over (Spec (.of S)) := ⟨qs⟩
    let HC := isPullback_cubeAffineChart (π) (W b)
    have HC' : IsPullback (bA ≫ pullback.fst (q) r) qA (q) e := by
      dsimp only [e]
      rw [ha]
      exact HC.paste_horiz H₀
    let α : A ≅ Qs := HC'.isoPullback
    let Lc := (InvertibleSheaf.pullback bA).obj L
    let Ls := (InvertibleSheaf.pullback α.inv).obj Lc
    have hα : (α.inv ≫ bA) ≫ pullback.fst (q) r = pullback.fst (q) e := by
      rw [Category.assoc]
      exact HC'.isoPullback_inv_fst
    have hf1 : LineBundleClass.mk ((InvertibleSheaf.pullback
        (cubeBaseChangeMap e (F1) (e1))).obj Ls) = 1 := by
      let j := cubeBaseChangeMap e (F1) (e1)
      let H1 := isPullback_cubeBaseChangeMap r (F1) (e1)
      let d := H1.lift (j ≫ α.inv ≫ bA) (pullback.fst f e) (by
        exact (Category.assoc j (α.inv ≫ bA) (pullback.fst (q) r)).trans
          ((congrArg (j ≫ ·) hα).trans (cubeBaseChangeMap_fst e (F1) (e1))))
      have hd : d ≫ (J1) = j ≫ α.inv ≫ bA := H1.lift_fst _ _ _
      change LineBundleClass.mk ((InvertibleSheaf.pullback j).obj
        ((InvertibleSheaf.pullback α.inv).obj ((InvertibleSheaf.pullback bA).obj L))) = 1
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp α.inv,
        LineBundleClass.pullback_comp j, ← hd, ← LineBundleClass.pullback_comp, h₁,
        LineBundleClass.pullback_one]
    have hf2 : LineBundleClass.mk ((InvertibleSheaf.pullback
        (cubeBaseChangeMap e (F2) (e2))).obj Ls) = 1 := by
      let j := cubeBaseChangeMap e (F2) (e2)
      let H2 := isPullback_cubeBaseChangeMap r (F2) (e2)
      let d := H2.lift (j ≫ α.inv ≫ bA) (pullback.fst g e) (by
        exact (Category.assoc j (α.inv ≫ bA) (pullback.fst (q) r)).trans
          ((congrArg (j ≫ ·) hα).trans (cubeBaseChangeMap_fst e (F2) (e2))))
      have hd : d ≫ (J2) = j ≫ α.inv ≫ bA := H2.lift_fst _ _ _
      change LineBundleClass.mk ((InvertibleSheaf.pullback j).obj
        ((InvertibleSheaf.pullback α.inv).obj ((InvertibleSheaf.pullback bA).obj L))) = 1
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp α.inv,
        LineBundleClass.pullback_comp j, ← hd, ← LineBundleClass.pullback_comp, h₂,
        LineBundleClass.pullback_one]
    have hOpen := isOpen_trivialFibreLocus_affineProduct (R := S) H x hx y hy U V hUa hVa hU hV
      i₀ hi j₀ hj hProjX hProjY hProjQ Ls hf1 hf2
    have Hiso : IsPullback α.inv qs qA (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨HC'.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
    have hEq := preimage_schemeTrivialFibreLocus_of_openImmersion Hiso Lc
    have he : trivialInvertibleFibreLocus (R := S) Lc = trivialInvertibleFibreLocus (R := S) Ls := by
      ext p
      rw [← mem_schemeTrivialFibreLocus_iff_mem_affine, ← mem_schemeTrivialFibreLocus_iff_mem_affine]
      exact Set.ext_iff.mp hEq p
    exact he.symm ▸ hOpen

#print axioms nonempty_iso_unit_projectiveProduct_of_threeFaces

end
end GonalityDensity
