import Theorem11LiftedEmbedding
import Theorem11FibreAmplePencil

/-! # From closed-fibre section lifting to a finite relative pencil -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Theorem11
noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

local notation "f" => (X ↘ Spec (CommRingCat.of R))
local notation "p" => specialFiberι R f

set_option backward.isDefEq.respectTransparency false in
/-- A line bundle ample on the closed fibre, whose high-power sections lift
to the model, gives a finite relative pencil. -/
theorem exists_finite_pencil_of_eventually_surjective_sections (A : InvertibleSheaf X)
    (hA : (LineBundleClass.pullback p (LineBundleClass.mk A)).IsAmple)
    (bound : ℕ)
    (hLift : ∀ n > bound, Function.Surjective ((p).pullbackSections (TauCeti.tensorPow A n).obj ⊤)) :
    ∃ g : X ⟶ projectiveLine R, IsFinite g ∧ g.IsOver (Spec (.of R)) := by
  let k := IsLocalRing.ResidueField R
  let C := (specialFiber R f).left
  let c : C ⟶ Spec (.of k) := (specialFiber R f).hom
  let : C.Over (Spec (.of k)) := ⟨c⟩
  have hc := isPullback_specialFiber R f
  have : IsProper (C ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @IsProper) hc inferInstance
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hc inferInstance
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral _ _ _ hc
  have : IsNoetherian C := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (C ↘ Spec (.of k))
  have hdim : topologicalKrullDim C = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  obtain ⟨n, hn, L, hL, s, hcover, x, y, hx, hy⟩ :=
    exists_sections_of_ample_power k _ hA hdim bound
  let E : InvertibleSheaf X := TauCeti.tensorPow A n
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.obj := E.property
  let F := (InvertibleSheaf.pullback p).obj E
  have hF : LineBundleClass.mk L = LineBundleClass.mk F := by
    rw [hL, ← LineBundleClass.pullback_pow, ← LineBundleClass.mk_tensorPow,
      LineBundleClass.pullback_mk]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hF
  let e' : L.obj ≅ (Scheme.Modules.pullback p).obj E.obj :=
    e ≪≫ eqToIso (InvertibleSheaf.pullback_obj_obj p E)
  let j : C ⟶ X := p
  have hInvPull : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C
      ((Scheme.Modules.pullback j).obj E.obj) := by
    change TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C
      ((Scheme.Modules.pullback p).obj E.obj)
    rw [← InvertibleSheaf.pullback_obj_obj p E]
    exact F.property
  have hlift (i : Fin 2) : ∃ t : Γ(E.obj, ⊤),
      j.pullbackSections E.obj ⊤ t = e'.hom.app ⊤ (s i) := hLift n hn _
  choose t ht using hlift
  have hs (i : Fin 2) :
      j ⁻¹ᵁ (@Scheme.Modules.nonvanishingLocus X E.obj hInv ⊤ (t i)) =
        L.obj.nonvanishingLocus (s i) := by
    have hpre := @Scheme.Hom.nonvanishingLocus_pullbackSections X E.obj hInv C j ⊤ (t i)
    simp only [ht] at hpre
    exact hpre.symm.trans
      (@Scheme.Modules.nonvanishingLocus_hom_app C L.obj L.property _ hInvPull e' ⊤ (s i))
  refine exists_finite_pencil_of_lifted_sections E t hdim.le ?_ ?_
  · intro z
    obtain ⟨i, hi⟩ := hcover z
    refine ⟨i, ?_⟩
    change z ∈ j ⁻¹ᵁ (@Scheme.Modules.nonvanishingLocus X E.obj hInv ⊤ (t i))
    rwa [hs]
  · refine ⟨0, x, y, ?_, ?_⟩
    · change x ∈ j ⁻¹ᵁ (@Scheme.Modules.nonvanishingLocus X E.obj hInv ⊤ (t 0))
      rwa [hs]
    · change y ∉ j ⁻¹ᵁ (@Scheme.Modules.nonvanishingLocus X E.obj hInv ⊤ (t 0))
      rwa [hs]

#print axioms exists_finite_pencil_of_eventually_surjective_sections
end
end Theorem11
