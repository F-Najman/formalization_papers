import DensityPicardChartOpenDescent

/-!
# Affine fppf representatives of Picard sections

Every point of a testing scheme has an affine flat finitely presented
neighbourhood in the fppf topology on which the Picard section is the class
of an actual line bundle. The original test may be non-Noetherian.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pulling an fppf Picard section to a suitable affine fppf test through a
given point gives the class of an actual invertible sheaf. -/
theorem exists_affine_fppf_picard_representative_over_point
    {S X : Scheme.{u}} (f : X ⟶ S) {T : Over S}
    (z : (relativePicardFppfSheaf f).obj.obj (op T)) (t : T.left) :
    ∃ (A : Type u) (_ : CommRing A) (s : Spec (.of A) ⟶ S)
      (a : Over.mk s ⟶ T) (_ : Flat a.left) (_ : LocallyOfFinitePresentation a.left)
      (L : InvertibleSheaf (pullback s f)),
      t ∈ Set.range a.left ∧
        (relativePicardFppfSheaf f).obj.map a.op z =
          (relativePicardToFppfSheaf f).app (op (Over.mk s))
            (relativePicardAddPresheafMk f (op (Over.mk s)) (LineBundleClass.mk L)) := by
  let φ := relativePicardToFppfSheaf f
  let Q := Presheaf.imageSieve φ z
  have hQ : Q ∈ (Scheme.fppfTopology.over S) T :=
    Presheaf.imageSieve_mem (Scheme.fppfTopology.over S) φ z
  rw [GrothendieckTopology.mem_over_iff] at hQ
  have : Scheme.fppfPrecoverage.HasIsos := ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩
  change Sieve.overEquiv T Q ∈ Scheme.fppfPrecoverage.toGrothendieck T.left at hQ
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hQ
  obtain ⟨P, hP, hle⟩ := hQ
  obtain ⟨_, _, hp, ht⟩ := hP.1 t
  cases hp with
  | @of U g hg =>
    obtain ⟨x, hx⟩ := ht
    let b : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g
    have hb : Q b := (Sieve.overEquiv_iff Q g).mp (hle U g hg)
    have hbg : Flat g := (hP.2 hg).1
    have hbp : LocallyOfFinitePresentation g := (hP.2 hg).2
    obtain ⟨W, hW, hxW, _⟩ :=
      exists_isAffineOpen_mem_and_subset (X := U) (U := ⊤) (x := x) (Opens.mem_top _)
    let A := ↥Γ(U, W)
    let j : Spec (.of A) ⟶ U := hW.fromSpec
    let s : Spec (.of A) ⟶ S := j ≫ g ≫ T.hom
    let k : Over.mk s ⟶ Over.mk (g ≫ T.hom) := Over.homMk j rfl
    let a : Over.mk s ⟶ T := k ≫ b
    have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hW.fromSpec)
    have haF : Flat a.left := inferInstanceAs (Flat (j ≫ g))
    have haP : LocallyOfFinitePresentation a.left :=
      inferInstanceAs (LocallyOfFinitePresentation (j ≫ g))
    have hqa : Q a := Q.downward_closed hb k
    obtain ⟨c, hc⟩ := hqa
    obtain ⟨B, rfl⟩ := relativePicardAddPresheafMk_surjective f _ c
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective B
    refine ⟨A, inferInstance, s, a, haF, haP, L, ?_, hc.symm⟩
    have hr := hW.range_fromSpec
    obtain ⟨y, hy⟩ : x ∈ Set.range j := by
      change x ∈ Set.range hW.fromSpec
      rw [hr]
      exact hxW
    refine ⟨y, ?_⟩
    change g (j y) = t
    rw [hy]
    exact hx

#print axioms exists_affine_fppf_picard_representative_over_point

end
end GonalityDensity
