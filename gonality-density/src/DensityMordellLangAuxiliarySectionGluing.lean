import DensityMordellLangGeneratingSectionRatios
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! # Gluing polynomial representatives of an auxiliary section -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u v

variable {X : Scheme.{u}} (F : X.Modules) (L : InvertibleSheaf X)
  {ι : Type v} (s : ι → Γ(L.obj, ⊤))

local notation "M" => F ⊗ L.obj

/-- Multiply an auxiliary section by each member of a family of sections
of the line bundle of denominators. -/
def auxiliarySectionTuple :
    Γ(F, ⊤) →ₗ[Γ(X, ⊤)] (ι → Γ(M, ⊤)) :=
  LinearMap.pi fun i ↦ F.tmulRight (s i)

/-- The global cross-multiplication relations between pairs of representatives. -/
def auxiliarySectionCompatibility :
    (ι → Γ(M, ⊤)) →ₗ[Γ(X, ⊤)] (ι × ι → Γ(M ⊗ L.obj, ⊤)) :=
  LinearMap.pi fun p ↦ ((F ⊗ L.obj).tmulRight (s p.2)).comp (LinearMap.proj p.1) -
    ((F ⊗ L.obj).tmulRight (s p.1)).comp (LinearMap.proj p.2)

private theorem restriction_trans {N : X.Modules} {U V W : X.Opens}
    (i : U ⟶ V) (j : V ⟶ W) (x : Γ(N,W)) :
    N.presheaf.map i.op (N.presheaf.map j.op x) = N.presheaf.map (i ≫ j).op x := by
  rw [← Functor.map_comp_apply, ← op_comp]

private theorem tmulRight_bijective_on_nonvanishing
    {U : X.Opens} {a : Γ(L.obj, ⊤)} (ha : U ≤ L.obj.nonvanishingLocus a) :
    Function.Bijective (F.tmulRight (L.obj.presheaf.map U.leTop.op a)) := by
  apply bijective_tmulRight
  intro W i
  rw [restriction_trans]
  have hw : W ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map W.leTop.op a) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (i.le.trans ha)
  exact ⟨injective_smul_of_le_nonvanishingLocus hw, surjective_smul_of_le_nonvanishingLocus hw⟩

private theorem eq_of_restrict_nonvanishing_cover (N : X.Modules)
    (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) {x y : Γ(N, ⊤)}
    (h : ∀ i, N.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op x =
      N.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf,N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun i ↦ L.obj.nonvanishingLocus (s i)) ⊤
    (fun i ↦ (L.obj.nonvanishingLocus (s i)).leTop) hCover.symm.le x y h

/-- Representatives on a generating cover determine their auxiliary
section uniquely. -/
theorem injective_auxiliarySectionTuple
    (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    Function.Injective (auxiliarySectionTuple F L s) := by
  intro x y he
  apply eq_of_restrict_nonvanishing_cover L s F hCover
  intro i
  apply (tmulRight_bijective_on_nonvanishing F L (a := s i) le_rfl).injective
  rw [← map_tmulRight, ← map_tmulRight]
  exact congrArg ((F ⊗ L.obj).presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op)
    (congrFun he i)

private theorem restrict_tmulRight_swap
    {U : X.Opens} (a b : Γ(L.obj, ⊤)) (ha : U ≤ L.obj.nonvanishingLocus a)
    (q : Γ(F,U)) :
    let aU := L.obj.presheaf.map U.leTop.op a
    let bU := L.obj.presheaf.map U.leTop.op b
    (F ⊗ L.obj).tmulRight bU (F.tmulRight aU q) = (F ⊗ L.obj).tmulRight aU (F.tmulRight bU q) := by
  dsimp only
  have hr : sectionRatio L a b ha • L.obj.presheaf.map U.leTop.op a =
      L.obj.presheaf.map U.leTop.op b := sectionRatio_smul L a b ha
  rw [← hr, tmulRight_smul, tmulRight_smul, LinearMap.map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The compatible representative tuples are exactly the tuples obtained
by multiplying a global auxiliary section by the denominator sections. -/
theorem auxiliarySectionTuple_range_eq_ker
    (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    (auxiliarySectionTuple F L s).range = (auxiliarySectionCompatibility F L s).ker := by
  classical
  let U (i : ι) := L.obj.nonvanishingLocus (s i)
  apply le_antisymm
  · intro p hp
    obtain ⟨q,rfl⟩ := hp
    rw [LinearMap.mem_ker]
    funext pair
    obtain ⟨a,b⟩ := pair
    change (F ⊗ L.obj).tmulRight (s b) (F.tmulRight (s a) q) -
      (F ⊗ L.obj).tmulRight (s a) (F.tmulRight (s b) q) = 0
    rw [sub_eq_zero]
    apply eq_of_restrict_nonvanishing_cover L s (M ⊗ L.obj) hCover
    intro i
    simp only [map_tmulRight]
    let r := sectionRatio L (s i) (s a) (U := U i) le_rfl
    have hr : r • L.obj.presheaf.map (U i).leTop.op (s i) =
        L.obj.presheaf.map (U i).leTop.op (s a) :=
      sectionRatio_smul L (s i) (s a) (U := U i) le_rfl
    rw [← hr, tmulRight_smul, LinearMap.map_smul, tmulRight_smul]
    exact congrArg (fun z : Γ(M ⊗ L.obj,U i) ↦ r • z)
      (restrict_tmulRight_swap F L (s i) (s b) (U := U i) le_rfl
        (F.presheaf.map (U i).leTop.op q))
  · intro p hp
    rw [LinearMap.mem_ker] at hp
    have hrel (i j : ι) : (F ⊗ L.obj).tmulRight (s j) (p i) = (F ⊗ L.obj).tmulRight (s i) (p j) := by
      exact sub_eq_zero.mp (congrFun hp (i,j))
    choose q hq using fun i ↦
      (tmulRight_bijective_on_nonvanishing F L (a := s i) le_rfl).surjective
        ((F ⊗ L.obj).presheaf.map (U i).leTop.op (p i))
    have hq' (i j : ι) :
        F.tmulRight (L.obj.presheaf.map (U i).leTop.op (s j)) (q i) =
          (F ⊗ L.obj).presheaf.map (U i).leTop.op (p j) := by
      apply (tmulRight_bijective_on_nonvanishing M L (a := s i) le_rfl).injective
      rw [← restrict_tmulRight_swap F L (s i) (s j) (U := U i) le_rfl, hq i,
        ← map_tmulRight, ← map_tmulRight, hrel i j]
    let N : TopCat.Sheaf AddCommGrpCat X := ⟨F.presheaf,F.isSheaf⟩
    have hCompat : TopCat.Presheaf.IsCompatible N.obj U q := by
      intro i j
      let V := U i ⊓ U j
      let a : V ⟶ U i := homOfLE inf_le_left
      let b : V ⟶ U j := homOfLE inf_le_right
      change F.presheaf.map a.op (q i) = F.presheaf.map b.op (q j)
      apply (tmulRight_bijective_on_nonvanishing F L (a := s j)
        (U := V) inf_le_right).injective
      have ha := congrArg ((F ⊗ L.obj).presheaf.map a.op) (hq' i j)
      have hb := congrArg ((F ⊗ L.obj).presheaf.map b.op) (hq' j j)
      simp only [map_tmulRight, restriction_trans] at ha hb
      exact ha.trans hb.symm
    obtain ⟨z,hz,_⟩ := N.existsUnique_gluing' U ⊤ (fun i ↦ (U i).leTop)
      hCover.symm.le q hCompat
    refine ⟨z,?_⟩
    funext j
    apply eq_of_restrict_nonvanishing_cover L s M hCover
    intro i
    change (F ⊗ L.obj).presheaf.map (U i).leTop.op (F.tmulRight (s j) z) = _
    rw [map_tmulRight]
    exact (congrArg (F.tmulRight (L.obj.presheaf.map (U i).leTop.op (s j))) (hz i)).trans (hq' i j)

/-- The kernel of the global compatibility map is the actual module of
auxiliary sections. The equivalence sends a section to its products with
the generating denominator sections. -/
noncomputable def auxiliarySectionCompatibilityKernelEquiv
    (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    Γ(F, ⊤) ≃ₗ[Γ(X, ⊤)] (auxiliarySectionCompatibility F L s).ker := by
  let f := (auxiliarySectionTuple F L s).codRestrict (auxiliarySectionCompatibility F L s).ker
    (fun q ↦ (auxiliarySectionTuple_range_eq_ker F L s hCover) ▸
      (show auxiliarySectionTuple F L s q ∈ (auxiliarySectionTuple F L s).range from ⟨q,rfl⟩))
  apply LinearEquiv.ofBijective f
  constructor
  · intro p q hpq
    exact injective_auxiliarySectionTuple F L s hCover (congrArg Subtype.val hpq)
  · intro p
    have hp : (p : ι → Γ(M, ⊤)) ∈ (auxiliarySectionTuple F L s).range :=
      (auxiliarySectionTuple_range_eq_ker F L s hCover).symm ▸ p.property
    obtain ⟨q,hq⟩ := hp
    exact ⟨q,Subtype.ext hq⟩

/-- Tensoring by one fixed global section is a morphism of sheaves. -/
def tensorByGlobalSection {N : X.Modules} (a : Γ(N, ⊤)) : F ⟶ F ⊗ N :=
  (ρ_ F).inv ≫ F ◁ N.unitHomEquiv.symm (N.sectionsEquivTop.symm a)

set_option backward.isDefEq.respectTransparency false in
/-- On every open, the sheaf morphism multiplies by the restriction of the
same global section. -/
theorem tensorByGlobalSection_app {N : X.Modules} (a : Γ(N, ⊤))
    (W : X.Opens) (x : Γ(F,W)) :
    (tensorByGlobalSection F a).app W x = F.tmulRight (N.presheaf.map W.leTop.op a) x := by
  let σ : 𝟙_ X.Modules ⟶ N := N.unitHomEquiv.symm (N.sectionsEquivTop.symm a)
  change ((ρ_ F).inv ≫ F ◁ σ).app W x = _
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    rightUnitor_inv_app_eq_tmulRight]
  refine (whiskerLeft_app_tmulRight F σ _ x).trans ?_
  have h1 : σ.app W (1 : Γ(X,W)) = N.presheaf.map W.leTop.op a := by
    have hh := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (N.sectionsEquivTop.symm a)
      (Opposite.op W) (1 : Γ(X,W))
    rw [PresheafOfModules.sections.eval, sectionsEquivTop_symm_val] at hh
    exact hh.trans (one_smul (X.ringCatSheaf.obj.obj (Opposite.op W)) _)
  rw [h1]

section SheafProducts

variable {α : Type u} (a : α → Γ(L.obj, ⊤))

/-- The family of sheaf morphisms to the twists of the auxiliary sheaf. -/
def auxiliarySectionTupleSheaf : F ⟶ ∏ᶜ (fun _ : α ↦ M) :=
  Limits.Pi.lift fun i ↦ tensorByGlobalSection F (a i)

/-- The cross-multiplication map on the product sheaf of representatives. -/
def auxiliarySectionCompatibilitySheaf :
    (∏ᶜ fun _ : α ↦ M) ⟶ ∏ᶜ (fun _ : α × α ↦ M ⊗ L.obj) :=
  Limits.Pi.lift fun p ↦
    Limits.Pi.π (fun _ : α ↦ M) p.1 ≫ tensorByGlobalSection M (a p.2) -
    Limits.Pi.π (fun _ : α ↦ M) p.2 ≫ tensorByGlobalSection M (a p.1)

theorem auxiliarySectionTupleSheaf_app_π (i : α) (W : X.Opens) (x : Γ(F,W)) :
    (auxiliarySectionTupleSheaf F L a ≫ Limits.Pi.π (fun _ : α ↦ M) i).app W x =
      F.tmulRight (L.obj.presheaf.map W.leTop.op (a i)) x := by
  rw [auxiliarySectionTupleSheaf, Limits.Pi.lift_comp_π, tensorByGlobalSection_app]

end SheafProducts

end
end GonalityDensity

#print axioms GonalityDensity.injective_auxiliarySectionTuple
#print axioms GonalityDensity.auxiliarySectionTuple_range_eq_ker

#print axioms GonalityDensity.auxiliarySectionCompatibilityKernelEquiv

#print axioms GonalityDensity.auxiliarySectionTupleSheaf_app_π
