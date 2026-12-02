import DensityCubeCechBaseChangeComponents

/-! # Naturality of affine Čech base change with respect to actual scheme maps -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ComplexShape
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ChangeOfRings

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Coefficient

variable {S : Type u} [CommRing S] {T : Type u} [TopologicalSpace T] {ι : Type u}
    {V W : ι → Opens T} (h : V = W)
    {P Q : (Opens T)ᵒᵖ ⥤ ModuleCat.{u} S} (φ : P ⟶ Q)

/-- A change of coefficients and a termwise equality of the cover induce an actual morphism
between the two ordinary Čech complexes. -/
def cechCoverAndCoefficientMap :
    (cechComplexFunctor V).obj P ⟶ (cechComplexFunctor W).obj Q :=
  (cechComplexFunctor V).map φ ≫ (eqToIso (congrArg (cechComplexFunctor (A := ModuleCat.{u} S)) h)).hom.app Q

private theorem cechTupleComponent_coverAndCoefficientMap (n : ℕ) (t : Fin (n + 1) → ι)
    (Z : Opens T) (hV : ∀ j, Z ≤ V (t j)) (hW : ∀ j, Z ≤ W (t j))
    (s : ((cechComplexFunctor V).obj P).X n) :
    cechTupleComponent W Q t Z hW (((cechCoverAndCoefficientMap h φ).f n).hom s) =
      (φ.app (op Z)).hom (cechTupleComponent V P t Z hV s) := by
  subst W
  let L := Pi.lift (fun j ↦ homOfLE (hV j))
  let i := (cechComplexFunctor V).map φ
  let πP := Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ V (a j)))) t
  let πQ := Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ V (a j)))) t
  have hEq : i.f n ≫ πQ ≫ Q.map L.op = (πP ≫ P.map L.op) ≫ φ.app (op Z) := by
    have hπ : i.f n ≫ πQ = πP ≫ φ.app (op (∏ᶜ fun j ↦ V (t j))) :=
      cechComplexFunctor_map_f_π V P φ n t
    rw [← Category.assoc (i.f n), hπ, Category.assoc, ← φ.naturality, Category.assoc]
  have ht := congrArg (fun f : ((cechComplexFunctor V).obj P).X n ⟶ Q.obj (op Z) ↦ f.hom s) hEq
  have hid : cechCoverAndCoefficientMap rfl φ = i := by
    simp only [cechCoverAndCoefficientMap, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Category.comp_id, i]
  rw [hid]
  exact ht

end Coefficient

section SchemeSquare

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y X' Y' : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [X'.Over (Spec (.of S))] [Y'.Over (Spec (.of S))]
    {a : X' ⟶ X} {b : Y' ⟶ Y}
    (ha : IsPullback a (X' ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (hb : IsPullback b (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R)) (Spec.algebraMap R S))
    (j : Y ⟶ X) (hj : j ≫ (X ↘ Spec (.of R)) = Y ↘ Spec (.of R))
    (j' : Y' ⟶ X') (hj' : j' ≫ (X' ↘ Spec (.of S)) = Y' ↘ Spec (.of S))
    (h : b ≫ j = j' ≫ a)
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hUY : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf (fun i ↦ j ⁻¹ᵁ U i)))

local notation "PB" f => Scheme.Modules.pullback f
local notation "F" => ModuleCat.extendScalars (algebraMap R S)
local notation "P" x => (sectionsBasePresheafFunctor R).obj x
local notation "Q" x => (sectionsBasePresheafFunctor S).obj x

/-- The coefficient comparison between the iterated pullbacks around a commutative square. -/
def cubePullbackSquareIso :
    (PB b).obj ((PB j).obj M) ≅ (PB j').obj ((PB a).obj M) :=
  (pullbackComp b j).app M ≪≫ (pullbackCongr h).app M ≪≫ ((pullbackComp j' a).app M).symm

include h in
private theorem cubePullbackSquare_preimages (V : X.Opens) :
    b ⁻¹ᵁ j ⁻¹ᵁ V = j' ⁻¹ᵁ a ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h]

omit [M.IsQuasicoherent] in
private theorem cubePullbackSquareIso_hom_app (V : X.Opens) (W : Y'.Opens)
    (hW : W ≤ j' ⁻¹ᵁ a ⁻¹ᵁ V) (s : Γ(M,V)) :
    (cubePullbackSquareIso j j' h M).hom.app W
        (b.pullbackSectionsLE ((PB j).obj M) (j ⁻¹ᵁ V) W
          (by rwa [cubePullbackSquare_preimages j j' h V])
          (j.pullbackSectionsLE M V (j ⁻¹ᵁ V) le_rfl s)) =
      j'.pullbackSectionsLE ((PB a).obj M) (a ⁻¹ᵁ V) W hW
        (a.pullbackSectionsLE M V (a ⁻¹ᵁ V) le_rfl s) := by
  have hW' : W ≤ b ⁻¹ᵁ j ⁻¹ᵁ V := by rwa [cubePullbackSquare_preimages j j' h V]
  have h₁ := Scheme.Hom.pullbackSectionsLE_comp_hom j M V b (j ⁻¹ᵁ V) le_rfl hW' s
  have h₂ := Scheme.Hom.pullbackSectionsLE_congr (b ≫ j) M V W
    (show W ≤ (b ≫ j) ⁻¹ᵁ V from hW') h s
  have h₃ := Scheme.Hom.pullbackSectionsLE_comp a M V j' (a ⁻¹ᵁ V) le_rfl hW s
  change ((pullbackComp j' a).inv.app M).app W (((pullbackCongr h).hom.app M).app W
    (((pullbackComp b j).hom.app M).app W _)) = _
  exact (congrArg (fun z ↦ ((pullbackComp j' a).inv.app M).app W
    (((pullbackCongr h).hom.app M).app W z)) h₁).trans
      ((congrArg _ h₂).trans h₃)

set_option maxHeartbeats 6500000 in
/-- Changing the coefficient ring commutes with pulling back a line-bundle cochain along
a morphism over the base. Both horizontal arrows act by literal pullback on sections. -/
theorem cechComplexBaseChangeIso_natural_fullCubeCechPullback :
    let α := cechComplexBaseChangeIso ha U M hU
    let β := cechComplexBaseChangeIso hb (fun i ↦ j ⁻¹ᵁ U i) ((PB j).obj M) hUY
    let γ := cechCoverAndCoefficientMap
      (funext fun i ↦ cubePullbackSquare_preimages j j' h (U i))
      ((sectionsBasePresheafFunctor S).map (cubePullbackSquareIso j j' h M).hom)
    ((F).mapHomologicalComplex (.up ℕ)).map (fullCubeCechPullback j hj M U) ≫ β.hom ≫ γ =
      α.hom ≫ fullCubeCechPullback j' hj' ((PB a).obj M) (fun i ↦ a ⁻¹ᵁ U i) := by
  dsimp only
  ext n : 1
  apply ModuleCat.ExtendScalars.hom_ext
  intro s
  apply cechTupleComponent_ext
  intro t
  let V := ∏ᶜ fun i ↦ U (t i)
  let hV : ∀ i, V ≤ U (t i) := fun i ↦ leOfHom (Pi.π _ i)
  let W := ∏ᶜ fun i ↦ j' ⁻¹ᵁ a ⁻¹ᵁ U (t i)
  let hW : W ≤ j' ⁻¹ᵁ a ⁻¹ᵁ V := by
    dsimp only [V, W]
    rw [a.preimage_finite_product, j'.preimage_finite_product]
  let hW' : W ≤ b ⁻¹ᵁ j ⁻¹ᵁ V := by
    rw [cubePullbackSquare_preimages j j' h V]
    exact hW
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  rw [cechTupleComponent_coverAndCoefficientMap _ _ _ _ _ (fun i ↦
    hW'.trans (Set.preimage_mono (Set.preimage_mono (hV i))))]
  change _ = cechTupleComponent _ _ t W _ _
  have hL₁ := cechTupleComponent_baseChange_tmul hb ((PB j).obj M) (fun i ↦ j ⁻¹ᵁ U i)
    hUY n t (j ⁻¹ᵁ V) (fun i ↦ Set.preimage_mono (hV i)) W hW' 1
    (((fullCubeCechPullback j hj M U).f n).hom s)
  have hL₂ := cechTupleComponent_fullCubeCechPullback j hj M U n t V hV (j ⁻¹ᵁ V) le_rfl s
  have hR₁ := cechTupleComponent_fullCubeCechPullback j' hj' ((PB a).obj M) (fun i ↦ a ⁻¹ᵁ U i)
    n t (a ⁻¹ᵁ V) (fun i ↦ Set.preimage_mono (hV i)) W hW
    (((cechComplexBaseChangeIso ha U M hU).hom.f n).hom ((1 : S) ⊗ₜ[R, algebraMap R S] s))
  have hR₂ := cechTupleComponent_baseChange_tmul ha M U hU n t V hV (a ⁻¹ᵁ V) le_rfl 1 s
  rw [scalePresheaf_one] at hL₁ hR₂
  have hTmul : (((F).mapHomologicalComplex (.up ℕ)).map (fullCubeCechPullback j hj M U)).f n
      ((1 : S) ⊗ₜ[R, algebraMap R S] s) = (1 : S) ⊗ₜ[R, algebraMap R S]
        (((fullCubeCechPullback j hj M U).f n).hom s) :=
    ModuleCat.ExtendScalars.map_tmul _ _ _ _
  erw [hTmul]
  refine (congrArg _ hL₁).trans (Eq.trans ?_ hR₁.symm)
  rw [hL₂, hR₂]
  exact cubePullbackSquareIso_hom_app j j' h M V W hW (cechTupleComponent U (P M) t V hV s)

#print axioms cechComplexBaseChangeIso_natural_fullCubeCechPullback

end SchemeSquare

end
end GonalityDensity
