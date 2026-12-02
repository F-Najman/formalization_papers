import DensityMordellLangExternalAmple
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension

/-!
# Proper finite products and their external polarizations

Finite products over a field inherit properness and the summed
dimension bound. The product of positive external polarizations
is ample on that actual product scheme.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)

/-- The finite product is a binary product of its first factor and its tail. -/
def isLimit_consProduct {n : ℕ} (X : Fin (n + 1) → Over S) :
    IsLimit (BinaryFan.mk (Pi.π X 0) (Pi.lift (fun i : Fin n => Pi.π X i.succ))) := by
  let Y : Fin n → Over S := fun i => X i.succ
  let h : (∏ᶜ X) ⟶ X 0 := Pi.π X 0
  let t : (∏ᶜ X) ⟶ ∏ᶜ Y := Pi.lift fun i => Pi.π X i.succ
  change IsLimit (BinaryFan.mk h t)
  refine BinaryFan.isLimitMk
    (fun s => Pi.lift (fun i => Fin.cases s.fst (fun j => s.snd ≫ Pi.π Y j) i)) ?_ ?_ ?_
  · intro s
    exact Pi.lift_comp_π _ 0
  · intro s
    apply Pi.hom_ext
    intro i
    simp [t, Category.assoc]
  · intro s m h₁ h₂
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [h] using h₁
    · have hj := congrArg (fun z => z ≫ Pi.π Y j) h₂
      simpa [t, Category.assoc] using hj

set_option backward.isDefEq.respectTransparency false in
private theorem relativeDimensionLE_overField_iff {X : Scheme.{u}} (f : X ⟶ S) (d : ℕ) :
    RelativeDimensionLE d f ↔ topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
  have hp (x : S) : f ⁻¹' {x} = (Set.univ : Set X) := by
    ext y
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩
  have hDim (x : S) : topologicalKrullDim ((f : X → S) ⁻¹' {x}) = topologicalKrullDim X :=
    (congrArg (fun v : Set X => topologicalKrullDim v) (hp x)).trans
      (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  rw [relativeDimensionLE_iff_topologicalKrullDim_preimage_le]
  exact ⟨fun h => (hDim (Nonempty.some inferInstance)).symm ▸ h (Nonempty.some inferInstance),
    fun h x => hDim x ▸ h⟩

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the actual finite product, an external tensor product of
ample lines is ample, and the dimension is bounded by the sum. -/
theorem proper_dim_ample_external_prod {n : ℕ} (X : Fin n → Over S)
    (hX : ∀ i, IsProper (X i).hom) (d : Fin n → ℕ)
    (hDim : ∀ i, topologicalKrullDim (X i).left ≤ (d i : WithBot ℕ∞))
    (a : ∀ i, LineBundleClass (X i).left) (ha : ∀ i, (a i).IsAmple) :
    IsProper (∏ᶜ X).hom ∧
      topologicalKrullDim (∏ᶜ X).left ≤ ((∑ i, d i : ℕ) : WithBot ℕ∞) ∧
      (∏ i, LineBundleClass.pullback (Pi.π X i).left (a i)).IsAmple := by
  classical
  induction n with
  | zero =>
    let P := ∏ᶜ X
    have hTerminal : IsTerminal P := (isLimitEquivIsTerminalOfIsEmpty (Over S) _) (productIsProduct X)
    let e : P ≅ Over.mk (𝟙 S) := hTerminal.uniqueUpToIso Over.mkIdTerminal
    let e' := (Over.forget S).mapIso e
    have he' : e'.hom = P.hom := by
      change e.hom.left = _
      simpa using Over.w e.hom
    have hIso : IsIso P.hom := he' ▸ inferInstanceAs (IsIso e'.hom)
    have hProper : IsProper P.hom := inferInstance
    have hAffine : IsAffine P.left := IsAffine.of_isIso P.hom
    have hDim' : topologicalKrullDim P.left ≤ 0 := by
      rw [P.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
      exact topologicalKrullDim_zero_of_discreteTopology S
    exact ⟨hProper, by simpa using hDim', by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact LineBundleClass.isAmple_one⟩
  | succ n ih =>
    let Y : Fin n → Over S := fun i => X i.succ
    let Q := ∏ᶜ Y
    let P := ∏ᶜ X
    let H := X 0
    let p : P ⟶ H := Pi.π X 0
    let q : P ⟶ Q := Pi.lift fun i => Pi.π X i.succ
    let b : LineBundleClass Q.left := ∏ i, LineBundleClass.pullback (Pi.π Y i).left (a i.succ)
    have hPB : IsPullback p.left q.left H.hom Q.hom :=
      Over.isPullback_of_binaryFan_isLimit _ (isLimit_consProduct X)
    obtain ⟨hQ, hDimQ, hb⟩ := ih Y (fun i => hX i.succ) (fun i => d i.succ)
      (fun i => hDim i.succ) (fun i => a i.succ) (fun i => ha i.succ)
    have hH : IsProper H.hom := hX 0
    have hp : IsProper p.left := MorphismProperty.of_isPullback (P := @IsProper) hPB.flip hQ
    have hProper : IsProper P.hom := by
      rw [← Over.w p]
      infer_instance
    change IsProper P.hom ∧ topologicalKrullDim P.left ≤ _ ∧ _
    refine ⟨hProper, ?_, ?_⟩
    · have hRelQ : RelativeDimensionLE (∑ i : Fin n, d i.succ) Q.hom :=
        (relativeDimensionLE_overField_iff _ _).mpr hDimQ
      have hRelP : RelativeDimensionLE (∑ i : Fin n, d i.succ) p.left := by
        rw [← hPB.isoPullback_hom_fst]
        infer_instance
      have hRelH : RelativeDimensionLE (d 0) H.hom :=
        (relativeDimensionLE_overField_iff _ _).mpr (hDim 0)
      have hRel : RelativeDimensionLE (∑ i, d i) P.hom := by
        rw [← Over.w p, Fin.sum_univ_succ, add_comm]
        exact RelativeDimensionLE.comp p.left H.hom
      exact (relativeDimensionLE_overField_iff _ _).mp hRel
    · have hComp : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
      have hClass : (∏ i, LineBundleClass.pullback (Pi.π X i).left (a i)) =
          LineBundleClass.pullback p.left (a 0) * LineBundleClass.pullback q.left b := by
        rw [Fin.prod_univ_succ]
        congr 1
        change _ = (LineBundleClass.pullbackHom q.left) (∏ i, _)
        rw [map_prod]
        apply Finset.prod_congr rfl
        intro i _
        rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
        have hh : q ≫ Pi.π Y i = Pi.π X i.succ := Pi.lift_comp_π _ _
        rw [show q.left ≫ (Pi.π Y i).left = _ from congrArg Over.Hom.left hh]
      rw [hClass]
      exact isAmple_external_of_isPullback hPB (ha 0) hb

end
end GonalityDensity

#print axioms GonalityDensity.proper_dim_ample_external_prod
