import DensityMordellLangExternalTensorSections
import DensityMordellLangExternalAmple
import DensityMordellLangExternalAmpleFinite
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open scoped TensorProduct
open AlgebraicGeometry.Cube

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

private abbrev fieldTensorTailProjection {n : ℕ} (X : Fin (n + 1) → Over B) :
    (∏ᶜ X) ⟶ ∏ᶜ (fun i : Fin n => X i.succ) :=
  Pi.lift fun i => Pi.π X i.succ

/-- The factor box inside the actual scheme-theoretic finite product. -/
def finProductAffineBox : (n : ℕ) → (X : Fin n → Over B) →
    (∀ i, (X i).left.Opens) → (∏ᶜ X).left.Opens
  | 0, _, _ => ⊤
  | n + 1, X, U => box (Pi.π X 0).left (fieldTensorTailProjection X).left (U 0)
      (finProductAffineBox n (fun i => X i.succ) (fun i => U i.succ))

/-- The ordered iterated tensor algebra of the selected fields or chart rings. -/
def finFieldTensor (k : Type u) [Field k] :
    (n : ℕ) → (Fin n → CommAlgCat.{u} k) → CommAlgCat.{u} k
  | 0, _ => CommAlgCat.of k k
  | n + 1, A => A 0 ⊗ finFieldTensor k n (fun i => A i.succ)

set_option backward.isDefEq.respectTransparency false in
theorem finProductAffineBox_le {n : ℕ} (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens)
    (i : Fin n) : finProductAffineBox n X U ≤ (Pi.π X i).left ⁻¹ᵁ U i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · exact box_le_fst _ _ _ _
    · let q := fieldTensorTailProjection X
      let Y : Fin n → Over B := fun i => X i.succ
      have hh := ih Y (fun i => U i.succ) i
      have he : q.left ≫ (Pi.π Y i).left = (Pi.π X i.succ).left := by
        rw [← Over.comp_left, Pi.lift_comp_π]
      rw [← he, Scheme.Hom.comp_preimage]
      exact (box_le_snd _ _ _ _).trans (Set.preimage_mono hh)

/-- The inclusion of one factor into the ordered tensor algebra. -/
def finFieldTensorInclude (k : Type u) [Field k] :
    (n : ℕ) → (A : Fin n → CommAlgCat.{u} k) → (i : Fin n) → A i →ₐ[k] finFieldTensor k n A
  | 0, _, i => Fin.elim0 i
  | n + 1, A, i =>
    Fin.cases
      (show A 0 →ₐ[k] (A 0 ⊗[k] finFieldTensor k n (fun j => A j.succ)) from
        Algebra.TensorProduct.includeLeft)
      (fun j => (Algebra.TensorProduct.includeRight (R := k) (A := A 0)).comp
        (finFieldTensorInclude k n (fun j => A j.succ) j)) i

set_option backward.isDefEq.respectTransparency false in
/-- Sections on a product box inject into the tensor of any injective
factor presentations, in particular the tensor of the factor function fields. -/
theorem exists_injective_finProductAffineBox_to_tensor_factorwise (n : ℕ) (X : Fin n → Over B)
    (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (K : Fin n → CommAlgCat.{u} k)
    (ρ : ∀ i, Sec (X i).hom (U i) →ₐ[k] K i) (hρ : ∀ i, Function.Injective (ρ i)) :
    IsAffineOpen (finProductAffineBox n X U) ∧
      ∃ ρBox : Sec (∏ᶜ X).hom (finProductAffineBox n X U) →ₐ[k] finFieldTensor k n K,
        Function.Injective ρBox ∧
        ∀ i a, ρBox (pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
          (finProductAffineBox_le X U i) a) = finFieldTensorInclude k n K i (ρ i a) := by
  induction n with
  | zero =>
    let W := ∏ᶜ X
    have hT : IsTerminal W := (isLimitEquivIsTerminalOfIsEmpty (Over B) _) (productIsProduct X)
    let e := (Over.forget B).mapIso (hT.uniqueUpToIso Over.mkIdTerminal)
    have he : e.hom = W.hom := by
      change ((hT.uniqueUpToIso Over.mkIdTerminal).hom).left = _
      simpa using Over.w (hT.uniqueUpToIso Over.mkIdTerminal).hom
    have : IsIso W.hom := he ▸ inferInstanceAs (IsIso e.hom)
    have : IsAffine W.left := IsAffine.of_isIso W.hom
    refine ⟨isAffineOpen_top W.left, ?_⟩
    let A := Sec W.hom (⊤ : W.left.Opens)
    let f : k →ₐ[k] A := Algebra.ofId k A
    have hf : Function.Bijective f := by
      change Function.Bijective (structMap W.hom (⊤ : W.left.Opens))
      rw [structMap, show W.hom.appLE ⊤ ⊤ (by simp) = W.hom.appTop from
        Scheme.Hom.appLE_eq_app W.hom]
      exact ConcreteCategory.bijective_of_isIso _
    let z := AlgEquiv.ofBijective f hf
    exact ⟨z.symm.toAlgHom, z.symm.injective, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let A := X 0
    let Y : Fin n → Over B := fun i => X i.succ
    let C := ∏ᶜ Y
    let W := ∏ᶜ X
    let p : W ⟶ A := Pi.π X 0
    let q : W ⟶ C := fieldTensorTailProjection X
    let V := finProductAffineBox n Y (fun i => U i.succ)
    obtain ⟨hV, z, hz, hPres⟩ := ih Y (fun i => U i.succ) (fun i => hU i.succ)
      (fun i => K i.succ) (fun i => ρ i.succ) (fun i => hρ i.succ)
    have hPB : IsPullback p.left q.left A.hom C.hom :=
      Over.isPullback_of_binaryFan_isLimit _ (isLimit_consProduct X)
    let O := box p.left q.left (U 0) V
    have hO : IsAffineOpen O := isAffineOpen_inf_preimages_of_isPullback hPB (hU 0) hV
    refine ⟨hO, ?_⟩
    let f := kunneth hPB.w (U 0) V O le_rfl
    have hf : Function.Bijective f := kunneth_bijective hPB (hU 0) hV O rfl
    let g := AlgEquiv.ofBijective f hf
    let a := Algebra.TensorProduct.map (ρ 0) z
    have ha : Function.Injective a :=
      TensorProduct.map_injective_of_flat_flat (ρ 0).toLinearMap z.toLinearMap (hρ 0) hz
    have hw : p.left ≫ A.hom = W.hom := Over.w p
    let eB : Sec W.hom O ≃ₐ[k] Sec (p.left ≫ A.hom) O :=
      { RingEquiv.refl Γ(W.left, O) with
        commutes' := fun r => congrArg (fun m => structMap m O r) hw.symm }
    let ρBox : Sec W.hom O →ₐ[k] (K 0 ⊗[k] finFieldTensor k n (fun i => K i.succ)) :=
      a.comp (g.symm.toAlgHom.comp eB.toAlgHom)
    refine ⟨ρBox, ha.comp (g.symm.injective.comp eB.injective), ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro r
      have hF : f (r ⊗ₜ[k] (1 : Sec C.hom V)) =
          eB (pullA A.hom W.hom p.left hw (finProductAffineBox_le X U 0) r) := by
        rw [kunneth_tmul, map_one, mul_one]
        rfl
      have hf' : g.symm (eB (pullA A.hom W.hom p.left hw (finProductAffineBox_le X U 0) r)) =
          r ⊗ₜ[k] (1 : Sec C.hom V) := g.symm_apply_eq.mpr hF.symm
      change a (g.symm (eB (pullA A.hom W.hom p.left hw (finProductAffineBox_le X U 0) r))) = _
      rw [hf', Algebra.TensorProduct.map_tmul, map_one]
      rfl
    · intro r
      let π := (Pi.π Y i).left
      let hπ := finProductAffineBox_le Y (fun i => U i.succ) i
      let v := pullA (X i.succ).hom C.hom π (Over.w (Pi.π Y i)) hπ r
      have he : q.left ≫ π = (Pi.π X i.succ).left := by
        rw [← Over.comp_left, Pi.lift_comp_π]
      have hF : f ((1 : Sec A.hom (U 0)) ⊗ₜ[k] v) =
          eB (pullA (X i.succ).hom W.hom (Pi.π X i.succ).left (Over.w (Pi.π X i.succ))
            (finProductAffineBox_le X U i.succ) r) := by
        rw [kunneth_tmul, map_one, one_mul]
        change q.left.appLE V O _ (π.appLE (U i.succ) V hπ r) =
          (Pi.π X i.succ).left.appLE (U i.succ) O _ r
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.comp_appLE]
        have hCongr (f g : W.left ⟶ (Y i).left) (hfg : f = g)
            (hf : O ≤ f ⁻¹ᵁ U i.succ) (hg : O ≤ g ⁻¹ᵁ U i.succ) :
            f.appLE (U i.succ) O hf r = g.appLE (U i.succ) O hg r := by
          subst g
          rfl
        exact hCongr _ _ he _ _
      have hf' : g.symm (eB (pullA (X i.succ).hom W.hom (Pi.π X i.succ).left
          (Over.w (Pi.π X i.succ)) (finProductAffineBox_le X U i.succ) r)) =
          (1 : Sec A.hom (U 0)) ⊗ₜ[k] v := g.symm_apply_eq.mpr hF.symm
      change a (g.symm (eB (pullA (X i.succ).hom W.hom (Pi.π X i.succ).left
          (Over.w (Pi.π X i.succ)) (finProductAffineBox_le X U i.succ) r))) =
        (1 : K 0) ⊗ₜ[k] finFieldTensorInclude k n (fun i => K i.succ) i (ρ i.succ r)
      rw [hf', Algebra.TensorProduct.map_tmul, map_one, hPres i r]

/-- The selected field tensor faithfully receives the ring of the affine box. -/
theorem exists_injective_finProductAffineBox_to_tensor (n : ℕ) (X : Fin n → Over B)
    (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (K : Fin n → CommAlgCat.{u} k)
    (ρ : ∀ i, Sec (X i).hom (U i) →ₐ[k] K i) (hρ : ∀ i, Function.Injective (ρ i)) :
    IsAffineOpen (finProductAffineBox n X U) ∧
      ∃ ρBox : Sec (∏ᶜ X).hom (finProductAffineBox n X U) →ₐ[k] finFieldTensor k n K,
        Function.Injective ρBox := by
  obtain ⟨hA, f, hf, _⟩ := exists_injective_finProductAffineBox_to_tensor_factorwise n X U hU K ρ hρ
  exact ⟨hA, f, hf⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_injective_finProductAffineBox_to_tensor
#print axioms GonalityDensity.exists_injective_finProductAffineBox_to_tensor_factorwise
