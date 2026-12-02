import DensityMordellLangActualFramePointChart

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k L : Type u} [Field k] [NumberField k] [Field L] [Algebra k L] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

omit [NumberField k] in
set_option backward.isDefEq.respectTransparency false in
/-- Membership in the ordered affine box is membership in every
individual factor chart. -/
theorem mem_finProductAffineBox_iff {n : ℕ} (X : Fin n → Over B)
    (U : ∀ i, (X i).left.Opens) (y : (∏ᶜ X).left) :
    y ∈ finProductAffineBox n X U ↔ ∀ i, (Pi.π X i).left y ∈ U i := by
  induction n with
  | zero => simp [finProductAffineBox]
  | succ n ih =>
    let Z : Fin n → Over B := fun i => X i.succ
    let π : (∏ᶜ X) ⟶ ∏ᶜ Z := Pi.lift fun i => Pi.π X i.succ
    change y ∈ box (Pi.π X 0).left π.left (U 0)
      (finProductAffineBox n Z (fun i => U i.succ)) ↔ _
    rw [box, Opens.mem_inf, Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage,
      ih, Fin.forall_fin_succ]
    have hπ (i : Fin n) : π.left ≫ (Pi.π Z i).left = (Pi.π X i.succ).left := by
      rw [← Over.comp_left, Pi.lift_comp_π]
    exact and_congr_right (fun _ => forall_congr' (fun i =>
      Iff.of_eq (congrArg (fun m : (∏ᶜ X).left ⟶ (X i.succ).left => m y ∈ U i.succ) (hπ i))))

omit [NumberField k] in
theorem isAffineOpen_standardFormChart {N : ℕ} (i : Fin (N+1)) :
    IsAffineOpen (standardFormChart (k := k) i) :=
  Proj.isAffineOpen_basicOpen _ _ (ι_mem_homogeneousSubmodule k _ (Pi.basisFun k (Fin (N+1)) i))
    Nat.one_pos

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Choose the actual product charts through the prescribed point.
Their product contains the generic point as well when the product is integral. -/
theorem exists_actualProductFrameCharts_at_point (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left]
    (e : ∀ i, X i ⟶ J.toOver) (he : ∀ i, IsClosedImmersion (e i).left)
    (idx : Fin (N+1) ≃ D.index)
    (q₀ : Over.mk (Spec.algebraMap k L) ⟶ ∏ᶜ X) :
    let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    let y := q₀.left (IsLocalRing.closedPoint L)
    ∃ c : Fin (n+1) → Fin (N+1),
      let U (i : Fin (n+1)) := ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i)
      let W := finProductAffineBox (n+1) X U
      (∀ i, IsAffineOpen (U i)) ∧ IsAffineOpen W ∧
        y ∈ W ∧ genericPoint (∏ᶜ X).left ∈ W ∧ ⊤ ≤ q₀.left ⁻¹ᵁ W := by
  classical
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let y := q₀.left (IsLocalRing.closedPoint L)
  let Y := (∏ᶜ X).left
  have hc : (⨆ c : Fin (N+1), standardFormChart (k := k) c) = ⊤ :=
    iSup_basicOpen_ι_eq_top k _ (Pi.basisFun k (Fin (N+1))) (Module.Basis.span_eq _)
  have hc' (i : Fin (n+1)) : ∃ c : Fin (N+1),
      ((e i).left ≫ j) ((Pi.π X i).left y) ∈ standardFormChart (k := k) c :=
    Opens.mem_iSup.mp (hc.symm ▸ Opens.mem_top _)
  choose c hc'' using hc'
  let U (i : Fin (n+1)) := ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i)
  let W := finProductAffineBox (n+1) X U
  have := D.closedEmbedding
  have := isClosedImmersion_polynomialProjToFinLinear (k := k) idx
  have hAff (i : Fin (n+1)) : IsAffineOpen (U i) := by
    have := he i
    exact (isAffineOpen_standardFormChart (k := k) (c i)).preimage ((e i).left ≫ j)
  have hW : IsAffineOpen W := (exists_injective_finProductAffineBox_to_tensor (n+1)
    X U hAff (fun i => CommAlgCat.of k (Sec (X i).hom (U i))) (fun _ => AlgHom.id k _)
    (fun _ => fun _ _ h => h)).1
  have hmem : y ∈ W := (mem_finProductAffineBox_iff X U y).mpr hc''
  have hg : genericPoint Y ∈ W := (genericPoint_specializes y).mem_open W.isOpen hmem
  refine ⟨c,hAff,hW,hmem,hg,?_⟩
  intro z _
  have hz : (z : Spec (CommRingCat.of L)) = IsLocalRing.closedPoint L :=
    @Subsingleton.elim (Spec (CommRingCat.of L)) inferInstance z (IsLocalRing.closedPoint L)
  rw [hz]
  exact hmem


set_option backward.isDefEq.respectTransparency false in
/-- The arithmetic projective model can be used as the integral
scheme's weighted frame embedding, with its same symmetric cubical
polarization. -/
theorem exists_reindexed_projectiveHeightPolarization (D : AbelianProjectiveHeightData J) :
    ∃ (N : ℕ) (idx : Fin (N+2) ≃ D.index),
      let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
      let c := LineBundleClass.pullback j (LineBundleClass.mk (projectiveTwistingLine k (N+1) 1))
      IsClosedImmersion j ∧
        j ≫ TauCeti.SymmetricAlgebra.projToSpec k (Fin (N+2) → k) = J.toOver.hom ∧
        c = LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1)) ∧
        LineBundleClass.pullback (ι[J.toOver]).left c = c ∧ CubicalLineBundleClass J c := by
  classical
  let := D.finiteIndex
  let := D.nontrivialIndex
  let := D.closedEmbedding
  let N := Fintype.card D.index - 2
  have hn : N+2 = Fintype.card D.index := Nat.sub_add_cancel Fintype.one_lt_card
  let idx : Fin (N+2) ≃ D.index :=
    (finCongr hn).trans (Fintype.equivFin D.index).symm
  have := isClosedImmersion_polynomialProjToFinLinear (k := k) idx
  refine ⟨N,idx,inferInstance,?_,?_,?_,?_⟩
  · rw [Category.assoc, polynomialProjToFinLinear_over, D.overBase]
  · rw [← LineBundleClass.pullback_comp, pullback_twist_polynomialProjToFinLinear]
  · rw [← LineBundleClass.pullback_comp, pullback_twist_polynomialProjToFinLinear]
    exact D.symmetricClass
  · rw [← LineBundleClass.pullback_comp, pullback_twist_polynomialProjToFinLinear]
    exact cubicalLineBundleClass_of_projectiveEmbedding J D.embedding D.overBase _

end GonalityDensity

#print axioms GonalityDensity.exists_actualProductFrameCharts_at_point

#print axioms GonalityDensity.exists_reindexed_projectiveHeightPolarization
