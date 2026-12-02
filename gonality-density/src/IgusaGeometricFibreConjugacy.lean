import IgusaTameConnectedLift
import Mathlib.FieldTheory.Normal.Basic

/-! # Conjugacy of geometric points with the same center in a residue-field fibre -/
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace IgusaGeometricFibre
noncomputable section
universe u

private theorem conjugate_embeddings {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F L] [Normal F L] [Algebra F E] (s t : E →ₐ[F] L) :
    ∃ σ : L ≃ₐ[F] L, ∀ e, σ (s e) = t e := by
  let e := s.equivFieldRange.symm.trans t.equivFieldRange
  refine ⟨e.liftNormal L, fun x => ?_⟩
  have he := e.liftNormal_commutes L (s.equivFieldRange x)
  change _ = (e (s.equivFieldRange x)).val at he
  change (e.liftNormal L) ((s.equivFieldRange x).val) = (e (s.equivFieldRange x)).val at he
  simpa only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgHom.equivFieldRange_apply_coe] using he

private theorem exists_factor {X : Scheme.{u}} {L : Type u} [Field L]
    (a : Spec (.of L) ⟶ X) (x : X) (h : a (closedPoint L) = x) :
    ∃ s : X.residueField x ⟶ .of L, Spec.map s ≫ X.fromSpecResidueField x = a := by
  subst x
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X a⟩

/-- Two lifts over a residue field which have the same underlying point differ by
an automorphism of the normal extension containing their coordinates. -/
theorem exists_conjugate {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    {L : Type u} [Field L] [Algebra (Y.residueField y) L] [Normal (Y.residueField y) L]
    (a b : Spec (.of L) ⟶ X)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) L)) ≫ Y.fromSpecResidueField y)
    (hb : b ≫ f = a ≫ f) (h : a (closedPoint L) = b (closedPoint L)) :
    ∃ σ : L ≃ₐ[Y.residueField y] L, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = b := by
  let x := a (closedPoint L)
  have hy : f x = y := (congrArg (fun m : Spec (.of L) ⟶ Y => m (closedPoint L)) ha).trans
    (Y.fromSpecResidueField_apply y _)
  let j := (Y.residueFieldCongr hy).inv ≫ f.residueFieldMap x
  have hj : Spec.map j ≫ Y.fromSpecResidueField y = X.fromSpecResidueField x ≫ f := by
    dsimp only [j]
    rw [Spec.map_comp, Category.assoc]
    have h' := Y.residueFieldCongr_fromSpecResidueField hy.symm
    rw [show (Y.residueFieldCongr hy).inv = (Y.residueFieldCongr hy.symm).hom by cases hy; rfl, h']
    exact f.SpecMap_residueFieldMap_fromSpecResidueField x
  let : Algebra (Y.residueField y) (X.residueField x) := j.hom.toAlgebra
  obtain ⟨s,hs⟩ := exists_factor a x rfl
  obtain ⟨t,ht⟩ := exists_factor b x h.symm
  have lift {u : X.residueField x ⟶ .of L}
      (hu : Spec.map u ≫ X.fromSpecResidueField x ≫ f = a ≫ f) :
      j ≫ u = CommRingCat.ofHom (algebraMap (Y.residueField y) L) := by
    apply Spec.map_inj.mp
    apply (cancel_mono (Y.fromSpecResidueField y)).mp
    rwa [Spec.map_comp, Category.assoc, hj, ← ha]
  have hs' := lift (u := s) (by rw [← Category.assoc, hs])
  have ht' := lift (u := t) (by rw [← Category.assoc, ht, hb])
  let s' : X.residueField x →ₐ[Y.residueField y] L := ⟨s.hom, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hs')⟩
  let t' : X.residueField x →ₐ[Y.residueField y] L := ⟨t.hom, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ht')⟩
  obtain ⟨σ,hσ⟩ := conjugate_embeddings s' t'
  refine ⟨σ,?_⟩
  have eq : s ≫ CommRingCat.ofHom σ.toRingHom = t := by ext v; exact hσ v
  rw [← hs, ← Category.assoc, ← Spec.map_comp, eq, ht]

end
end IgusaGeometricFibre
