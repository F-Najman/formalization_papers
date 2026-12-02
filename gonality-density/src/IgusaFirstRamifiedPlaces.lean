import IgusaSchweizer
import IgusaIntermediateRamification
import IgusaUnitQuotient


/-! # Supersingular places above the first tame base field -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve IgusaModularDegree
open scoped MatrixGroups IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

/-- The selected places retain their centres on the supersingular locus. -/
theorem first_ramified_places_centres :
    ∃ S : Finset (Place K (T.positive 0).functionField), S.card = T.supersingularCount ∧
      (∀ P ∈ S, P.IsTotallyRamified (T.baseImage 0)) ∧ ∀ P ∈ S,
        ∃ (z : T.SupersingularPointsOn) (x : T.positive 0) (_ : IsDiscreteValuationRing ((T.positive 0).presheaf.stalk x)),
          (T.positive 0).toPlace (k := K) x = P ∧ T.inclusion (T.projection 0 x) = z.val := by
  classical
  let f := T.projection 0
  let _ := f.functionFieldMap.hom.toAlgebra
  have H (z : T.SupersingularPointsOn) : IgusaAbsoluteCenter.HasCenter f T.inclusion T.baseMap z.val := by
    obtain ⟨s,α,h⟩ := z.property.2
    rw [← h]
    exact IgusaAbsoluteCenter.center K M T.tame T.fine p s.equation s.supersingular α T.point
      (by rw [h]; exact z.property.1) 0 T.base_integral (T.positive_integral 0) (T.projection_dominant 0)
  choose c v hc using H
  let _ := v
  let _ := T.finite_points
  let _ := Fintype.ofFinite T.SupersingularPointsOn
  let emb : T.SupersingularPointsOn ↪ Place K (T.positive 0).functionField :=
    ⟨fun z => (T.positive 0).toPlace (k := K) (c z), fun s t h => Subtype.ext <|
      (hc s).1.symm.trans ((congrArg (fun z => T.inclusion (f z)) (toPlace_eq_iff.mp h)).trans (hc t).1)⟩
  refine ⟨Finset.univ.map emb, by simp [supersingularCount, Nat.card_eq_fintype_card], ?_, ?_⟩
  rotate_left
  · intro P hP
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hP
    exact ⟨z,c z,v z,rfl,(hc z).1⟩
  intro P hP
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hP
  have he := (hc z).2
  change (emb z).ramificationIdx T.base.functionField = _ at he
  have hv : ((emb z).valuation.comap (algebraMap (T.baseImage 0) _)).comap
      (T.baseIsoImage 0).toRingHom = (emb z).valuation.comap (algebraMap T.base.functionField _) := rfl
  change (emb z).ramificationIdx (T.baseImage 0) = _
  have hi := Valuation.ordIndex_comap_of_surjective ((emb z).valuation.comap (algebraMap (T.baseImage 0) _)) (f := (T.baseIsoImage 0).toRingHom) (T.baseIsoImage 0).surjective
  rw [hv] at hi
  exact hi.symm.trans (he.trans ((T.quotient 0).fieldExtension.1.trans (T.baseImage_degree 0).symm))

theorem first_ramified_places :
    ∃ S : Finset (Place K (T.positive 0).functionField), S.card = T.supersingularCount ∧
      ∀ P ∈ S, P.IsTotallyRamified (T.baseImage 0) := by
  obtain ⟨S,hS,hP,_⟩ := T.first_ramified_places_centres
  exact ⟨S,hS,hP⟩

/-- The unit part of the joint action fixes precisely the required pullbacks
pointwise, by the commuting square of geometric maps. -/
theorem joint_unit_fixes_base (n : ℕ) (u : (ZMod (p^(n+1)))ˣ) (z : T.baseImage n) :
    T.jointFieldAction T.stable n (u,1) z.val = z.val := by
  obtain ⟨w, hw⟩ := (T.mem_baseImage n).mp z.property
  have he := (IgusaAuxiliaryOrdinary.projection_jointMap T T.stable n (u,1)).trans
    (IgusaAuxiliaryOrdinary.projection_jointMap T T.stable n 1).symm
  rw [T.jointMap_one, Category.id_comp] at he
  rw [← hw]
  change (T.jointIso T.stable n (u,1)).hom.functionFieldMap ((T.projection n).functionFieldMap w) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp]
  simp only [show (T.jointIso T.stable n (u,1)).hom ≫ T.projection n = T.projection n from he]

/-- The joint action of the units as automorphisms over the actual tame base field. -/
def jointBaseUnit (n : ℕ) : (ZMod (p^(n+1)))ˣ →*
    ((T.positive n).functionField ≃ₐ[T.baseImage n] (T.positive n).functionField) where
  toFun u := { (T.jointFieldAction T.stable n (u,1)).toRingEquiv with
               commutes' := T.joint_unit_fixes_base n u }
  map_one' := by
    ext z
    exact congrArg (fun (v : (T.positive n).functionField ≃ₐ[K] _) => v z)
      (map_one (T.jointFieldAction T.stable n))
  map_mul' u v := by
    apply AlgEquiv.ext
    intro z
    let ρ := T.jointFieldAction T.stable n
    change ρ (u*v,1) z = (ρ (u,1) * ρ (v,1)) z
    rw [← map_mul]
    simp

theorem jointBaseUnit_injective (n : ℕ) : Function.Injective (T.jointBaseUnit n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro u hu
  apply T.unit_eq_one_of_jointFieldAction T.stable n u
  ext z
  exact congrArg (fun (v : (T.positive n).functionField ≃ₐ[T.baseImage n] _) => v z) hu

theorem abelian_baseImage (n : ℕ) : IsAbelianGalois (T.baseImage n) (T.positive n).functionField := by
  have := (T.quotient n).2.1
  refine { (this : IsGalois (T.baseImage n) (T.positive n).functionField) with is_comm := ⟨?_⟩ }
  intro a b
  obtain ⟨x,rfl⟩ := (T.unitEquiv n).surjective a
  obtain ⟨y,rfl⟩ := (T.unitEquiv n).surjective b
  rw [← map_mul, ← map_mul, mul_comm x y]

#print axioms first_ramified_places
#print axioms jointBaseUnit_injective
end
end IgusaMarkedTower.Mark
