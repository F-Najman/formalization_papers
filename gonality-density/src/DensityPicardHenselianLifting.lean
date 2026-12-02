import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates

/-!
# Lifting smooth residue points over a Henselian local ring

Lift the affine coordinates freely and then use the unique Henselian
section of the resulting étale pullback. This applies to the curve and to
smooth schemes representing its divisors or Picard charts.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Scheme

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem exists_lift_localClosedPoint_affineSpace
    (R : CommRingCat.{u}) [IsLocalRing R] (ι : Type u)
    (t : Spec (.of (ResidueField R)) ⟶ 𝔸(ι; Spec R))
    (ht : t ≫ 𝔸(ι; Spec R) ↘ Spec R = CommRingCat.localClosedPoint R) :
    ∃ a : Spec R ⟶ 𝔸(ι; Spec R),
      a ≫ 𝔸(ι; Spec R) ↘ Spec R = 𝟙 _ ∧ CommRingCat.localClosedPoint R ≫ a = t := by
  let e := AffineSpace.SpecIso ι R
  let C : R ⟶ .of (MvPolynomial ι R) := CommRingCat.ofHom MvPolynomial.C
  have he : e.hom ≫ Spec.map C = 𝔸(ι; Spec R) ↘ Spec R := by
    rw [← Iso.eq_inv_comp]
    exact (AffineSpace.SpecIso_inv_over R).symm
  obtain ⟨p, hp⟩ := Spec.map_surjective (t ≫ e.hom)
  have hpc : C ≫ p = CommRingCat.ofHom (IsLocalRing.residue R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hp, Category.assoc, he, ht, CommRingCat.localClosedPoint]
  have hsurj : Function.Surjective (IsLocalRing.residue R) := Ideal.Quotient.mk_surjective
  choose v hv using fun i : ι ↦ hsurj (p (MvPolynomial.X i))
  let q : .of (MvPolynomial ι R) ⟶ R :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) v)
  have hqc : C ≫ q = 𝟙 R := by
    ext r
    exact MvPolynomial.eval₂_C _ _ _
  have hpq : q ≫ CommRingCat.ofHom (IsLocalRing.residue R) = p := by
    apply CommRingCat.hom_ext
    ext1
    · ext r
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpc) r
      change p (MvPolynomial.C r) = IsLocalRing.residue R r at h
      change IsLocalRing.residue R (MvPolynomial.eval₂Hom (RingHom.id R) v (MvPolynomial.C r)) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.id_apply]
      exact h.symm
    · rename_i i
      change IsLocalRing.residue R (MvPolynomial.eval₂Hom (RingHom.id R) v (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X', hv]
  refine ⟨Spec.map q ≫ e.inv, ⟨?_, ?_⟩⟩
  · rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, ← Spec.map_comp, hqc, Spec.map_id]
  · rw [← cancel_mono e.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [CommRingCat.localClosedPoint, ← Spec.map_comp, hpq, hp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Every residue-field point of a smooth scheme over a Henselian local
ring lifts to a section through that point. -/
theorem exists_lift_localClosedPoint_of_smooth
    (R : CommRingCat.{u}) [HenselianLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec R) [Smooth f]
    (t : Spec (.of (ResidueField R)) ⟶ X) (ht : t ≫ f = CommRingCat.localClosedPoint R) :
    ∃ a : Spec R ⟶ X, a ≫ f = 𝟙 _ ∧ CommRingCat.localClosedPoint R ≫ a = t := by
  let c := CommRingCat.localClosedPoint R
  obtain ⟨V, _, hx, n, g, hg, hgf⟩ := Smooth.exists_etale_affineSpace f (t default)
  have hV : Set.range t ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι, Subsingleton.elim x default]
  let t' := IsOpenImmersion.lift V.ι t hV
  have ht' : t' ≫ V.ι = t := IsOpenImmersion.lift_fac _ _ _
  have htf : (t' ≫ g) ≫ 𝔸(ULift.{u} (Fin n); Spec R) ↘ Spec R = c := by
    rw [Category.assoc, hgf, ← Category.assoc, ht', ht]
  obtain ⟨b, hb, hcb⟩ := exists_lift_localClosedPoint_affineSpace R _ (t' ≫ g) htf
  let Y := pullback b g
  let y : Spec (.of (ResidueField R)) ⟶ Y := pullback.lift c t' hcb
  have hy : y ≫ pullback.fst b g = c := pullback.lift_fst _ _ _
  obtain ⟨s, ⟨hs, hcs⟩, _⟩ :=
    CommRingCat.existsUnique_lift_localClosedPoint R (pullback.fst b g) y hy
  refine ⟨s ≫ pullback.snd b g ≫ V.ι, ⟨?_, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, ← hgf, ← Category.assoc (pullback.snd b g),
      ← pullback.condition]
    simp only [← Category.assoc, hs, Category.id_comp, hb]
  · rw [← Category.assoc c s, hcs, ← Category.assoc, pullback.lift_snd, ht']

#print axioms exists_lift_localClosedPoint_of_smooth

end
end GonalityDensity
