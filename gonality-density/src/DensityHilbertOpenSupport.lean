import DensityDivisorRepresentability
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Open support loci in the Hilbert functor of points

The locus on a test scheme where a finite family is contained in a given
ambient open is itself open. The statement uses the actual Hilbert functor
identified with relative effective divisors on a smooth proper curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace GonalityDensity

noncomputable section

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {d : ℕ} {T T' : Over S}

/-- The open locus on the base where the family has no support outside `U`. -/
def finiteFlatHilbertOpenSupport
    (Z : (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op T)) (U : X.Opens) :
    T.left.Opens := by
  let p := Z.val.subschemeι ≫ pullback.fst T.hom f
  let a := Z.val.subschemeι ≫ pullback.snd T.hom f
  haveI : IsFinite p := Z.property.1
  exact ⟨(p '' (a ⁻¹' (U : Set X))ᶜ)ᶜ,
    (p.isClosedMap _ (U.isOpen.preimage a.continuous).isClosed_compl).isOpen_compl⟩

/-- A base change of a Hilbert family is supported in an ambient open precisely when
the base change maps into the corresponding open locus on the original base. -/
theorem finiteFlatHilbertOpenSupport_iff
    (Z : (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op T)) (U : X.Opens)
    (g : T' ⟶ T) :
    Set.range (((finiteFlatHilbertSubfunctor f d).toFunctor.map g.op Z).val.subschemeι ≫
      pullback.snd T'.hom f) ⊆ (U : Set X) ↔
    Set.range g.left ⊆ (finiteFlatHilbertOpenSupport Z U : Set T.left) := by
  let I := Z.val
  let q := ((Over.pullback f).map g).left
  let p := I.subschemeι ≫ pullback.fst T.hom f
  let a := I.subschemeι ≫ pullback.snd T.hom f
  let r := Scheme.IdealSheafData.subschemeMap (I.comap q) I q (I.le_map_comap q)
  have H := I.isPullback_subschemeMap_comap (pullback.fst T.hom f)
    (Over.isPullback_pullback_map_left f g)
  have hr : Set.range r = p ⁻¹' Set.range g.left := Scheme.Pullback.range_fst_of_isPullback H
  have ha : r ≫ a = (I.comap q).subschemeι ≫ pullback.snd T'.hom f := by
    simp [r, a, q]
  change Set.range ((I.comap q).subschemeι ≫ pullback.snd T'.hom f) ⊆ (U : Set X) ↔
    Set.range g.left ⊆ (p '' (a ⁻¹' (U : Set X))ᶜ)ᶜ
  rw [← ha]
  constructor
  · intro h y hy
    rintro ⟨z, hz, rfl⟩
    change z ∈ p ⁻¹' Set.range g.left at hy
    rw [← hr] at hy
    obtain ⟨w, rfl⟩ := hy
    exact hz (h ⟨w, rfl⟩)
  · intro h x hx
    obtain ⟨w, rfl⟩ := hx
    by_contra hw
    have hp : p (r w) ∈ Set.range g.left := by
      change r w ∈ p ⁻¹' Set.range g.left
      rw [← hr]
      exact Set.mem_range_self w
    exact h hp ⟨r w, hw, rfl⟩

/-- The pullback of the support condition along any Hilbert family is represented
by an open immersion into its parameter scheme. -/
theorem finiteFlatHilbertOpenSupport_iff_existsUnique_lift
    (Z : (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op T)) (U : X.Opens)
    (g : T' ⟶ T) :
    Set.range (((finiteFlatHilbertSubfunctor f d).toFunctor.map g.op Z).val.subschemeι ≫
      pullback.snd T'.hom f) ⊆ (U : Set X) ↔
    ∃! h : T'.left ⟶ (finiteFlatHilbertOpenSupport Z U).toScheme,
      h ≫ (finiteFlatHilbertOpenSupport Z U).ι = g.left := by
  rw [finiteFlatHilbertOpenSupport_iff Z U g]
  let V := finiteFlatHilbertOpenSupport Z U
  change Set.range g.left ⊆ (V : Set T.left) ↔ ∃! h : T'.left ⟶ V.toScheme, h ≫ V.ι = g.left
  have hV : Set.range V.ι = (V : Set T.left) := by simp
  rw [← hV]
  constructor
  · intro h
    exact ⟨IsOpenImmersion.lift V.ι g.left h, IsOpenImmersion.lift_fac V.ι g.left h,
      fun l hl ↦ IsOpenImmersion.lift_uniq V.ι g.left h l hl⟩
  · rintro ⟨h, hh, _⟩
    rw [← hh]
    rintro x ⟨y, rfl⟩
    exact ⟨h y, rfl⟩

/-- For an ambient scheme projective over an affine base, every base point has
an open neighbourhood on which the family is supported in a single affine open
of the ambient scheme. -/
theorem finiteFlatHilbertOpenSupport_affine_cover
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [X.IsProjectiveOver R] {T : Over (Spec (.of R))}
    (Z : (finiteFlatHilbertSubfunctor (X ↘ Spec (.of R)) d).toFunctor.obj (op T)) (t : T.left) :
    ∃ U : X.Opens, IsAffineOpen U ∧ t ∈ finiteFlatHilbertOpenSupport Z U := by
  let f := X ↘ Spec (.of R)
  let p := Z.val.subschemeι ≫ pullback.fst T.hom f
  let a := Z.val.subschemeι ≫ pullback.snd T.hom f
  have : IsFinite p := Z.property.1
  have hfinite : (a '' (p ⁻¹' {t})).Finite := (p.finite_preimage_singleton t).image _
  obtain ⟨U, hU, hsub, _⟩ :=
    X.exists_isAffineOpen_superset_of_isProjectiveOver R (W := ⊤) hfinite (by simp)
  refine ⟨U, hU, ?_⟩
  change t ∉ p '' (a ⁻¹' (U : Set X))ᶜ
  rintro ⟨z, hz, hz'⟩
  exact hz (hsub ⟨z, Set.mem_singleton_iff.mpr hz', rfl⟩)

#print axioms finiteFlatHilbertOpenSupport_iff
#print axioms finiteFlatHilbertOpenSupport_iff_existsUnique_lift
#print axioms finiteFlatHilbertOpenSupport_affine_cover

end

end GonalityDensity
