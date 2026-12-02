import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotient sections of the affine charts of a closed fibre
-/

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace NajmanSupersingular.YOneModel

noncomputable section

set_option maxHeartbeats 900000

private theorem pushoutQuotient {R A K C : CommRingCat.{u}} {f : R ⟶ A} {q : R ⟶ K}
    {i : A ⟶ C} {j : K ⟶ C} (h : IsPushout f q i j) (hq : Function.Surjective q.hom) :
    ∃ e : (A ⧸ (RingHom.ker q.hom).map f.hom) ≃+* C,
      e.toRingHom.comp (Ideal.Quotient.mk _) = i.hom := by
  let I := (RingHom.ker q.hom).map f.hom
  let B := CommRingCat.of (A ⧸ I)
  let g : A →+* B := Ideal.Quotient.mk I
  let w : R ⧸ RingHom.ker q.hom →+* B := Ideal.Quotient.lift _ (g.comp f.hom) (by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  let v : K →+* B := w.comp (q.hom.quotientKerEquivOfSurjective hq).symm.toRingHom
  have hv (r : R) : v (q.hom r) = g (f.hom r) := by
    change w ((q.hom.quotientKerEquivOfSurjective hq).symm (q.hom r)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  let l : C ⟶ B := h.desc (CommRingCat.ofHom g) (CommRingCat.ofHom v) (by
    ext r
    exact (hv r).symm)
  have hli (a : A) : l.hom (i.hom a) = g a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h.inl_desc ..)) a
  have hlj (k : K) : l.hom (j.hom k) = v k :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h.inr_desc ..)) k
  have hi : I ≤ RingHom.ker i.hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change i.hom (f.hom r) = 0
    have hw := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) r
    change i.hom (f.hom r) = j.hom (q.hom r) at hw
    rw [hw, RingHom.mem_ker.mp hr, map_zero]
  let e : B →+* C := Ideal.Quotient.lift I i.hom hi
  have hei (a : A) : e (g a) = i.hom a := rfl
  have hel (c : C) : e (l.hom c) = c := by
    have he : l ≫ CommRingCat.ofHom e = 𝟙 C := by
      apply h.hom_ext
      · ext a
        change e (l.hom (i.hom a)) = i.hom a
        rw [hli, hei]
      · ext k
        obtain ⟨r, rfl⟩ := hq k
        change e (l.hom (j.hom (q.hom r))) = j.hom (q.hom r)
        rw [hlj, hv, hei]
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) r
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) c
  have hle (b : B) : l.hom (e b) = b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hli a
  exact ⟨{ e with invFun := l.hom, left_inv := hle, right_inv := hel }, rfl⟩

variable {R K : Type u} [CommRing R] [CommRing K]
  {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {f' : Y ⟶ Spec (.of K)}
  {g : Y ⟶ X} {q : R →+* K}

/-- The coefficient map into the ring of sections on an open. -/
def chartCoefficients (f : X ⟶ Spec (.of R)) (U : X.Opens) : R →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫
    f.appLE ⊤ U (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)).hom

/-- Restriction to the inverse image of an open along a fibre projection. -/
abbrev chartPullback (g : Y ⟶ X) (U : X.Opens) : Γ(X, U) →+* Γ(Y, g ⁻¹ᵁ U) :=
  (g.app U).hom

/-- On an affine open, reduction to a closed fibre is the quotient by the extension
of the coefficient kernel. -/
theorem exists_chartReductionRingEquiv
    (h : IsPullback g f' f (Spec.map (CommRingCat.ofHom q))) (hq : Function.Surjective q)
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ e : (Γ(X, U) ⧸ (RingHom.ker q).map (chartCoefficients f U)) ≃+*
        Γ(Y, g ⁻¹ᵁ U),
      e.toRingHom.comp (Ideal.Quotient.mk _) = chartPullback g U := by
  have hs := isIso_pushoutSection_of_isAffineOpen h (US := ⊤) (UT := ⊤)
    (UX := U) (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)
    (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) (UY := g ⁻¹ᵁ U) (by simp)
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hp : IsPushout (CommRingCat.ofHom (chartCoefficients f U)) (CommRingCat.ofHom q)
      (g.app U) (CommRingCat.ofHom (chartCoefficients f' (g ⁻¹ᵁ U))) := by
    refine ((isIso_pushoutSection_iff ..).mp hs).of_iso (Scheme.ΓSpecIso _) (Iso.refl _)
      (Scheme.ΓSpecIso _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change _ = (Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ _
      rw [Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
    · exact Category.comp_id _ |>.trans (Scheme.ΓSpecIso_naturality _)
    · simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using
        (Scheme.Hom.appLE_eq_app g : _ = g.app U)
    · change _ = (Scheme.ΓSpecIso (.of K)).hom ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ _
      rw [Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
  exact @pushoutQuotient (.of R) Γ(X, U) (.of K) Γ(Y, g ⁻¹ᵁ U)
    (CommRingCat.ofHom (chartCoefficients f U)) (CommRingCat.ofHom q) (g.app U)
    (CommRingCat.ofHom (chartCoefficients f' (g ⁻¹ᵁ U))) hp hq

#print axioms exists_chartReductionRingEquiv

end

end NajmanSupersingular.YOneModel
