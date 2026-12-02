import IgusaHasseLocalDisc
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# The Hasse coefficient at a completed full-level moduli stalk
-/

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open PowerSeries WeierstrassCurve IsLocalRing IgusaPrincipalMass
open scoped PowerSeries

universe u

namespace IgusaHasseLocal

noncomputable section

/-- Adic completion extends a local homomorphism to a complete local ring. -/
private theorem exists_local_completion_map
    {A T : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing T] [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    (f : A →+* T) [IsLocalHom f] :
    ∃ F : AdicCompletion (maximalIdeal A) A →+* T, IsLocalHom F ∧
      F.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = f := by
  let : Algebra A T := f.toAlgebra
  let f₀ := Algebra.ofId A T
  have hf : maximalIdeal A ≤ (maximalIdeal T).comap f₀ := by
    change maximalIdeal A ≤ (maximalIdeal T).comap f
    rw [IsLocalRing.maximalIdeal_comap f]
  let F : AdicCompletion (maximalIdeal A) A →+* T :=
    ((AdicCompletion.ofAlgEquiv (maximalIdeal T)).symm : _ →+* T).comp
      (AdicCompletion.mapₐ f₀ hf).toRingHom
  have hF : F.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = f := by
    ext x
    change (AdicCompletion.ofAlgEquiv (maximalIdeal T)).symm
      (AdicCompletion.mapₐ f₀ hf (AdicCompletion.of (maximalIdeal A) A x)) = f x
    rw [AdicCompletion.mapₐ_of, AdicCompletion.ofAlgEquiv_symm_of]
    rfl
  refine ⟨F, ((IsLocalRing.local_hom_tfae F).out 3 1).mp ?_, hF⟩
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hF]
  exact IsLocalRing.map_maximalIdeal_le f

private theorem completion_strictlyHenselian
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAlgClosed (ResidueField A)] :
    IsStrictlyHenselianLocalRing (AdicCompletion (maximalIdeal A) A) := by
  let e := RingEquiv.ofBijective
    (ResidueField.map (algebraMap A (AdicCompletion (maximalIdeal A) A)))
    (AdicCompletion.residueField_map_bijective A)
  let := IsAlgClosed.of_ringEquiv (ResidueField A) _ e
  exact IsStrictlyHenselianLocalRing.of_isSepClosed

variable {K : Type u} [Field K] [IsAlgClosed K]

private theorem residueField_isAlgClosed_of_rational_point
    {Y : Scheme.{u}} (m : Y ⟶ Spec (CommRingCat.of K))
    (s : Spec (CommRingCat.of K) ⟶ Y) (hs : s ≫ m = 𝟙 _) :
    IsAlgClosed (ResidueField (Y.presheaf.stalk (s (closedPoint K)))) := by
  let k := CommRingCat.of K
  let x := s (closedPoint K)
  let a := (Scheme.ΓSpecIso k).inv ≫ m.appTop ≫ Y.presheaf.germ ⊤ x trivial
  let b := Scheme.stalkClosedPointTo s
  have hb : a ≫ b = 𝟙 k := by
    have hg : Y.presheaf.germ ⊤ x (by trivial) ≫ b =
        s.appTop ≫ (Scheme.ΓSpecIso k).hom := by
      simpa [b, Functor.mapIso_hom] using
        (Scheme.germ_stalkClosedPointTo s ⊤ (by trivial))
    change (Scheme.ΓSpecIso k).inv ≫ (m.appTop ≫ Y.presheaf.germ ⊤ x (by trivial)) ≫ b = _
    rw [Category.assoc, hg, ← Scheme.Hom.comp_appTop_assoc, hs]
    simp
  let c := Y.descResidueField b
  have hc : Function.Surjective c.hom := by
    intro t
    refine ⟨((a ≫ Y.residue x).hom) t, ?_⟩
    change ((a ≫ Y.residue x ≫ c).hom) t = t
    rw [Scheme.residue_descResidueField, hb]
    rfl
  exact IsAlgClosed.of_ringEquiv K _
    (RingEquiv.ofBijective c.hom ⟨c.hom.injective, hc⟩).symm

/-- Pull the classified elliptic curve back to the maximal-ideal completion of the
actual local ring of the quotient at the closed point of a transverse disc. -/
theorem exists_hasse_uniformizer_at_completed_disc_stalk
    {p : ℕ} [Fact p.Prime] [CharP K p] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (V : WeierstrassCurve K⟦X⟧) [V.IsElliptic]
    (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj (op (discModel K V)))
    (h : Irreducible (hasseCoeff p V))
    (x : fullLevelScheme K N)
    (hx : x = (classifyFullLevel β) (closedPoint K⟦X⟧))
    [IsNoetherianRing ((fullLevelScheme K N).presheaf.stalk x)]
    [IsAlgClosed (ResidueField ((fullLevelScheme K N).presheaf.stalk x))] :
    let A := (fullLevelScheme K N).presheaf.stalk x
    let B := AdicCompletion (maximalIdeal A) A
    let y : Spec (CommRingCat.of B) ⟶ fullLevelScheme K N :=
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (fullLevelScheme K N).fromSpecStalk x
    ∃ (W : WeierstrassCurve B) (hW : W.IsElliptic),
      let _ : W.IsElliptic := hW
      ∃ (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
        (op (EllObj.mk (Spec (CommRingCat.of B))
          (y ≫ (fullLevelSchemeOver K N hN hlevel).hom) W.toEllipticCurveGeom))),
        classifyFullLevel α = y ∧ Irreducible (hasseCoeff p W) := by
  subst x
  let g := classifyFullLevel β
  let x := g (closedPoint K⟦X⟧)
  let A := (fullLevelScheme K N).presheaf.stalk x
  let B := AdicCompletion (maximalIdeal A) A
  let f : A →+* K⟦X⟧ := (Scheme.stalkClosedPointTo g).hom
  let : IsLocalHom f := Scheme.isLocalHom_stalkClosedPointTo' g
  let _ : IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨F, hF, hcomp⟩ := exists_local_completion_map f
  let := hF
  let := completion_strictlyHenselian A
  let y : Spec (CommRingCat.of B) ⟶ fullLevelScheme K N :=
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (fullLevelScheme K N).fromSpecStalk x
  have hFactor : Spec.map (CommRingCat.ofHom F) ≫ y = g := by
    change Spec.map (CommRingCat.ofHom F) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
        (fullLevelScheme K N).fromSpecStalk x) = g
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp' : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom F =
        Scheme.stalkClosedPointTo g := CommRingCat.hom_ext hcomp
    rw [hcomp']
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
  exact exists_hasse_uniformizer_of_classifying_factorization
    N hN hlevel (y ≫ (fullLevelSchemeOver K N hN hlevel).hom) y rfl F V β hFactor h

/-- A marked supersingular K-point of the full-level modular curve has a
Weierstrass model over its completed local ring with irreducible Hasse coefficient. -/
theorem exists_hasse_uniformizer_at_supersingular_point
    (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
      (op (EllObj.mk (Spec (CommRingCat.of K)) (𝟙 _) V.toEllipticCurveGeom))) :
    let x := (classifyFullLevel β) (closedPoint K)
    let A := (fullLevelScheme K N).presheaf.stalk x
    let B := AdicCompletion (maximalIdeal A) A
    let y : Spec (CommRingCat.of B) ⟶ fullLevelScheme K N :=
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (fullLevelScheme K N).fromSpecStalk x
    ∃ (W : WeierstrassCurve B) (hW : W.IsElliptic),
      let _ : W.IsElliptic := hW
      ∃ (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
        (op (EllObj.mk (Spec (CommRingCat.of B))
          (y ≫ (fullLevelSchemeOver K N hN hlevel).hom) W.toEllipticCurveGeom))),
        classifyFullLevel α = y ∧ Irreducible (hasseCoeff p W) := by
  let m : fullLevelScheme K N ⟶ Spec (CommRingCat.of K) :=
    (fullLevelSchemeOver K N hN hlevel).hom
  let _ : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K N hN hlevel
  let _ : Smooth m := SmoothOfRelativeDimension.smooth (n := 1) m
  let _ : IsLocallyNoetherian (fullLevelScheme K N) :=
    LocallyOfFiniteType.isLocallyNoetherian m
  let s := classifyFullLevel β
  let x := s (closedPoint K)
  let A := (fullLevelScheme K N).presheaf.stalk x
  let _ : IsAlgClosed (ResidueField A) :=
    residueField_isAlgClosed_of_rational_point m s
      (classifyFullLevel_comp_structure hN hlevel β)
  obtain ⟨U, hU, -, hirr, γ, g, hg, hclosed, -⟩ :=
    exists_transverse_disc_classification K p N hN hlevel V hss β
  let _ : U.IsElliptic := hU
  have hdisc : discClosed K (closedPoint K) = closedPoint K⟦X⟧ := by
    let _ : IsLocalHom (constantCoeff (R := K)) :=
      IsLocalHom.of_surjective _ (fun t ↦ ⟨C t, constantCoeff_C t⟩)
    exact Spec_closedPoint
  have hpoint : x = (classifyFullLevel γ) (closedPoint K⟦X⟧) := by
    calc
      x = (discClosed K ≫ g) (closedPoint K) :=
        (congrArg (fun (t : Spec (CommRingCat.of K) ⟶ fullLevelScheme K N) ↦
          t (closedPoint K)) hclosed).symm
      _ = g (discClosed K (closedPoint K)) := Scheme.Hom.comp_apply _ _ _
      _ = _ := by rw [hdisc, hg]
  exact exists_hasse_uniformizer_at_completed_disc_stalk N hN hlevel U γ hirr x hpoint

#print axioms exists_hasse_uniformizer_at_supersingular_point

end
end IgusaHasseLocal
