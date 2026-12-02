import IgusaHasseLocal
import IgusaTransverseFamily
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic

/-!
# A marked transverse formal disc in the actual full-level quotient
-/

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open PowerSeries WeierstrassCurve IsLocalRing IgusaPrincipalMass
open scoped PowerSeries

universe u

namespace IgusaHasseLocal

noncomputable section

variable (K : Type u) [Field K]

/-- The structure map of the formal test disc, viewed as the spectrum of its complete local ring. -/
def discBase : Spec (CommRingCat.of K⟦X⟧) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (C (R := K)))

/-- The K-point at the origin of the test disc. -/
def discClosed : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K⟦X⟧) :=
  Spec.map (CommRingCat.ofHom (constantCoeff (R := K)))

private theorem discClosed_discBase : discClosed K ≫ discBase K = 𝟙 _ := by
  rw [discClosed, discBase, ← Spec.map_comp, ← Spec.map_id]
  congr 1

local instance discComplete : IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

abbrev discModel (V : WeierstrassCurve K⟦X⟧) [V.IsElliptic] :
    EllObj (Spec (CommRingCat.of K)) :=
  ⟨_, discBase K, V.toEllipticCurveGeom⟩

abbrev discFibre (V : WeierstrassCurve K⟦X⟧) [V.IsElliptic] :
    EllObj (Spec (CommRingCat.of K)) :=
  ⟨_, 𝟙 _, (V.map (constantCoeff (R := K))).toEllipticCurveGeom⟩

private def discSpecialArrow (V : WeierstrassCurve K⟦X⟧) [V.IsElliptic] :
    discFibre K V ⟶ discModel K V where
  base := discClosed K
  base_structureMap := discClosed_discBase K
  total := (toEllipticCurveGeomIso (V.map (constantCoeff (R := K)))).hom ≫
    V.projModelBaseChange constantCoeff ≫ (toEllipticCurveGeomIso V).inv
  isPullback := V.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange constantCoeff
  zero_total := V.zero_toEllipticCurveGeomIso_hom_projModelBaseChange constantCoeff

/-- A Weierstrass test disc equipped with a marking at its origin has a classifying map
to the actual full-level modular quotient, through the prescribed classifying point. -/
theorem exists_classification_through_disc (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)
    (hlevel : 3 ≤ N) (V : WeierstrassCurve K⟦X⟧) [V.IsElliptic]
    (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj (op (discFibre K V))) :
    ∃ (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj (op (discModel K V)))
      (g : Spec (CommRingCat.of K⟦X⟧) ⟶ fullLevelScheme K N),
        g = classifyFullLevel β ∧ discClosed K ≫ g = classifyFullLevel α ∧
          g ≫ (fullLevelSchemeOver K N hN hlevel).hom = discBase K := by
  let R := CommRingCat.of K⟦X⟧
  let e := PowerSeries.residueFieldOfPowerSeries (k := K)
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  let k := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have hjk : j ≫ k = 𝟙 (Spec (CommRingCat.of K)) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact e.apply_symm_apply x
  have hj : discClosed K = j ≫ CommRingCat.localClosedPoint R := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
  let f := discSpecialArrow K V
  let T := Over.mk (CommRingCat.localClosedPoint R)
  let b₀ := (discModel K V).baseChangeFunctorHom T
  have hk : k ≫ f.base = b₀.base := by
    change k ≫ discClosed K = CommRingCat.localClosedPoint R
    rw [hj, ← Category.assoc, show k ≫ j = 𝟙 _ by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext x
      exact e.symm_apply_apply x, Category.id_comp]
  let b := EllObj.Hom.lift f b₀ k hk
  let αR := (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).map b.op α
  obtain ⟨β₁, g, hg₁, hg0, hg⟩ :=
    exists_fullLevel_classification R V.toEllipticCurveGeom N hN hlevel (discBase K) αR
  let f₁ := (discModel K V).baseChangeFunctorHom (Over.mk (𝟙 (Spec R)))
  have hf₁ : IsIso f₁ := (EllObj.isIso_iff_isIso_base _ _).mpr
    (inferInstanceAs (IsIso (𝟙 (Spec R))))
  let P := ModuliProblem.gamma (Spec (CommRingCat.of K)) N
  let β := P.map (inv f₁).op β₁
  have hβ : P.map f₁.op β = β₁ := by
    change P.map f₁.op (P.map (inv f₁).op β₁) = _
    rw [← CategoryTheory.types_comp_apply, ← Functor.map_comp, ← op_comp, IsIso.hom_inv_id,
      op_id]
    exact congrArg (fun q ↦ q β₁) (P.map_id _)
  have hgβ : g = classifyFullLevel β := by
    have hc := classifyFullLevel_map f₁ β
    change classifyFullLevel (P.map f₁.op β) = (𝟙 _) ≫ classifyFullLevel β at hc
    rw [hβ, Category.id_comp] at hc
    exact hg₁.trans hc
  refine ⟨β, g, hgβ, ?_, hg⟩
  let c : Spec (CommRingCat.of K) ⟶ fullLevelScheme K N := classifyFullLevel α
  have hclass : classifyFullLevel αR = k ≫ c := classifyFullLevel_map b α
  rw [hj, Category.assoc, hg0]
  change j ≫ (classifyFullLevel (X := (discModel K V).baseChangeFunctor.obj T) αR) = c
  calc
    _ = j ≫ k ≫ c := congrArg (j ≫ ·) hclass
    _ = (j ≫ k) ≫ c := (Category.assoc j k c).symm
    _ = _ := (congrArg (· ≫ c) hjk).trans (Category.id_comp c)

/-- Every marked supersingular Weierstrass curve over an algebraically closed field
has a classifying disc in full level with a simple Hasse zero at its origin. -/
theorem exists_transverse_disc_classification [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (W : WeierstrassCurve K) [W.IsElliptic] (hss : W.IsSupersingular p)
    (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
      (op (EllObj.mk (Spec (CommRingCat.of K)) (𝟙 _) W.toEllipticCurveGeom))) :
    ∃ V : WeierstrassCurve K⟦X⟧,
      ∃ hV : V.IsElliptic,
        let _ : V.IsElliptic := hV
        V.map constantCoeff = W ∧ Irreducible (hasseCoeff p V) ∧
          ∃ (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj (op (discModel K V)))
            (g : Spec (CommRingCat.of K⟦X⟧) ⟶ fullLevelScheme K N),
              g = classifyFullLevel β ∧ discClosed K ≫ g = classifyFullLevel α ∧
                g ≫ (fullLevelSchemeOver K N hN hlevel).hom = discBase K := by
  obtain ⟨V, hV, hhasse⟩ := IgusaTransverseFamily.exists_family W p hss
  let _ : V.IsElliptic := IgusaSmallCharacteristic.elliptic_of_special W hV
  refine ⟨V, ‹V.IsElliptic›, hV, hhasse, ?_⟩
  subst W
  exact exists_classification_through_disc K N hN hlevel V α

variable {K}

/-- The test disc over an algebraically closed field is strictly Henselian. -/
theorem disc_strictlyHenselian [IsAlgClosed K] :
    IsStrictlyHenselianLocalRing K⟦X⟧ := by
  let _ : IsAlgClosed (ResidueField K⟦X⟧) :=
    IsAlgClosed.of_ringEquiv K _ (PowerSeries.residueFieldOfPowerSeries (k := K)).symm
  exact IsStrictlyHenselianLocalRing.of_isSepClosed

/-- A pointed isomorphism of the two elliptic schemes supplies an integral change of
Weierstrass variables, so a simple Hasse zero on the test fibre descends. -/
theorem irreducible_hasseCoeff_of_geom_iso {A T : Type u} [CommRing A] [CommRing T]
    {p : ℕ} [CharP T p] (hp : p.Prime) (W : WeierstrassCurve A) [W.IsElliptic]
    (f : A →+* T) [IsLocalHom f] (V : WeierstrassCurve T) [V.IsElliptic]
    (e : V.toEllipticCurveGeom.carrier ≅ (W.map f).toEllipticCurveGeom.carrier)
    (he : e.hom ≫ (W.map f).toEllipticCurveGeom.structureMap = V.toEllipticCurveGeom.structureMap)
    (hzero : V.toEllipticCurveGeom.zero ≫ e.hom = (W.map f).toEllipticCurveGeom.zero)
    (h : Irreducible (hasseCoeff p V)) : Irreducible (hasseCoeff p W) := by
  let e' := (toEllipticCurveGeomIso V).symm ≪≫ e ≪≫ (toEllipticCurveGeomIso (W.map f))
  have he' : e'.hom ≫ (W.map f).projModelOver = V.projModelOver := by
    calc
      _ = (toEllipticCurveGeomIso V).inv ≫ V.toEllipticCurveGeom.structureMap := by
        simp [e', he]
      _ = _ := by
        rw [← toEllipticCurveGeomIso_hom_projModelOver V, ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp]
  have hV0 : V.projModelZero ≫ (toEllipticCurveGeomIso V).inv =
      V.toEllipticCurveGeom.zero := by
    rw [← zero_toEllipticCurveGeomIso_hom V, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hzero' : V.projModelZero ≫ e'.hom = (W.map f).projModelZero := by
    simp [e', reassoc_of% hV0, reassoc_of% hzero]
  obtain ⟨C, ⟨hC, _⟩, _⟩ :=
    existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e' he' hzero'
  exact irreducible_hasseCoeff_of_local_test hp W f C (hC.symm ▸ h)

/-- When full-level classifying maps agree on a transverse disc, their pointed models
are isomorphic there. The simple zero therefore descends to the local coefficient ring. -/
theorem irreducible_hasseCoeff_of_equal_moduli_map {A : Type u} [CommRing A] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* K⟦X⟧) [IsLocalHom f]
    (V : WeierstrassCurve K⟦X⟧) [V.IsElliptic]
    (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj (op (discModel K (W.map f))))
    (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj (op (discModel K V)))
    (hmap : classifyFullLevel α = classifyFullLevel β)
    (h : Irreducible (hasseCoeff p V)) : Irreducible (hasseCoeff p W) := by
  let _ := disc_strictlyHenselian (K := K)
  let _ : CharP K⟦X⟧ p := charP_of_injective_ringHom PowerSeries.C_injective p
  have heq : classifyFullLevel β = (𝟙 (Spec (CommRingCat.of K⟦X⟧))) ≫ classifyFullLevel α := by
    simpa only [Category.id_comp] using hmap.symm
  obtain ⟨σ, hσ, _⟩ :=
    (classifyFullLevel_eq_iff_strictlyHenselian hN hlevel rfl rfl β α _).mp heq
  have hbaseIso : IsIso σ.base := hσ.symm ▸ inferInstanceAs (IsIso (𝟙 _))
  have htotalIso : IsIso σ.total := σ.isPullback.isIso_fst_of_isIso
  have he := σ.isPullback.w
  have hzero := σ.zero_total
  rw [hσ, Category.comp_id] at he
  rw [hσ, Category.id_comp] at hzero
  exact irreducible_hasseCoeff_of_geom_iso Fact.out W f V (asIso σ.total) he hzero h

/-- At a strictly Henselian local moduli point through which a marked transverse disc
factors, an actual classified elliptic model has a simple Hasse zero. -/
theorem exists_hasse_uniformizer_of_classifying_factorization
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (k : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of K))
    (y : Spec (CommRingCat.of A) ⟶ fullLevelScheme K N)
    (hy : y ≫ (fullLevelSchemeOver K N hN hlevel).hom = k)
    (f : A →+* K⟦X⟧) [IsLocalHom f]
    (V : WeierstrassCurve K⟦X⟧) [V.IsElliptic]
    (β : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj (op (discModel K V)))
    (hFactor : Spec.map (CommRingCat.ofHom f) ≫ y = classifyFullLevel β)
    (h : Irreducible (hasseCoeff p V)) :
    ∃ (W : WeierstrassCurve A) (hW : W.IsElliptic),
      let _ : W.IsElliptic := hW
      ∃ (α : (ModuliProblem.gamma (Spec (CommRingCat.of K)) N).obj
        (op (EllObj.mk (Spec (CommRingCat.of A)) k W.toEllipticCurveGeom))),
        classifyFullLevel α = y ∧ Irreducible (hasseCoeff p W) := by
  obtain ⟨E, α₀, hα₀⟩ := classifyFullLevel_surjective_strictlyHenselian hN hlevel k y hy
  obtain ⟨W, hW, e, he, hzero⟩ := E.exists_iso_toEllipticCurveGeom
  let _ : W.IsElliptic := hW
  let Y := EllObj.mk (Spec (CommRingCat.of A)) k E
  let U := EllObj.mk (Spec (CommRingCat.of A)) k W.toEllipticCurveGeom
  let σ : U ⟶ Y :=
    { base := 𝟙 _
      base_structureMap := Category.id_comp _
      total := e.hom
      isPullback := IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
      zero_total := hzero.trans (Category.id_comp _).symm }
  let P := ModuliProblem.gamma (Spec (CommRingCat.of K)) N
  let α := P.map σ.op α₀
  have hα : classifyFullLevel α = y := by
    have hcomp := classifyFullLevel_map σ α₀
    change classifyFullLevel α = (𝟙 _) ≫ classifyFullLevel α₀ at hcomp
    exact hcomp.trans ((Category.id_comp _).trans hα₀)
  let s := Spec.map (CommRingCat.ofHom f)
  let m : fullLevelScheme K N ⟶ Spec (CommRingCat.of K) :=
    (fullLevelSchemeOver K N hN hlevel).hom
  have hs : s ≫ k = discBase K := calc
    _ = s ≫ y ≫ m := congrArg (s ≫ ·) hy.symm
    _ = (s ≫ y) ≫ m := (Category.assoc s y m).symm
    _ = classifyFullLevel β ≫ m := congrArg (· ≫ m) hFactor
    _ = _ := classifyFullLevel_comp_structure hN hlevel β
  let τ : discModel K (W.map f) ⟶ U :=
    { base := s
      base_structureMap := hs
      total := (toEllipticCurveGeomIso (W.map f)).hom ≫
        W.projModelBaseChange f ≫ (toEllipticCurveGeomIso W).inv
      isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange f
      zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange f }
  have hcmp : classifyFullLevel (P.map τ.op α) = classifyFullLevel β := by
    have hc := classifyFullLevel_map τ α
    change classifyFullLevel (P.map τ.op α) = s ≫ classifyFullLevel α at hc
    exact hc.trans ((congrArg (s ≫ ·) hα).trans hFactor)
  exact ⟨W, hW, α, hα,
    irreducible_hasseCoeff_of_equal_moduli_map N hN hlevel W f V _ β hcmp h⟩

end
end IgusaHasseLocal
