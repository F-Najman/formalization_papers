import Theorem11PencilHomogeneous
import Theorem11PencilField
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-! # Finite pencils on projective relative curves -/

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

local notation "ℬ" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "c₀" => projectiveLine.coord R (0 : Fin 2)
local notation "c₁" => projectiveLine.coord R (1 : Fin 2)

private def homogeneousRatio {d : ℕ} {a b : A} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) :
    Away 𝒜 a := Away.mk 𝒜 ha 1 b (by simpa using hb)

private def toPencilChart {d : ℕ} {a b : A} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d)
    (i : Fin 2) : Spec (.of (Away 𝒜 a)) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (homogeneousRatio 𝒜 ha hb)).toRingHom) ≫
    projectiveLine.polynomialChartι R i

private theorem toPencilChart_over {d : ℕ} {a b : A} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d)
    (i : Fin 2) : toPencilChart 𝒜 ha hb i ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 a))) := by
  rw [toPencilChart, Category.assoc, projectiveLine.polynomialChartι_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (Polynomial.aeval (homogeneousRatio 𝒜 ha hb)).commutes r

private theorem ratio_mul_on_overlap {d : ℕ} {a b : A} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) :
    awayMap 𝒜 hb rfl (homogeneousRatio 𝒜 ha hb) *
      awayMap 𝒜 ha (mul_comm a b) (homogeneousRatio 𝒜 hb ha) = 1 := by
  unfold homogeneousRatio
  rw [← awayMap_mk_one_eq_mul 𝒜 ha hb (a := b) (by simpa using hb)]
  simp

/-- The two projective-line charts agree on points with reciprocal affine coordinates. -/
theorem polynomialChart_agree {B : Type u} [CommRing B] [Algebra R B]
    (x y : B) (hxy : x * y = 1) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval x).toRingHom) ≫
        projectiveLine.polynomialChartι R 0 =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval y).toRingHom) ≫
        projectiveLine.polynomialChartι R 1 := by
  let r₀ := awayMap ℬ (projectiveLine.coord_mem R 1) (rfl : c₀ * c₁ = c₀ * c₁)
  let r₁ := awayMap ℬ (projectiveLine.coord_mem R 0) (mul_comm c₀ c₁)
  let t₀ := (projectiveLine.awayEquivPolynomial R 0).symm X
  let t₁ := (projectiveLine.awayEquivPolynomial R 1).symm X
  let e₀ := (Polynomial.aeval x).toRingHom.comp (projectiveLine.awayEquivPolynomial R 0).toRingHom
  let e₁ := (Polynomial.aeval y).toRingHom.comp (projectiveLine.awayEquivPolynomial R 1).toRingHom
  let := r₀.toAlgebra
  have : IsLocalization.Away t₀ (Away ℬ (c₀ * c₁)) := by
    have H := Away.isLocalization_mul (projectiveLine.coord_mem R 0)
      (projectiveLine.coord_mem R 1) rfl one_ne_zero
    convert H using 2
    dsimp only [t₀]
    rw [projectiveLine.awayEquivPolynomial_symm_X]
    ext
    simp [Away.val_mk]
  have he₀ : e₀ t₀ = x := by
    change Polynomial.aeval x ((projectiveLine.awayEquivPolynomial R 0)
      ((projectiveLine.awayEquivPolynomial R 0).symm X)) = x
    rw [AlgEquiv.apply_symm_apply, aeval_X]
  have he₁ : e₁ t₁ = y := by
    change Polynomial.aeval y ((projectiveLine.awayEquivPolynomial R 1)
      ((projectiveLine.awayEquivPolynomial R 1).symm X)) = y
    rw [AlgEquiv.apply_symm_apply, aeval_X]
  have hu : IsUnit x := ⟨⟨x, y, hxy, (mul_comm y x).trans hxy⟩, rfl⟩
  let l := IsLocalization.Away.lift (S := Away ℬ (c₀ * c₁)) (g := e₀) t₀ (he₀ ▸ hu)
  have hl₀ (z : Away ℬ c₀) : l (r₀ z) = e₀ z := IsLocalization.Away.lift_eq _ _ _
  have hl₁X : l (r₁ t₁) = y := by
    have h := congrArg l (projectiveLine.coordinateFractions_mul R)
    change l (r₀ t₀ * r₁ t₁) = l 1 at h
    rw [map_mul, map_one, hl₀, he₀] at h
    calc
      l (r₁ t₁) = (y * x) * l (r₁ t₁) := by rw [mul_comm y x, hxy, one_mul]
      _ = y := by rw [mul_assoc, h, mul_one]
  have hl₁ : l.comp r₁ = e₁ := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := (projectiveLine.awayEquivPolynomial R 1).symm.surjective z
    change ((l.comp r₁).comp (projectiveLine.awayEquivPolynomial R 1).symm.toRingHom) p =
      (e₁.comp (projectiveLine.awayEquivPolynomial R 1).symm.toRingHom) p
    congr 1
    apply Polynomial.ringHom_ext
    · intro r
      change l (r₁ ((projectiveLine.awayEquivPolynomial R 1).symm (C r))) =
        Polynomial.aeval y ((projectiveLine.awayEquivPolynomial R 1)
          ((projectiveLine.awayEquivPolynomial R 1).symm (C r)))
      rw [AlgEquiv.apply_symm_apply, aeval_C, ← Polynomial.algebraMap_eq,
        AlgEquiv.commutes]
      rw [show r₁ (algebraMap R (Away ℬ c₁) r) = r₀ (algebraMap R (Away ℬ c₀) r) by
        simp [r₁, r₀, awayMap_algebraMap], hl₀]
      change Polynomial.aeval x ((projectiveLine.awayEquivPolynomial R 0)
        (algebraMap R (Away ℬ c₀) r)) = _
      rw [AlgEquiv.commutes, AlgHom.commutes]
    · change l (r₁ t₁) = e₁ t₁
      exact hl₁X.trans he₁.symm
  let p := Spec.map (CommRingCat.ofHom l)
  have h₀ : p ≫ Spec.map (CommRingCat.ofHom r₀) = Spec.map (CommRingCat.ofHom e₀) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show l.comp r₀ = e₀ from RingHom.ext hl₀]
  have h₁ : p ≫ Spec.map (CommRingCat.ofHom r₁) = Spec.map (CommRingCat.ofHom e₁) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hl₁]
  simp only [projectiveLine.polynomialChartι_def, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom e₀) ≫ projectiveLine.awayι R 0 =
    Spec.map (CommRingCat.ofHom e₁) ≫ projectiveLine.awayι R 1
  rw [← h₀, ← h₁, Category.assoc, Category.assoc]
  dsimp only [r₀, r₁, projectiveLine.awayι]
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

private theorem toPencilChart_overlap {d : ℕ} {a b : A} (hd : 0 < d)
    (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) :
    pullback.fst (Proj.awayι 𝒜 a ha hd) (Proj.awayι 𝒜 b hb hd) ≫ toPencilChart 𝒜 ha hb 0 =
      pullback.snd _ _ ≫ toPencilChart 𝒜 hb ha 1 := by
  apply Proj.pullback_fst_awayι_comp_eq_snd_comp ha hd hb hd
  let r₀ := awayMap 𝒜 hb (rfl : a * b = a * b)
  let r₁ := awayMap 𝒜 ha (mul_comm a b)
  let x := r₀ (homogeneousRatio 𝒜 ha hb)
  let y := r₁ (homogeneousRatio 𝒜 hb ha)
  have he {t : A} (f : Away 𝒜 t →+* Away 𝒜 (a * b))
      (hf : ∀ r : R, f (algebraMap R (Away 𝒜 t) r) = algebraMap R _ r)
      (z : Away 𝒜 t) : f.comp (Polynomial.aeval (R := R) z).toRingHom =
        (Polynomial.aeval (R := R) (f z)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [hf]
    · simp
  have h₀ := he r₀ (awayMap_algebraMap (𝒜 := 𝒜) hb rfl) (homogeneousRatio 𝒜 ha hb)
  have h₁ := he r₁ (awayMap_algebraMap (𝒜 := 𝒜) ha (mul_comm a b)) (homogeneousRatio 𝒜 hb ha)
  simp only [toPencilChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom (r₀.comp _)) ≫ _ =
    Spec.map (CommRingCat.ofHom (r₁.comp _)) ≫ _
  rw [h₀, h₁]
  exact polynomialChart_agree x y (ratio_mul_on_overlap 𝒜 ha hb)

private theorem toPencilChart_preimage {d : ℕ} {a b : A} (hd : 0 < d)
    (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) (i : Fin 2) :
    toPencilChart 𝒜 ha hb i ⁻¹ᵁ Proj.basicOpen ℬ (projectiveLine.coord R i.rev) =
      Proj.awayι 𝒜 a ha hd ⁻¹ᵁ Proj.basicOpen 𝒜 b := by
  rw [toPencilChart, Scheme.Hom.comp_preimage,
    projectiveLine.polynomialChartι_preimage_basicOpen_rev, SpecMap_preimage_basicOpen,
    Proj.awayι_preimage_basicOpen 𝒜 ha hd hb hd]
  have hp : Away.isLocalizationElem ha hb = (homogeneousRatio 𝒜 ha hb) ^ d := by
    apply HomogeneousLocalization.val_injective
    simp [homogeneousRatio, Away.isLocalizationElem, HomogeneousLocalization.val_pow,
      Localization.mk_pow]
  rw [hp, PrimeSpectrum.basicOpen_pow _ _ hd]
  congr 1
  exact aeval_X _

section Gluing

variable {X : Scheme.{u}} (j : X ⟶ Proj 𝒜)
variable {d : ℕ} (hd : 0 < d) (a : Fin 2 → 𝒜 d)

private abbrev pencilOpen (i : Fin 2) : X.Opens := j ⁻¹ᵁ Proj.basicOpen 𝒜 (a i : A)

private def liftPencilOpen (i : Fin 2) :
    (pencilOpen 𝒜 j a i).toScheme ⟶ Spec (.of (Away 𝒜 (a i : A))) :=
  IsOpenImmersion.lift (Proj.awayι 𝒜 (a i : A) (a i).property hd)
    ((pencilOpen 𝒜 j a i).ι ≫ j) (by
      rintro _ ⟨x, rfl⟩
      rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
      exact x.property)

@[reassoc]
private theorem liftPencilOpen_fac (i : Fin 2) :
    liftPencilOpen 𝒜 j hd a i ≫ Proj.awayι 𝒜 (a i : A) (a i).property hd =
      (pencilOpen 𝒜 j a i).ι ≫ j := IsOpenImmersion.lift_fac _ _ _

private def localPencil (i : Fin 2) : (pencilOpen 𝒜 j a i).toScheme ⟶ projectiveLine R :=
  liftPencilOpen 𝒜 j hd a i ≫ toPencilChart 𝒜 (a i).property (a i.rev).property i

private theorem localPencil_agree_zero_one :
    pullback.fst (pencilOpen 𝒜 j a 0).ι (pencilOpen 𝒜 j a 1).ι ≫ localPencil 𝒜 j hd a 0 =
      pullback.snd _ _ ≫ localPencil 𝒜 j hd a 1 := by
  let p := pullback.fst (pencilOpen 𝒜 j a 0).ι (pencilOpen 𝒜 j a 1).ι
  let q := pullback.snd (pencilOpen 𝒜 j a 0).ι (pencilOpen 𝒜 j a 1).ι
  let m : pullback (pencilOpen 𝒜 j a 0).ι (pencilOpen 𝒜 j a 1).ι ⟶
      pullback (Proj.awayι 𝒜 (a 0 : A) (a 0).property hd)
        (Proj.awayι 𝒜 (a 1 : A) (a 1).property hd) :=
    pullback.lift (p ≫ liftPencilOpen 𝒜 j hd a 0) (q ≫ liftPencilOpen 𝒜 j hd a 1) (by
      simp only [Category.assoc, liftPencilOpen_fac]
      rw [← Category.assoc, ← Category.assoc, show p ≫ _ = q ≫ _ from pullback.condition])
  simpa only [localPencil, ← Category.assoc, m, pullback.lift_fst, pullback.lift_snd] using
    congrArg (m ≫ ·) (toPencilChart_overlap 𝒜 hd (a 0).property (a 1).property)

private theorem localPencil_agree (i k : Fin 2) :
    pullback.fst (pencilOpen 𝒜 j a i).ι (pencilOpen 𝒜 j a k).ι ≫ localPencil 𝒜 j hd a i =
      pullback.snd _ _ ≫ localPencil 𝒜 j hd a k := by
  fin_cases i <;> fin_cases k
  · congr 1
    exact (cancel_mono _).mp pullback.condition
  · exact localPencil_agree_zero_one 𝒜 j hd a
  · apply (cancel_epi (pullbackSymmetry _ _).hom).mp
    simpa using (localPencil_agree_zero_one 𝒜 j hd a).symm
  · congr 1
    exact (cancel_mono _).mp pullback.condition

variable (hc : ⨆ i, pencilOpen 𝒜 j a i = ⊤)

private def pencil : X ⟶ projectiveLine R :=
  (X.openCoverOfIsOpenCover (pencilOpen 𝒜 j a) (.mk hc)).glueMorphisms
    (localPencil 𝒜 j hd a) (localPencil_agree 𝒜 j hd a)

private theorem ι_pencil (i : Fin 2) :
    (pencilOpen 𝒜 j a i).ι ≫ pencil 𝒜 j hd a hc = localPencil 𝒜 j hd a i :=
  Scheme.Cover.ι_glueMorphisms _ _ _ _

private theorem localPencil_mem (i k : Fin 2) (x : pencilOpen 𝒜 j a i) :
    localPencil 𝒜 j hd a i x ∈ Proj.basicOpen ℬ (projectiveLine.coord R k) ↔
      x.val ∈ pencilOpen 𝒜 j a k := by
  by_cases h : k = i
  · subst k
    refine iff_of_true ?_ x.property
    rw [← projectiveLine.opensRange_polynomialChartι]
    exact ⟨_, rfl⟩
  · have hk : k = i.rev := by fin_cases i <;> fin_cases k <;> simp_all
    subst k
    have hl := SetLike.ext_iff.mp (toPencilChart_preimage 𝒜 hd (a i).property
      (a i.rev).property i) (liftPencilOpen 𝒜 j hd a i x)
    change localPencil 𝒜 j hd a i x ∈ Proj.basicOpen ℬ (projectiveLine.coord R i.rev) ↔
      Proj.awayι 𝒜 (a i : A) (a i).property hd (liftPencilOpen 𝒜 j hd a i x) ∈
        Proj.basicOpen 𝒜 (a i.rev : A) at hl
    have e : Proj.awayι 𝒜 (a i : A) (a i).property hd (liftPencilOpen 𝒜 j hd a i x) = j x.val :=
      congrArg (fun m : (pencilOpen 𝒜 j a i).toScheme ⟶ Proj 𝒜 ↦ m x)
        (liftPencilOpen_fac 𝒜 j hd a i)
    exact hl.trans (by rw [e]; rfl)

private theorem pencil_preimage (k : Fin 2) :
    pencil 𝒜 j hd a hc ⁻¹ᵁ Proj.basicOpen ℬ (projectiveLine.coord R k) =
      pencilOpen 𝒜 j a k := by
  ext x
  have hx : x ∈ ⨆ i, pencilOpen 𝒜 j a i := hc ▸ TopologicalSpace.Opens.mem_top x
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let y : pencilOpen 𝒜 j a i := ⟨x, hi⟩
  have he : pencil 𝒜 j hd a hc x = localPencil 𝒜 j hd a i y :=
    congrArg (fun g : (pencilOpen 𝒜 j a i).toScheme ⟶ projectiveLine R ↦ g y)
      (ι_pencil 𝒜 j hd a hc i)
  change pencil 𝒜 j hd a hc x ∈ Proj.basicOpen ℬ (projectiveLine.coord R k) ↔
    x ∈ pencilOpen 𝒜 j a k
  rw [he]
  exact localPencil_mem 𝒜 j hd a i k y

private theorem pencil_over :
    pencil 𝒜 j hd a hc ≫ (projectiveLine R ↘ Spec (.of R)) = j ≫ Proj.toSpecCoeff 𝒜 := by
  apply (X.openCoverOfIsOpenCover (pencilOpen 𝒜 j a) (.mk hc)).hom_ext
  intro i
  change Fin 2 at i
  change (pencilOpen 𝒜 j a i).ι ≫ pencil 𝒜 j hd a hc ≫ (projectiveLine R ↘ Spec (.of R)) =
    (pencilOpen 𝒜 j a i).ι ≫ j ≫ Proj.toSpecCoeff 𝒜
  rw [← Category.assoc, ι_pencil, localPencil, Category.assoc, toPencilChart_over,
    ← Proj.awayι_toSpecCoeff 𝒜 (a i).property hd, ← Category.assoc, liftPencilOpen_fac,
    Category.assoc]

end Gluing

/-- A projective relative curve over a local ring has a finite map to the
projective line over the base, provided its closed fibre is an integral
Noetherian curve. -/
theorem exists_finite_to_projectiveLine_of_isProjectiveOver
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [X.IsProjectiveOver R] {C : Scheme.{u}} (p : C ⟶ X)
    (r : C ⟶ Spec (.of (IsLocalRing.ResidueField R)))
    (hC : IsPullback p r (X ↘ Spec (.of R)) (CommRingCat.localClosedPoint (.of R)))
    [IrreducibleSpace C] [TopologicalSpace.NoetherianSpace C]
    (hDim : topologicalKrullDim C ≤ 1) :
    ∃ g : X ⟶ projectiveLine R, IsFinite g ∧ g.IsOver (Spec (.of R)) := by
  obtain ⟨n, j, hj, hjR⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi R (X := X)
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R)
  obtain ⟨d, hd, a₀, ha₀, a₁, ha₁, hab⟩ :=
    exists_homogeneous_basicOpen_pair_of_localClosedFibre 𝒜
      (X ↘ Spec (.of R)) j p r hC hDim
  let a : Fin 2 → 𝒜 d := ![⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩]
  have hc : ⨆ i, pencilOpen 𝒜 j a i = ⊤ := by
    apply top_unique
    rw [← hab]
    exact sup_le (le_iSup (pencilOpen 𝒜 j a) 0) (le_iSup (pencilOpen 𝒜 j a) 1)
  let g := pencil 𝒜 j hd a hc
  have hq : g ≫ (projectiveLine R ↘ Spec (.of R)) = (X ↘ Spec (.of R)) := by
    rw [pencil_over 𝒜 j hd a hc]
    change j ≫ TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 2) → R) = _
    exact comp_over j _
  have : IsProper (g ≫ (projectiveLine R ↘ Spec (.of R))) := by
    rw [hq]
    infer_instance
  have : IsProper g := .of_comp g (projectiveLine R ↘ Spec (.of R))
  have hg : IsAffineHom g := by
    refine isAffineHom_of_forall_exists_isAffineOpen g fun z ↦ ?_
    have hz : z ∈ ⨆ i, Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
      (projectiveLine.coord R i) :=
      (projectiveLine.iSup_basicOpen_coord_eq_top R) ▸ TopologicalSpace.Opens.mem_top z
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    refine ⟨_, hi, projectiveLine.isAffineOpen_basicOpen_coord R i, ?_⟩
    rw [pencil_preimage 𝒜 j hd a hc i]
    exact (Proj.isAffineOpen_basicOpen 𝒜 (a i : SymmetricAlgebra R (Fin (n + 2) → R))
      (a i).property hd).preimage j
  exact ⟨g, (IsFinite.iff_isProper_and_isAffineHom (f := g)).mpr ⟨inferInstance, hg⟩, ⟨hq⟩⟩

/-- A smooth proper geometrically integral relative curve over a local ring
admits a finite pencil over that ring as soon as the model is projective. -/
theorem exists_finite_to_projectiveLine_of_smooth_of_isProjectiveOver
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [X.IsProjectiveOver R] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
    [GeometricallyIntegral (X ↘ Spec (.of R))] :
    ∃ g : X ⟶ projectiveLine R, IsFinite g ∧ g.IsOver (Spec (.of R)) := by
  let q := X ↘ Spec (.of R)
  let k := IsLocalRing.ResidueField R
  let s := CommRingCat.localClosedPoint (.of R)
  let C := pullback q s
  let r : C ⟶ Spec (.of k) := pullback.snd q s
  let p : C ⟶ X := pullback.fst q s
  have hC : IsPullback p r q s := .of_hasPullback q s
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral (f := q) s p r hC
  have : IsProper r := inferInstanceAs (IsProper (pullback.snd q s))
  have : SmoothOfRelativeDimension 1 r := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd q s))
  have : IsNoetherian C := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType r
  let : C.Over (Spec (.of k)) := ⟨r⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper r›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 r›
  have : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  exact exists_finite_to_projectiveLine_of_isProjectiveOver p r hC
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le

#print axioms exists_finite_to_projectiveLine_of_smooth_of_isProjectiveOver

#print axioms exists_finite_to_projectiveLine_of_isProjectiveOver

end
end GonalityDensity
