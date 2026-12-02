import DensityGrassmannianAffineQuotient
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Tilde.PullbackSections
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-! # The classifying map of a finite locally free evaluation quotient -/

open AlgebraicGeometry CategoryTheory TensorProduct
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules Module.Grassmannian

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  (V : ModuleCat.{u} R) (E : FiniteLocallyFreeSheaf X)
  (π : (pullback f).obj (tilde V) ⟶ E.obj)

private abbrev affineCoefficients (A : CommRingCat.{u}) := Γ(Spec A, (⊤ : (Spec A).Opens))

private abbrev evaluationBundle {A : CommRingCat.{u}} (a : Spec A ⟶ X) :=
  (FiniteLocallyFreeSheaf.pullback a).obj E

private abbrev evaluationCoeff {A : CommRingCat.{u}} (a : Spec A ⟶ X) :=
  (a ≫ f).sectionsAlgebra (⊤ : (Spec A).Opens)

private abbrev ATop (A : CommRingCat.{u}) : IsAffineOpen (⊤ : (Spec A).Opens) :=
  isAffineOpen_top (Spec A)

def evaluationPullback {Y : Scheme.{u}} (a : Y ⟶ X) :
    (pullback (a ≫ f)).obj (tilde V) ⟶ ((FiniteLocallyFreeSheaf.pullback a).obj E).obj :=
  (pullbackComp a f).inv.app (tilde V) ≫ (pullback a).map π

private def evaluationQuotient {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    letI := evaluationCoeff f a
    affineCoefficients A ⊗[R] V →ₗ[affineCoefficients A] Γ((evaluationBundle E a).obj, ⊤) :=
  letI := evaluationCoeff f a
  let e := evaluationPullback f V E π a
  let φ : Γ((pullback (a ≫ f)).obj (tilde V), ⊤) →ₗ[affineCoefficients A]
      Γ((evaluationBundle E a).obj, ⊤) :=
    { toFun := e.app ⊤
      map_add' := map_add _
      map_smul' := e.app_smul }
  φ.comp ((a ≫ f).pullbackTildeSectionsEquiv V (ATop A)).toLinearMap

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem evaluationQuotient_tmul {A : CommRingCat.{u}} (a : Spec A ⟶ X)
    (r : affineCoefficients A) (v : V) :
    letI := evaluationCoeff f a
    evaluationQuotient f V E π a (r ⊗ₜ[R] v) =
      r • a.pullbackSectionsLE E.obj ⊤ ⊤ (fun _ _ ↦ trivial)
        (π.app ⊤ (f.pullbackTildeSections V ⊤ v)) := by
  let := evaluationCoeff f a
  change (evaluationPullback f V E π a).app ⊤
      ((a ≫ f).pullbackTildeSectionsEquiv V (ATop A) (r ⊗ₜ v)) = _
  rw [Scheme.Hom.pullbackTildeSectionsEquiv_tmul, Scheme.Modules.Hom.app_smul]
  congr 1
  simp only [evaluationPullback, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  let v' : Γ(tilde V, (⊤ : (Spec (.of R)).Opens)) := @tildeToTop (CommRingCat.of R) V v
  have hComp := Scheme.Hom.pullbackSectionsLE_comp f (tilde V) ⊤ a ⊤
    (fun _ _ ↦ trivial) (W := (⊤ : (Spec A).Opens)) (fun _ _ ↦ trivial) v'
  exact (congrArg (((pullback a).map π).app ⊤) hComp).trans
    (Scheme.Hom.pullbackSectionsLE_naturality a ((pullback f).obj (tilde V)) ⊤ ⊤
      (fun _ _ ↦ trivial) π (f.pullbackTildeSections V ⊤ v))

variable [Epi π] {d : ℕ} (hRank : ∀ x : X, E.rank x = d)

set_option backward.isDefEq.respectTransparency false in
private theorem evaluationQuotient_surjective {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    Function.Surjective (evaluationQuotient f V E π a) := by
  let := evaluationCoeff f a
  let _ := (pullbackPushforwardAdjunction a).isLeftAdjoint
  let _ := Functor.preservesEpimorphisms_of_isLeftAdjoint (pullback a)
  have : Epi (evaluationPullback f V E π a) := inferInstanceAs
    (Epi ((pullbackComp a f).inv.app (tilde V) ≫ (pullback a).map π))
  have hs := (evaluationPullback f V E π a).app_surjective_of_epi_of_isAffineOpen ⊤ (ATop A)
  exact hs.comp ((a ≫ f).pullbackTildeSectionsEquiv V (ATop A)).surjective

include hRank in
private theorem evaluationQuotient_rank {A : CommRingCat.{u}} (a : Spec A ⟶ X)
    (p : PrimeSpectrum (affineCoefficients A)) :
    Module.rankAtStalk Γ((evaluationBundle E a).obj, ⊤) p = d := by
  let M := evaluationBundle E a
  exact (M.rankAtStalk_sections (ATop A) p).trans
    ((FiniteLocallyFreeSheaf.rank_pullback_apply a E _).trans (hRank _))

private def evaluationPoint {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    letI := evaluationCoeff f a
    G(d, affineCoefficients A ⊗[R] V; affineCoefficients A) := by
  letI := evaluationCoeff f a
  let M := (evaluationBundle E a)
  have hFP := (M.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp M.property) ⊤ (ATop A)
  letI := hFP.1
  letI := hFP.2
  refine ofSurjective (evaluationQuotient f V E π a)
    (evaluationQuotient_surjective f V E π a) (evaluationQuotient_rank E hRank a)

set_option backward.isDefEq.respectTransparency false in
private def evaluationCoeffHom {A B : CommRingCat.{u}} (t : Spec B ⟶ Spec A) (a : Spec A ⟶ X) :
    letI := evaluationCoeff f a
    letI := evaluationCoeff f (t ≫ a)
    affineCoefficients A →ₐ[R] affineCoefficients B := by
  letI := evaluationCoeff f a
  letI := evaluationCoeff f (t ≫ a)
  refine ⟨t.appTop.hom, ?_⟩
  intro x
  rw [Scheme.Hom.algebraMap_sections, Scheme.Hom.algebraMap_sections]
  change (((ΓSpecIso (.of R)).inv ≫ (a ≫ f).appTop) ≫ t.appTop).hom x =
    ((ΓSpecIso (.of R)).inv ≫ ((t ≫ a) ≫ f).appTop).hom x
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private def evaluationQuotientChange {A B : CommRingCat.{u}} (t : Spec B ⟶ Spec A) (a : Spec A ⟶ X) :
    Γ((evaluationBundle E a).obj, ⊤) →ₛₗ[t.appTop.hom] Γ((evaluationBundle E (t ≫ a)).obj, ⊤) :=
  { toFun := fun z ↦ ((pullbackComp t a).hom.app E.obj).app ⊤
      (t.pullbackSectionsLE (evaluationBundle E a).obj ⊤ ⊤ (fun _ _ ↦ trivial) z)
    map_add' := by intro x y; rw [map_add, map_add]
    map_smul' := by
      intro r x
      rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]
      rfl }

set_option backward.isDefEq.respectTransparency false in
omit [Epi π] in
private theorem evaluationQuotient_naturality {A B : CommRingCat.{u}}
    (t : Spec B ⟶ Spec A) (a : Spec A ⟶ X) :
    letI := evaluationCoeff f a
    letI := evaluationCoeff f (t ≫ a)
    ∀ z : affineCoefficients A ⊗[R] V,
      evaluationQuotient f V E π (t ≫ a) ((evaluationCoeffHom f t a).toLinearMap.rTensor V z) =
        evaluationQuotientChange E t a (evaluationQuotient f V E π a z) := by
  let := evaluationCoeff f a
  let := evaluationCoeff f (t ≫ a)
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    rw [LinearMap.rTensor_tmul, evaluationQuotient_tmul, evaluationQuotient_tmul, map_smulₛₗ]
    have hc : t.appTop.hom r = evaluationCoeffHom f t a r := rfl
    rw [hc]
    congr 1
    simp only [evaluationQuotientChange, LinearMap.coe_mk, AddHom.coe_mk]
    exact (Scheme.Hom.pullbackSectionsLE_comp_hom a E.obj ⊤ t ⊤
      (fun _ _ ↦ trivial) (W := (⊤ : (Spec B).Opens)) (fun _ _ ↦ trivial)
      (π.app ⊤ (f.pullbackTildeSections V ⊤ v))).symm

include hRank in
set_option backward.isDefEq.respectTransparency false in
private theorem evaluationPoint_naturality {A B : CommRingCat.{u}}
    (t : Spec B ⟶ Spec A) (a : Spec A ⟶ X) :
    letI := evaluationCoeff f a
    letI := evaluationCoeff f (t ≫ a)
    evaluationPoint f V E π hRank (t ≫ a) =
      map (evaluationCoeffHom f t a) (evaluationPoint f V E π hRank a) := by
  let := evaluationCoeff f a
  let := evaluationCoeff f (t ≫ a)
  let P := evaluationBundle E a
  let Q := evaluationBundle E (t ≫ a)
  obtain ⟨_, _⟩ := P.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp P.property ⊤ (ATop A)
  obtain ⟨_, _⟩ := Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp Q.property ⊤ (ATop B)
  symm
  exact map_grassmannian_ofSurjective_eq_of_ker (evaluationCoeffHom f t a)
    (evaluationQuotient f V E π a) (evaluationQuotient f V E π (t ≫ a))
    (evaluationQuotient_surjective f V E π a) (evaluationQuotient_surjective f V E π (t ≫ a))
    (evaluationQuotient_rank E hRank a) (evaluationQuotient_rank E hRank (t ≫ a)) (fun x hx ↦ by
      rw [evaluationQuotient_naturality, hx, map_zero])

private def evaluationSchemePoint {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    Spec A ⟶ Module.Grassmannian.scheme R V d :=
  letI := evaluationCoeff f a
  (Spec A).toSpecΓ ≫ toSchemeHom (A := affineCoefficients A) (evaluationPoint f V E π hRank a)

include hRank in
set_option backward.isDefEq.respectTransparency false in
private theorem evaluationSchemePoint_naturality {A B : CommRingCat.{u}}
    (t : Spec B ⟶ Spec A) (a : Spec A ⟶ X) :
    evaluationSchemePoint f V E π hRank (t ≫ a) =
      t ≫ evaluationSchemePoint f V E π hRank a := by
  let := evaluationCoeff f a
  let := evaluationCoeff f (t ≫ a)
  simp only [evaluationSchemePoint]
  rw [evaluationPoint_naturality, toSchemeHom_map, ← Category.assoc]
  exact congrArg (· ≫ toSchemeHom (A := affineCoefficients A)
    (evaluationPoint f V E π hRank a)) (Scheme.toSpecΓ_naturality t).symm

/-- A surjective evaluation map onto a finite locally free sheaf of constant rank
classifies a morphism to the Grassmannian. -/
def grassmannianOfEvaluation :
    X ⟶ Module.Grassmannian.scheme R V d :=
  Scheme.homOfAffinePoints (evaluationSchemePoint f V E π hRank)
    (evaluationSchemePoint_naturality f V E π hRank)

/-- The classifying morphism evaluates on every affine test as its evaluation quotient. -/
theorem comp_grassmannianOfEvaluation {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    a ≫ grassmannianOfEvaluation f V E π hRank = evaluationSchemePoint f V E π hRank a :=
  Scheme.comp_homOfAffinePoints _ (evaluationSchemePoint_naturality f V E π hRank) _

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The classifying morphism lies over the same coefficient scheme. -/
theorem grassmannianOfEvaluation_over :
    grassmannianOfEvaluation f V E π hRank ≫ toSpec R V d = f := by
  apply Scheme.hom_ext_of_forall_spec
  intro A a
  let := evaluationCoeff f a
  rw [← Category.assoc, comp_grassmannianOfEvaluation]
  simp only [evaluationSchemePoint, Category.assoc, toSchemeHom_toSpec]
  change (Spec A).toSpecΓ ≫ Spec.map ((ΓSpecIso (.of R)).inv ≫ (a ≫ f).appTop) = a ≫ f
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc (a ≫ f), toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The kernel of the evaluation quotient after an affine test. -/
def grassmannianEvaluationKernel {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    letI := evaluationCoeff f a
    Submodule (affineCoefficients A) (affineCoefficients A ⊗[R] V) :=
  letI := evaluationCoeff f a
  LinearMap.ker (evaluationQuotient f V E π a)

omit [Epi π] in
/-- The kernel over an affine test is the kernel of the actual pulled-back sheaf
map on global sections, under the canonical tensor-product identification. -/
theorem mem_grassmannianEvaluationKernel_iff {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    letI := (a ≫ f).sectionsAlgebra (⊤ : (Spec A).Opens)
    ∀ v : Γ(Spec A, (⊤ : (Spec A).Opens)) ⊗[R] V,
      v ∈ grassmannianEvaluationKernel f V E π a ↔
        ((pullbackComp a f).inv.app (tilde V) ≫ (pullback a).map π).app ⊤
          (((a ≫ f).pullbackTildeSectionsEquiv V (isAffineOpen_top (Spec A))) v) = 0 :=
  fun _ ↦ Iff.rfl

private theorem testedSectionKernel_eq_of_heq {A : CommRingCat.{u}}
    {b₁ b₂ : Spec A ⟶ Spec (.of R)} (h : b₁ = b₂)
    {F₁ F₂ : (Spec A).Modules}
    (φ₁ : (pullback b₁).obj (tilde V) ⟶ F₁)
    (φ₂ : (pullback b₂).obj (tilde V) ⟶ F₂)
    (hK : HEq
      (letI := b₁.sectionsAlgebra (⊤ : (Spec A).Opens)
       LinearMap.ker
        (({ toFun := φ₁.app ⊤, map_add' := map_add _, map_smul' := φ₁.app_smul } :
          Γ((pullback b₁).obj (tilde V), ⊤) →ₗ[affineCoefficients A] Γ(F₁, ⊤)).comp
            (b₁.pullbackTildeSectionsEquiv V (ATop A)).toLinearMap))
      (letI := b₂.sectionsAlgebra (⊤ : (Spec A).Opens)
       LinearMap.ker
        (({ toFun := φ₂.app ⊤, map_add' := map_add _, map_smul' := φ₂.app_smul } :
          Γ((pullback b₂).obj (tilde V), ⊤) →ₗ[affineCoefficients A] Γ(F₂, ⊤)).comp
            (b₂.pullbackTildeSectionsEquiv V (ATop A)).toLinearMap))) :
    ∀ v : Γ((pullback b₁).obj (tilde V), ⊤),
      (φ₁.app ⊤ v = 0) ↔
      (φ₂.app ⊤ (((pullbackCongr h).hom.app (tilde V)).app ⊤ v) = 0) := by
  subst b₂
  let := b₁.sectionsAlgebra (⊤ : (Spec A).Opens)
  intro v
  let e := b₁.pullbackTildeSectionsEquiv V (ATop A)
  have he := SetLike.ext_iff.mp (eq_of_heq hK) (e.symm v)
  change (φ₁.app ⊤ (e (e.symm v)) = 0) ↔ (φ₂.app ⊤ (e (e.symm v)) = 0) at he
  simpa only [e.apply_symm_apply, pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using he

omit [Epi π] in
/-- Equal Grassmannian kernels give equal vanishing conditions on sections on the
common affine test over the coefficient field. -/
theorem testedSectionKernel_eq_of_grassmannianEvaluationKernel_heq {A : CommRingCat.{u}}
    {a b : Spec A ⟶ X} (h : a ≫ f = b ≫ f)
    (hK : HEq (grassmannianEvaluationKernel f V E π a) (grassmannianEvaluationKernel f V E π b)) :
    ∀ v : Γ((pullback (a ≫ f)).obj (tilde V), ⊤),
      ((evaluationPullback f V E π a).app ⊤ v = 0) ↔
      ((evaluationPullback f V E π b).app ⊤
        (((pullbackCongr h).hom.app (tilde V)).app ⊤ v) = 0) :=
  testedSectionKernel_eq_of_heq V h (evaluationPullback f V E π a)
    (evaluationPullback f V E π b) hK

private theorem evaluationKernel_heq_of_toSchemeHom_eq {A : CommRingCat.{u}}
    (r s : Algebra R (affineCoefficients A)) (h : r = s)
    (P : letI := r; G(d, affineCoefficients A ⊗[R] V; affineCoefficients A))
    (Q : letI := s; G(d, affineCoefficients A ⊗[R] V; affineCoefficients A))
    (he : (letI := r; toSchemeHom (A := affineCoefficients A) P) =
      (letI := s; toSchemeHom (A := affineCoefficients A) Q)) :
    HEq (letI := r; P.toSubmodule) (letI := s; Q.toSubmodule) := by
  subst s
  let := r
  exact heq_of_eq (congrArg toSubmodule (toSchemeHom_injective he))

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two affine tests with the same image in the Grassmannian have the same section kernel. -/
theorem grassmannianEvaluationKernel_heq_of_comp_eq {A : CommRingCat.{u}}
    {a b : Spec A ⟶ X} (h : a ≫ grassmannianOfEvaluation f V E π hRank =
      b ≫ grassmannianOfEvaluation f V E π hRank) :
    HEq (grassmannianEvaluationKernel f V E π a) (grassmannianEvaluationKernel f V E π b) := by
  have hBase : a ≫ f = b ≫ f := by
    rw [← grassmannianOfEvaluation_over f V E π hRank, ← Category.assoc, h, Category.assoc]
  have hCoeff : evaluationCoeff f a = evaluationCoeff f b :=
    congrArg (fun z : Spec A ⟶ Spec (.of R) ↦ z.sectionsAlgebra ⊤) hBase
  rw [comp_grassmannianOfEvaluation, comp_grassmannianOfEvaluation] at h
  simp only [evaluationSchemePoint] at h
  have hCancel := (cancel_epi (Spec A).toSpecΓ).mp h
  exact evaluationKernel_heq_of_toSchemeHom_eq V (d := d)
    (evaluationCoeff f a) (evaluationCoeff f b) hCoeff
    (evaluationPoint f V E π hRank a) (evaluationPoint f V E π hRank b) hCancel

set_option backward.isDefEq.respectTransparency false in
/-- Affine sections that recover the parameter give a monomorphism into the Grassmannian. -/
theorem mono_grassmannianOfEvaluation
    (hKernel : ∀ (A : CommRingCat.{u}) (a b : Spec A ⟶ X),
      a ≫ f = b ≫ f →
      HEq (grassmannianEvaluationKernel f V E π a) (grassmannianEvaluationKernel f V E π b) →
        a = b) :
    Mono (grassmannianOfEvaluation f V E π hRank) := by
  let j := grassmannianOfEvaluation f V E π hRank
  refine ⟨fun {T} a b hab ↦ Scheme.hom_ext_of_forall_spec (fun A t ↦ ?_)⟩
  have hBase : a ≫ f = b ≫ f := by
    rw [← grassmannianOfEvaluation_over f V E π hRank, ← Category.assoc, hab, Category.assoc]
  have hBase' : (t ≫ a) ≫ f = (t ≫ b) ≫ f := by
    simp only [Category.assoc, hBase]
  have hc : (t ≫ a) ≫ j = (t ≫ b) ≫ j := by simp only [j, Category.assoc, hab]
  exact hKernel A (t ≫ a) (t ≫ b) hBase'
    (grassmannianEvaluationKernel_heq_of_comp_eq f V E π hRank hc)

#print axioms grassmannianOfEvaluation_over
#print axioms mem_grassmannianEvaluationKernel_iff
#print axioms testedSectionKernel_eq_of_grassmannianEvaluationKernel_heq
#print axioms grassmannianEvaluationKernel_heq_of_comp_eq
#print axioms mono_grassmannianOfEvaluation

#print axioms grassmannianOfEvaluation
#print axioms comp_grassmannianOfEvaluation

end
end GonalityDensity
