import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Torsor
import TauCeti.AlgebraicGeometry.IrreducibleComponents.Geometric
import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating
import Mathlib.FieldTheory.Galois.Infinite

/-! # Irreducible components under a finite Galois base change -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AffineInvariantQuotient

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

local notation "s" => Spec.algebraMap k L
local notation "Y" => pullback f s
local notation "r" => pullback.fst f s
local notation "t" => pullback.snd f s

private abbrev galoisSquare {k L : Type u} [Field k] [Field L] [Algebra k L]
    [IsGalois k L] [FiniteDimensional k L] :=
  isPullback_specComap_of_isFiniteEtaleTorsor L (L ≃ₐ[k] L) k

/-- The automorphism on a base-changed scheme induced by the action on the scalar field. -/
def galoisOnBaseChange (σ : L ≃ₐ[k] L) : Y ⟶ Y :=
  pullback.map f s f s (𝟙 X) (specComap L (L ≃ₐ[k] L) σ) (𝟙 _)
    (by simp) (by simp [specComap_specAlgebraMap L (L ≃ₐ[k] L) k σ])

@[simp, reassoc]
theorem galoisOnBaseChange_fst (σ : L ≃ₐ[k] L) : galoisOnBaseChange f σ ≫ r = r := by
  simp [galoisOnBaseChange]

@[simp, reassoc]
theorem galoisOnBaseChange_snd (σ : L ≃ₐ[k] L) :
    galoisOnBaseChange f σ ≫ t = t ≫ specComap L (L ≃ₐ[k] L) σ := by
  simp [galoisOnBaseChange]

instance galoisOnBaseChange_isIso (σ : L ≃ₐ[k] L) :
    IsIso (galoisOnBaseChange f σ) := by
  refine ⟨⟨galoisOnBaseChange f σ⁻¹, ?_, ?_⟩⟩ <;>
    apply pullback.hom_ext <;>
    simp only [Category.assoc, galoisOnBaseChange_fst, galoisOnBaseChange_snd,
      galoisOnBaseChange_snd_assoc, Category.id_comp, ← specComap_mul,
      mul_inv_cancel, inv_mul_cancel, specComap_one, Category.comp_id]

variable [IsGalois k L] [FiniteDimensional k L]

set_option backward.isDefEq.respectTransparency.types false in
/-- Two points of a finite Galois base change lying over the same point differ by
one of the field automorphisms. -/
theorem exists_galoisOnBaseChange_eq {x y : ↥Y} (hxy : r x = r y) :
    ∃ σ : L ≃ₐ[k] L, galoisOnBaseChange f σ x = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := r) (g := r) x y hxy
  let P := pullback r r
  let a : P ⟶ Y := pullback.fst r r
  let b : P ⟶ Y := pullback.snd r r
  let n := P.fromSpecResidueField z
  let H := galoisSquare (k := k) (L := L)
  let F : (L ≃ₐ[k] L) → Scheme.{u} := fun _ ↦ Spec (.of L)
  have hab : a ≫ r = b ≫ r := pullback.condition
  have hcomm : (n ≫ a ≫ t) ≫ s = (n ≫ b ≫ t) ≫ s := by
    simp only [Category.assoc, ← pullback.condition (f := f) (g := s)]
    simpa only [Category.assoc] using congrArg (fun m : P ⟶ X ↦ n ≫ m ≫ f) hab
  let e : Spec (P.residueField z) ⟶ ∐ F := H.lift (n ≫ a ≫ t) (n ≫ b ≫ t) hcomm
  let v : Spec (P.residueField z) := default
  obtain ⟨⟨σ, w⟩, hw⟩ := (sigmaMk F).surjective (e v)
  rw [sigmaMk_mk] at hw
  let ι := Sigma.ι F σ
  have hι : Set.range e ⊆ Set.range ι := by
    rintro _ ⟨v', rfl⟩
    have hv : v' = v := Subsingleton.elim _ _
    exact ⟨w, hw.trans (congrArg e hv).symm⟩
  let m := IsOpenImmersion.lift ι e hι
  have hm : m ≫ ι = e := IsOpenImmersion.lift_fac ι e hι
  have ha : m = n ≫ a ≫ t := by
    have he := H.lift_fst (n ≫ a ≫ t) (n ≫ b ≫ t) hcomm
    change e ≫ _ = _ at he
    rw [← hm, Category.assoc] at he
    dsimp only [ι] at he
    rw [Sigma.ι_comp_desc] at he
    change m ≫ 𝟙 (F σ) = n ≫ a ≫ t at he
    rw [Category.comp_id] at he
    exact he
  have hb : m ≫ specComap L (L ≃ₐ[k] L) σ = n ≫ b ≫ t := by
    have he := H.lift_snd (n ≫ a ≫ t) (n ≫ b ≫ t) hcomm
    change e ≫ _ = _ at he
    rw [← hm, Category.assoc] at he
    dsimp only [ι] at he
    rw [Sigma.ι_comp_desc] at he
    exact he
  have hh : (n ≫ a) ≫ galoisOnBaseChange f σ = n ≫ b := by
    apply pullback.hom_ext
    · simp only [Category.assoc, galoisOnBaseChange_fst]
      rw [show a ≫ r = b ≫ r from pullback.condition]
    · simp only [Category.assoc, galoisOnBaseChange_snd]
      simpa only [ha, Category.assoc] using hb
  refine ⟨σ, ?_⟩
  simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, a, b, n, hz₁, hz₂]
    using congrArg (fun φ : Spec (P.residueField z) ⟶ Y ↦ φ v) hh

set_option backward.isDefEq.respectTransparency.types false in
/-- If the original scheme is irreducible, a finite Galois group acts transitively on
the irreducible components of its base change. -/
theorem exists_galoisOnBaseChange_image_eq [IrreducibleSpace X]
    {U V : Set ↥Y} (hU : U ∈ irreducibleComponents ↥Y)
    (hV : V ∈ irreducibleComponents ↥Y) :
    ∃ σ : L ≃ₐ[k] L, galoisOnBaseChange f σ '' U = V := by
  have : Flat (Spec.algebraMap k L) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  let η := genericPoints.ofComponent ⟨U, hU⟩
  let ξ := genericPoints.ofComponent ⟨V, hV⟩
  have hη := (r).isMaximallyDominating_of_flat η.property
  have hξ := (r).isMaximallyDominating_of_flat ξ.property
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hη hξ
  obtain ⟨σ, hσ⟩ := exists_galoisOnBaseChange_eq f (hη.trans hξ.symm)
  refine ⟨σ, ?_⟩
  have hU' : closure {η.val} = U := genericPoints.isGenericPoint_ofComponent ⟨U, hU⟩
  have hV' : closure {ξ.val} = V := genericPoints.isGenericPoint_ofComponent ⟨V, hV⟩
  rw [← hU', ← hV']
  change (galoisOnBaseChange f σ).homeomorph '' closure {η.val} = closure {ξ.val}
  rw [Homeomorph.image_closure, Set.image_singleton]
  exact congrArg (fun y : ↥Y ↦ closure {y}) hσ

set_option backward.isDefEq.respectTransparency.types false in
/-- Over an algebraic Galois closure, the components of an irreducible finite
type scheme are a single orbit. The finite Galois action is taken at a level
where all geometric components are distinguished. -/
theorem exists_geometric_component_conjugacy
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    {B : Scheme.{u}} [IrreducibleSpace B] (p : B ⟶ Spec (.of K))
    [QuasiCompact p] [LocallyOfFiniteType p]
    {U V : Set ↥(pullback p (Spec.algebraMap K Ω))}
    (hU : U ∈ irreducibleComponents ↥(pullback p (Spec.algebraMap K Ω)))
    (hV : V ∈ irreducibleComponents ↥(pullback p (Spec.algebraMap K Ω))) :
    ∃ σ : Ω ≃ₐ[K] Ω, galoisOnBaseChange p σ '' U = V := by
  obtain ⟨E, hE, hE'⟩ :=
    p.exists_finiteDimensional_forall_bijOn_closure_image_irreducibleComponents (L := Ω)
  let E' := IntermediateField.normalClosure K E Ω
  have : FiniteDimensional K E' := normalClosure.is_finiteDimensional K E Ω
  let m := Spec.algebraMap E' Ω
  let sΩ := Spec.algebraMap K Ω
  let sE := Spec.algebraMap K E'
  let g : pullback p sΩ ⟶ pullback p sE :=
    pullback.map p sΩ p sE (𝟙 B) m (𝟙 _) (by simp) (by simp [m, sΩ, sE])
  have hg₁ : g ≫ pullback.fst p sE = pullback.fst p sΩ := by simp [g]
  have hg₂ : g ≫ pullback.snd p sE = pullback.snd p sΩ ≫ m := by simp [g]
  have H : IsPullback g (pullback.snd p sΩ) (pullback.snd p sE) m := by
    apply IsPullback.of_right _ hg₂ (IsPullback.of_hasPullback p sE)
    rw [hg₁, show m ≫ sE = sΩ by simp [m, sΩ, sE]]
    exact IsPullback.of_hasPullback p sΩ
  have hm : Flat m := by
    rw [show m = Spec.algebraMap E' Ω from rfl, Flat.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  have hg : Flat g := MorphismProperty.of_isPullback H.flip hm
  have hb := (Flat.generalizingMap g).bijOn_preimage_irreducibleComponents
    (hE' E' (IntermediateField.le_normalClosure E) (IsPullback.of_hasPullback p sE) H)
  obtain ⟨U₀, hU₀, rfl⟩ := hb.surjOn hU
  obtain ⟨V₀, hV₀, rfl⟩ := hb.surjOn hV
  obtain ⟨σ, hσ⟩ := exists_galoisOnBaseChange_image_eq p hU₀ hV₀
  let σΩ := σ.liftNormal Ω
  have hspec : specComap Ω (Ω ≃ₐ[K] Ω) σΩ ≫ m = m ≫ specComap E' (E' ≃ₐ[K] E') σ := by
    rw [specComap_def, specComap_def, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact σ.liftNormal_commutes Ω x
  have comm : galoisOnBaseChange p σΩ ≫ g = g ≫ galoisOnBaseChange p σ := by
    apply pullback.hom_ext
    · have hΩ : galoisOnBaseChange p σΩ ≫ pullback.fst p sΩ = pullback.fst p sΩ :=
        galoisOnBaseChange_fst p σΩ
      have hE : galoisOnBaseChange p σ ≫ pullback.fst p sE = pullback.fst p sE :=
        galoisOnBaseChange_fst p σ
      rw [Category.assoc, Category.assoc, hg₁, hΩ, hE, hg₁]
    · have hΩ : galoisOnBaseChange p σΩ ≫ pullback.snd p sΩ =
          pullback.snd p sΩ ≫ specComap Ω (Ω ≃ₐ[K] Ω) σΩ :=
        galoisOnBaseChange_snd p σΩ
      have hE : galoisOnBaseChange p σ ≫ pullback.snd p sE =
          pullback.snd p sE ≫ specComap E' (E' ≃ₐ[K] E') σ :=
        galoisOnBaseChange_snd p σ
      rw [Category.assoc, Category.assoc, hg₂, hE, ← Category.assoc _ (pullback.snd p sΩ),
        hΩ, Category.assoc, hspec, ← Category.assoc _ m, ← hg₂, Category.assoc]
  have comp (x : ↥(pullback p sΩ)) :
      g (galoisOnBaseChange p σΩ x) = galoisOnBaseChange p σ (g x) := by
    exact congrArg (fun h : pullback p sΩ ⟶ pullback p sE ↦ h x) comm
  refine ⟨σΩ, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change g (galoisOnBaseChange p σΩ y) ∈ V₀
    rw [comp, ← hσ]
    exact ⟨g y, hy, rfl⟩
  · intro hx
    obtain ⟨y, rfl⟩ := (galoisOnBaseChange p σΩ).homeomorph.surjective x
    refine ⟨y, ?_, rfl⟩
    change g y ∈ U₀
    change g (galoisOnBaseChange p σΩ y) ∈ V₀ at hx
    rw [comp, ← hσ] at hx
    obtain ⟨w, hw, hwy⟩ := hx
    have he := (galoisOnBaseChange p σ).homeomorph.injective hwy
    exact he ▸ hw

set_option backward.isDefEq.respectTransparency.types false in
/-- A proper surjection from an irreducible scheme to a geometrically
irreducible scheme is surjective on each geometric component after algebraic
Galois base change. -/
theorem image_geometric_component_eq_univ
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    {B C : Scheme.{u}} [IrreducibleSpace B] (p : B ⟶ Spec (.of K))
    [QuasiCompact p] [LocallyOfFiniteType p] (q : C ⟶ Spec (.of K))
    (c : B ⟶ C) (hc : c ≫ q = p) [IsProper c] (hsurj : Function.Surjective c)
    [IrreducibleSpace ↥(pullback q (Spec.algebraMap K Ω))]
    {V : Set ↥(pullback p (Spec.algebraMap K Ω))}
    (hV : V ∈ irreducibleComponents ↥(pullback p (Spec.algebraMap K Ω))) :
    let sΩ := Spec.algebraMap K Ω
    let cΩ := pullback.map p sΩ q sΩ c (𝟙 _) (𝟙 _) (by simp [hc]) (by simp)
    cΩ '' V = Set.univ := by
  dsimp only
  let sΩ := Spec.algebraMap K Ω
  let cΩ := pullback.map p sΩ q sΩ c (𝟙 _) (𝟙 _) (by simp [hc]) (by simp)
  have h₁ : cΩ ≫ pullback.fst q sΩ = pullback.fst p sΩ ≫ c := by simp [cΩ]
  have h₂ : cΩ ≫ pullback.snd q sΩ = pullback.snd p sΩ := by simp [cΩ]
  have H : IsPullback cΩ (pullback.fst p sΩ) (pullback.fst q sΩ) c := by
    apply IsPullback.of_right _ h₁ (IsPullback.of_hasPullback q sΩ).flip
    rw [h₂, hc]
    exact (IsPullback.of_hasPullback p sΩ).flip
  have : IsProper cΩ := MorphismProperty.of_isPullback H.flip ‹IsProper c›
  let η := genericPoint ↥(pullback q sΩ)
  obtain ⟨b, hb⟩ := hsurj (pullback.fst q sΩ η)
  obtain ⟨x, hx, _⟩ := Scheme.exists_preimage_of_isPullback H η b hb.symm
  let U := irreducibleComponent x
  have hU := irreducibleComponent_mem_irreducibleComponents x
  have hImage : cΩ '' U = Set.univ := by
    have hclosed := cΩ.isClosedMap U (isClosed_of_mem_irreducibleComponents U hU)
    apply Set.eq_univ_of_forall
    intro y
    exact (genericPoint_specializes y).mem_closed hclosed
      ⟨x, mem_irreducibleComponent, hx⟩
  obtain ⟨σ, hσ⟩ := exists_geometric_component_conjugacy p hU hV
  have hcomm : galoisOnBaseChange p σ ≫ cΩ = cΩ ≫ galoisOnBaseChange q σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, galoisOnBaseChange_fst_assoc,
        galoisOnBaseChange_fst, h₁]
    · rw [Category.assoc, Category.assoc, h₂, galoisOnBaseChange_snd,
        galoisOnBaseChange_snd, ← Category.assoc, h₂]
  have hmaps :
      (cΩ : ↥(pullback p sΩ) → ↥(pullback q sΩ)) ∘ galoisOnBaseChange p σ =
        galoisOnBaseChange q σ ∘ cΩ := by
    funext x
    exact congrArg (fun h : pullback p sΩ ⟶ pullback q sΩ ↦ h x) hcomm
  change cΩ '' V = Set.univ
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨z, rfl⟩ := (galoisOnBaseChange q σ).homeomorph.surjective y
  obtain ⟨w, hw, hz⟩ := Set.eq_univ_iff_forall.mp hImage z
  refine ⟨galoisOnBaseChange p σ w, ?_, ?_⟩
  · rw [← hσ]
    exact ⟨w, hw, rfl⟩
  · exact (congrFun hmaps w).trans (congrArg (galoisOnBaseChange q σ) hz)

#print axioms exists_galoisOnBaseChange_eq
#print axioms exists_galoisOnBaseChange_image_eq
#print axioms exists_geometric_component_conjugacy
#print axioms image_geometric_component_eq_univ

end
end GonalityDensity
