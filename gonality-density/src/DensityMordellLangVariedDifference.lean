import DensityMordellLangDifferenceFiniteOpen
import DensityMordellLangTranslateDimensionDrop

/-!
# Generically finite adjacent differences for different subvarieties

Successively chosen translates give a finite scheme-theoretic fibre
of the adjacent-difference map on a product of different subvarieties.
-/

open CategoryTheory Limits AlgebraicGeometry Set Topology
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "U" => 𝟙_ (Over B)
local notation "Jpt" => (U ⟶ G)

private theorem div_eq_div_zero_of_adjacent {H : Type*} [CommGroup H]
    (a b : Fin (n + 1) → H)
    (h : ∀ i : Fin n, b i.succ / b i.castSucc = a i.succ / a i.castSucc)
    (i : Fin (n + 1)) : b i / a i = b 0 / a 0 := by
  refine Fin.induction rfl (fun j hj => ?_) i
  exact (div_eq_div_iff_div_eq_div.mp (h j)).trans hj

/-- The adjacent differences of a finite tuple taken from different
closed subvarieties of one abelian variety. -/
def variedAbelianDifference {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G) :
    (∏ᶜ X) ⟶ (∏ᶜ fun _ : Fin n => G) :=
  Pi.lift fun i : Fin n => (Pi.π X i.succ ≫ e i.succ) / (Pi.π X i.castSucc ≫ e i.castSucc)

private theorem comp_variedAbelianDifference_π {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    {T : Over B} (s : T ⟶ ∏ᶜ X) (i : Fin n) :
    s ≫ variedAbelianDifference e ≫ Pi.π (fun _ : Fin n => G) i =
      (s ≫ Pi.π X i.succ ≫ e i.succ) / (s ≫ Pi.π X i.castSucc ≫ e i.castSucc) := by
  rw [variedAbelianDifference, Pi.lift_comp_π, GrpObj.comp_div]

/-- Adjacent differences give a proper morphism when all factors are proper. -/
theorem isProper_variedAbelianDifference_of_proper_factors
    {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    (hProperX : ∀ i, IsProper (X i).hom) : IsProper (variedAbelianDifference e).left := by
  have hProducts := Over.isClosedUnderFiniteProducts @IsProper (X := B)
  have hProperProd : IsProper (∏ᶜ X).hom :=
    (MorphismProperty.overObj @IsProper).prop_product hProperX
  have hProperTarget : IsProper (∏ᶜ fun _ : Fin n => G).hom :=
    (MorphismProperty.overObj @IsProper).prop_product fun _ =>
      inferInstanceAs (IsProper J.toOver.hom)
  let d := variedAbelianDifference e
  have hComp : IsProper (d.left ≫ (∏ᶜ fun _ : Fin n => G).hom) := by
    rw [Over.w]
    infer_instance
  exact IsProper.of_comp d.left (∏ᶜ fun _ : Fin n => G).hom

/-- Adjacent differences of closed subvarieties give a proper morphism. -/
theorem isProper_variedAbelianDifference {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    [∀ i, IsClosedImmersion (e i).left] : IsProper (variedAbelianDifference e).left :=
  isProper_variedAbelianDifference_of_proper_factors e (fun i => by
    rw [← Over.w (e i)]
    infer_instance)

theorem evaluateSection_injective_of_field (X : Over B) :
    Function.Injective (evaluateSection (P := X)) := by
  intro s t hs
  apply Over.OverMorphism.ext
  have hs₀ : s.left ≫ X.hom = 𝟙 B := s.w.trans Over.tensorUnit_hom
  have ht₀ : t.left ≫ X.hom = 𝟙 B := t.w.trans Over.tensorUnit_hom
  have hpoint : (𝟙 B) (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint k :=
    Subsingleton.elim _ _
  have h := (comp_eq_comp_iff_of_section hs₀ ht₀ (𝟙 B) (IsLocalRing.closedPoint k)).mpr
    (by simpa only [hpoint, evaluateSection] using hs)
  simpa only [Category.id_comp] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- If the first dimension is at most n and the other n varieties are
irreducible with finite stabilizer, the adjacent-difference map has an
actual fibre finite over the algebraically closed ground field. -/
theorem exists_finite_fibre_variedAbelianDifference [IsAlgClosed k]
    {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    [∀ i, IsClosedImmersion (e i).left]
    (x₀ : U ⟶ X 0) (hDim : topologicalKrullDim (X 0).left ≤ (n : WithBot ℕ∞))
    (hIrr : ∀ i : Fin n, IsIrreducible (Set.range (e i.succ).left))
    (hStab : ∀ i : Fin n, (translationStabilizerLocus J (Set.range (e i.succ).left)).Finite) :
    ∃ s : U ⟶ ∏ᶜ X, IsFinite (pullback (variedAbelianDifference e) (s ≫ variedAbelianDifference e)).hom := by
  let Y (i : Fin (n + 1)) : Set J.toScheme := Set.range (e i).left
  have hY (i) : IsClosed (Y i) := (e i).left.isClosedEmbedding.isClosed_range
  let t₀ := x₀ ≫ e 0
  let l₀ := (leftTranslation t₀).hom.left
  let C := l₀ ⁻¹' Y 0
  have hC : IsClosed C := (hY 0).preimage l₀.continuous
  have hCdim : topologicalKrullDim C ≤ (n : WithBot ℕ∞) := by
    have h₁ := l₀.homeomorph.isEmbedding.topologicalKrullDim_preimage (Y 0)
    change topologicalKrullDim C = topologicalKrullDim (Y 0 ∩ Set.range l₀ : Set J.toScheme) at h₁
    have hRange : Set.range l₀ = Set.univ := Set.range_eq_univ.mpr l₀.homeomorph.surjective
    rw [hRange, inter_univ] at h₁
    have h₂ := (e 0).left.isClosedEmbedding.isEmbedding.topologicalKrullDim_preimage (Y 0)
    have hpre : (e 0).left ⁻¹' Y 0 = (Set.univ : Set (X 0).left) := by simp [Y]
    rw [hpre, show Set.range (e 0).left = Y 0 from rfl, inter_self] at h₂
    have h₃ := IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ (X 0).left).isHomeomorph
    exact h₁.le.trans (h₂.ge.trans (h₃.le.trans hDim))
  obtain ⟨y, hy, hFinite⟩ := exists_finite_intersection_of_varied_translates J n C hC hCdim
    (fun i => Y i.succ) (fun i => hY i.succ) hIrr hStab
  choose xTail hxTail using fun i : Fin n => exists_section_factoring_closedImmersion
    (e i.succ) (y i) (hy i)
  let x : ∀ i : Fin (n + 1), U ⟶ X i := Fin.cases x₀ xTail
  let s : U ⟶ ∏ᶜ X := Pi.lift x
  let d := variedAbelianDifference e
  let F := pullback d (s ≫ d)
  let p := pullback.fst d (s ≫ d)
  have hp (z : U ⟶ F) : (z ≫ p) ≫ d = s ≫ d := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    rw [show z ≫ pullback.snd d (s ≫ d) = 𝟙 U from toUnit_unique _ _, Category.id_comp]
  let b (i : Fin (n + 1)) : Jpt := x i ≫ e i
  let a (z : U ⟶ F) (i : Fin (n + 1)) : Jpt := z ≫ p ≫ Pi.π X i ≫ e i
  have hb₀ : b 0 = t₀ := by simp [b, x, t₀]
  have hb (i : Fin n) : b i.succ = y i := by simpa [b, x] using hxTail i
  have ha (z : U ⟶ F) (i) : evaluateSection (a z i) ∈ Y i := by
    dsimp only [a]
    rw [← Category.assoc, ← Category.assoc, evaluateSection_comp]
    exact Set.mem_range_self _
  let ratio (z : U ⟶ F) : Jpt := a z 0 / b 0
  have hRatio (z : U ⟶ F) (i : Fin (n + 1)) : a z i = ratio z * b i := by
    have hAdj (i : Fin n) :
        a z i.succ / a z i.castSucc = b i.succ / b i.castSucc := by
      have h := congrArg (fun m : U ⟶ (∏ᶜ fun _ : Fin n => G) =>
        m ≫ Pi.π (fun _ : Fin n => G) i) (hp z)
      change ((z ≫ p) ≫ d) ≫ Pi.π _ i = (s ≫ d) ≫ Pi.π _ i at h
      have hh : (z ≫ p) ≫ variedAbelianDifference e ≫ Pi.π _ i =
          s ≫ variedAbelianDifference e ≫ Pi.π _ i := by
        simpa only [d, Category.assoc] using h
      have he := (comp_variedAbelianDifference_π e (z ≫ p) i).symm.trans
        (hh.trans (comp_variedAbelianDifference_π e s i))
      simpa only [a, b, s, Category.assoc, Pi.lift_comp_π_assoc] using he
    have h := div_eq_div_zero_of_adjacent b (a z) hAdj i
    exact div_eq_iff_eq_mul.mp h
  let T := C ∩ ⋂ i : Fin n, (leftTranslation (y i)).hom.left ⁻¹' Y i.succ
  let f (z : U ⟶ F) : T :=
    ⟨evaluateSection (ratio z), by
      have hMul (i : Fin (n + 1)) :
          (leftTranslation (b i)).hom.left (evaluateSection (ratio z)) =
            evaluateSection (a z i) := by
        rw [← evaluateSection_comp, hRatio z i]
        simp [mul_comm]
      exact ⟨by
        change (leftTranslation t₀).hom.left (evaluateSection (ratio z)) ∈ Y 0
        rw [← hb₀, hMul]
        exact ha z 0,
        mem_iInter.mpr fun i => by
          change (leftTranslation (y i)).hom.left (evaluateSection (ratio z)) ∈ Y i.succ
          rw [← hb i, hMul]
          exact ha z i.succ⟩⟩
  have hf : Function.Injective f := by
    intro z z' hz
    have hRatioEq : ratio z = ratio z' :=
      evaluateSection_injective_of_field G (congrArg (fun w : T => w.val) hz)
    apply pullback.hom_ext
    · apply Pi.hom_ext
      intro i
      have hm : Mono (e i) := Over.mono_of_mono_left (e i)
      apply (cancel_mono (e i)).mp
      have h := (hRatio z i).trans ((congrArg (· * b i) hRatioEq).trans (hRatio z' i).symm)
      simpa only [a, Category.assoc] using h
    · exact toUnit_unique _ _
  have hT : Finite T := hFinite.to_subtype
  have hFin : Finite (U ⟶ F) := Finite.of_injective f hf
  have hProperD : IsProper d.left := isProper_variedAbelianDifference e
  have hCart := (IsPullback.of_hasPullback d (s ≫ d)).map (Over.forget B)
  have hProperP : IsProper (pullback.snd d (s ≫ d)).left :=
    MorphismProperty.of_isPullback (P := @IsProper) hCart hProperD
  have hProperF : IsProper F.hom := by
    have hB : IsProper (U).hom := by
      rw [Over.tensorUnit_hom]
      exact MorphismProperty.of_isIso @IsProper (𝟙 B)
    rw [← Over.w (pullback.snd d (s ≫ d))]
    infer_instance
  exact ⟨s, finite_of_proper_and_finite_geometric_sections F⟩

set_option backward.isDefEq.respectTransparency false in
/-- The underlying fibre through a field point is finite if the
scheme-theoretic fibre is finite over the field. -/
theorem finite_preimage_singleton_of_finite_section_fibre
    {X Y : Over B} (d : X ⟶ Y)
    (s : U ⟶ X) (hfin : IsFinite (pullback d (s ≫ d)).hom) :
    (d.left ⁻¹' {d.left (evaluateSection s)}).Finite := by
  let v := s ≫ d
  let F := pullback d v
  let p := pullback.fst d v
  have hF : Finite F.left := Finite.of_finite_univ
    ((F.hom.finite_preimage_singleton (IsLocalRing.closedPoint k)).subset
      fun y _ => Subsingleton.elim (F.hom y) _)
  have hCart := (IsPullback.of_hasPullback d v).map (Over.forget B)
  have hRange : Set.range p.left = d.left ⁻¹' Set.range v.left :=
    Scheme.Pullback.range_fst_of_isPullback hCart
  have hSub : Subsingleton (U).left := by rw [Over.tensorUnit_left]; infer_instance
  have hNe : Nonempty (U).left := by rw [Over.tensorUnit_left]; infer_instance
  have hVRange : Set.range v.left = {d.left (evaluateSection s)} := by
    rw [← evaluateSection_comp, Set.range_eq_singleton_iff]
    intro x
    exact congrArg v.left (Subsingleton.elim _ _)
  rw [← hVRange, ← hRange]
  exact Set.finite_range _

/-- A proper map with a finite scheme-theoretic fibre through a field point
has a nonempty image open on which it is finite and surjective. -/
theorem exists_finite_open_toImage_of_geometric_section_fibre
    {X Y : Over B} (d : X ⟶ Y) [IsProper d.left]
    (s : U ⟶ X) (hfin : IsFinite (pullback d (s ≫ d)).hom) :
    ∃ V : d.left.image.Opens, (V : Set d.left.image).Nonempty ∧
      IsFinite (d.left.toImage ∣_ V) ∧ Surjective (d.left.toImage ∣_ V) := by
  have hFinite := finite_preimage_singleton_of_finite_section_fibre d s hfin
  obtain ⟨V, hV, hFinV, hSurjV⟩ :=
    exists_finite_surjective_restrict_toImage_of_finite_fibre d.left (evaluateSection s) hFinite
  exact ⟨V, ⟨_, hV⟩, hFinV, hSurjV⟩

/-- The varied adjacent-difference morphism is finite and surjective
over a nonempty open of its scheme-theoretic image. -/
theorem exists_finite_open_variedAbelianDifference [IsAlgClosed k]
    {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    [∀ i, IsClosedImmersion (e i).left]
    (x₀ : U ⟶ X 0) (hDim : topologicalKrullDim (X 0).left ≤ (n : WithBot ℕ∞))
    (hIrr : ∀ i : Fin n, IsIrreducible (Set.range (e i.succ).left))
    (hStab : ∀ i : Fin n, (translationStabilizerLocus J (Set.range (e i.succ).left)).Finite) :
    let d := (variedAbelianDifference e).left
    ∃ V : d.image.Opens, (V : Set d.image).Nonempty ∧
      IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  obtain ⟨s, hfin⟩ := exists_finite_fibre_variedAbelianDifference e x₀ hDim hIrr hStab
  have hProper : IsProper (variedAbelianDifference e).left := isProper_variedAbelianDifference e
  exact exists_finite_open_toImage_of_geometric_section_fibre _ s hfin

end
end GonalityDensity

#print axioms GonalityDensity.exists_finite_fibre_variedAbelianDifference
#print axioms GonalityDensity.exists_finite_open_variedAbelianDifference
