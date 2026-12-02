import Theorem13bCoarse
import Theorem12FullLevelSchemeFrobenius
import Theorem11

/-! # The agreement set on a compactification of the prime-field coarse modular quotient -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal Theorem12FullLevel
open NajmanSupersingular.YOneModel SectionFive
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3200

variable {k K : Type} [Field k] [Field K] [IsAlgClosed K] [DecidableEq K]
variable {N p : ℕ} [NeZero N] (g : Spec (.of K) ⟶ Spec (.of k))
  (hk : (N : k) ≠ 0) (hK : (N : K) ≠ 0) (hl : 3 ≤ N)
  (G : Subgroup (GL (Fin 2) (ZMod N)))
  (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)

local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

local notation "B" => fullLevelBaseChangeProjection g hk hK hl
local notation "P₀" => coarseProjection hk hl G
local notation "Y₀" => coarseOpen hk hl G
local notation "T" => SupersingularGOrbits (p := p) hK hl ζ G
local notation "S" => SupersingularPoints K p N hK ζ

/-- Distinct supersingular orbits remain distinct as geometric points of the
ground-field coarse quotient, including when the characteristic divides |G|. -/
def groundOrbitEmbedding : T ↪ (Spec (.of K) ⟶ Y₀) := by
  let _ := orientedSectionAction (p := p) hK hl ζ G
  refine ⟨Quotient.lift (fun x : S ↦ x.val ≫ B ≫ P₀) ?_, ?_⟩
  · intro x y ⟨a, ha⟩
    subst x
    change (y.val ≫ (schemeIso hK hl _).hom) ≫ B ≫ P₀ = _
    rw [Category.assoc, schemeIso_baseChangeProjection_assoc,
      changeMark_projection hk hl G (⟨Matrix.SpecialLinearGroup.toGL a.val⁻¹,
        by simpa using G.inv_mem a.property⟩ : G)]
  · intro a b
    refine Quotient.inductionOn₂ a b fun x y h ↦ ?_
    change x.val ≫ B ≫ P₀ = y.val ≫ B ≫ P₀ at h
    have he : (x.val ≫ B) ≫ P₀ = (y.val ≫ B) ≫ P₀ := by simpa only [Category.assoc] using h
    obtain ⟨m, hm⟩ := InvariantQuotient.exists_comp_eq_of_comp_projection_eq
      (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hk hl G)) he
    change (x.val ≫ B) ≫ (schemeIso hk hl m.unop.val).hom = y.val ≫ B at hm
    have hu : x.val ≫ (schemeIso hK hl m.unop.val).hom = y.val := by
      apply (fullLevel_isPullback_baseChangeProjection g hk hK hl).hom_ext
      · simpa only [Category.assoc, schemeIso_baseChangeProjection] using hm
      · change (x.val ≫ _) ≫ (universalFamily K N hK hl).structureMap = y.val ≫ (universalFamily K N hK hl).structureMap
        rw [Category.assoc, universalFamily_structureMap, schemeIso_over,
          supersingularPoint_overField K p N hK ζ hl x, supersingularPoint_overField K p N hK ζ hl y]
    apply (coarseOrbitEmbedding hK hl G ζ hζ).injective
    apply Subtype.ext
    change x.val ≫ coarseProjection hK hl G = y.val ≫ coarseProjection hK hl G
    rw [← hu, Category.assoc, changeMark_projection]

private theorem extendOverField {F : Type} [Field F] {U X : Scheme}
    (c : X ⟶ Spec (.of F)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (o : U ⟶ X) [IsOpenImmersion o] [Nonempty U] (δ : U ≅ U)
    (hδ : δ.hom ≫ o ≫ c = o ≫ c) :
    ∃ t : X ≅ X, t.hom ≫ c = c ∧ o ≫ t.hom = δ.hom ≫ o := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : IsIntegral U := AlgebraicGeometry.isIntegral_of_isOpenImmersion o
  let _ : X.Over (Spec (.of F)) := ⟨c⟩
  let _ : U.Over (Spec (.of F)) := ⟨o ≫ c⟩
  have : IsProper (X ↘ Spec (.of F)) := ‹IsProper c›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of F)) := ‹SmoothOfRelativeDimension 1 c›
  have : X.IsCurveOver F := Scheme.IsCurveOver.of_smooth F X
  have : Smooth (X ↘ Spec (.of F)) := SmoothOfRelativeDimension.smooth 1 _
  have : o.IsOver (Spec (.of F)) := ⟨rfl⟩
  have : δ.hom.IsOver (Spec (.of F)) := ⟨hδ⟩
  obtain ⟨t, h, hh⟩ := exists_extending_automorphism_of_isSmoothCurveOver (K := F) o δ
  exact ⟨t, h.comp_over, hh⟩

variable [Fact p.Prime] [CharP k p] [CharP K p]
  (hp : Nat.card k = p) (hgood : ¬ p ∣ N)
  (hsign : (-1 : GL (Fin 2) (ZMod N)) ∈ G) (hdet : G.map Matrix.GeneralLinearGroup.det = ⊤)
  {C₀ : Scheme} (c₀ : C₀ ⟶ Spec (.of k))
  [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]
  (i : coarseOpen hk hl G ⟶ C₀) [IsOpenImmersion i] (hi : i ≫ c₀ = coarseStructure hk hl G)

include hk hK hl i hi hζ hsign hdet hgood in
omit [IsOpenImmersion i] [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀] in
theorem exists_coarse_agreement_of_scalar
    (t : C₀ ≅ C₀) (htOver : t.hom ≫ c₀ = c₀)
    (hδ : i ≫ t.hom = (coarseDiamond hk hl G
      (ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgood))).hom ≫ i)
    (hsep : Function.Injective (fun x : T ↦ groundOrbitEmbedding g hk hK hl G ζ hζ x ≫ i)) :
    ∃ (A : Finset {z : Spec (.of K) ⟶ pullback c₀ g // z ≫ pullback.snd c₀ g = 𝟙 _})
      (τ : pullback c₀ g ≅ pullback c₀ g),
      ((p : ℚ)-1) * G.index / 12 ≤ A.card ∧ τ.hom ≫ pullback.snd c₀ g = pullback.snd c₀ g ∧
      ∀ x ∈ A, x.val ≫ τ.hom = x.val ≫ primeGeometricFrobeniusIterate c₀ g hp 2 := by
  classical
  have hc := index_le_card_supersingularGOrbits hK hl ζ G (Fact.out : p.Prime) hζ hsign hdet
  have hidx : 0 < G.index := G.index_pos
  have hpQ : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : 0 < (Nat.card T : ℚ) := lt_of_lt_of_le (by positivity) hc
  have : Finite T := Nat.finite_of_card_ne_zero (fun e ↦ by rw [e, Nat.cast_zero] at ht; exact ht.false)
  let _ : Fintype T := Fintype.ofFinite _
  let E := groundOrbitEmbedding (p := p) g hk hK hl G ζ hζ
  have hE (x : T) : E x ≫ coarseStructure hk hl G = g := by
    refine Quotient.inductionOn x fun y ↦ ?_
    change (y.val ≫ B ≫ P₀) ≫ _ = _
    simp only [Category.assoc, coarseProjection_structure, ← universalFamily_structureMap,
      fullLevelBaseChangeProjection_over]
    change y.val ≫ (universalFamily K N hK hl).structureMap ≫ g = g
    rw [← Category.assoc, universalFamily_structureMap, supersingularPoint_overField, Category.id_comp]
  let u := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgood)
  let δ := coarseDiamond hk hl G u
  let a : Over.mk c₀ ≅ Over.mk c₀ := Over.isoMk t htOver
  let τ := (Over.forget _).mapIso ((Over.pullback g).mapIso a)
  have hτ : τ.hom ≫ pullback.snd c₀ g = pullback.snd c₀ g := Over.w _
  have hτ₁ : τ.hom ≫ pullback.fst c₀ g = pullback.fst c₀ g ≫ t.hom := by simp [τ,a]
  let z (x : T) : Spec (.of K) ⟶ pullback c₀ g := pullback.lift (E x ≫ i) (𝟙 _) (by simp [Category.assoc, hi, hE])
  let emb : T ↪ {v : Spec (.of K) ⟶ pullback c₀ g // v ≫ pullback.snd c₀ g = 𝟙 _} :=
    ⟨fun x ↦ ⟨z x, pullback.lift_snd _ _ _⟩, by
      intro x y e
      apply hsep
      simpa only [z, pullback.lift_fst] using congrArg (fun v ↦ v.val ≫ pullback.fst c₀ g) e⟩
  refine ⟨Finset.univ.map emb, τ, ?_, hτ, ?_⟩
  · simpa only [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card] using hc
  · intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    change z v ≫ τ.hom = z v ≫ _
    apply pullback.hom_ext
    · change (z v ≫ τ.hom) ≫ pullback.fst c₀ g = (z v ≫ _) ≫ pullback.fst c₀ g
      simp only [Category.assoc, hτ₁, primeGeometricFrobeniusIterate_fst,
        z, pullback.lift_fst_assoc, Category.assoc, hδ]
      refine Quotient.inductionOn v fun y ↦ ?_
      obtain ⟨W, b, hb⟩ := y.property
      let F := fullLevelFrobeniusPower g hk hK hl p (by simpa using hp) 2
      let s := Matrix.GeneralLinearGroup.scalar (Fin 2) u
      have hf : y.val ≫ F = y.val ≫ (schemeIso hK hl s).hom := hb ▸
        fullLevelFrobeniusSquared_eq_scalar_at_supersingular g hk hK hl p (by simpa using hp) W.equation W.supersingular b.val
      change (y.val ≫ B ≫ P₀) ≫ δ.hom ≫ i = (y.val ≫ B ≫ P₀) ≫ i ≫ _
      simp only [Category.assoc]
      rw [show δ.hom = scalarMap hk hl G u from rfl, coarseProjection_scalarMap_assoc,
        ← schemeIso_baseChangeProjection_assoc, ← Category.assoc, ← hf, Category.assoc,
        fullLevelFrobeniusPower_projection_assoc]
      congr 1
      congr 1
      rw [Scheme.iterateFrobenius_naturality_assoc _ (Scheme.natCast_eq_zero_of_hom (coarseStructure hk hl G) (Scheme.natCast_spec_eq_zero (CommRingCat.of k))) P₀, Scheme.iterateFrobenius_naturality]
    · change (z v ≫ τ.hom) ≫ pullback.snd c₀ g = (z v ≫ _) ≫ pullback.snd c₀ g
      simp only [Category.assoc, hτ, primeGeometricFrobeniusIterate_snd]

include hk hK hl i hi hζ hsign hdet hgood in
theorem exists_coarse_agreement :
    ∃ (A : Finset {z : Spec (.of K) ⟶ pullback c₀ g // z ≫ pullback.snd c₀ g = 𝟙 _})
      (τ : pullback c₀ g ≅ pullback c₀ g),
      ((p : ℚ)-1) * G.index / 12 ≤ A.card ∧ τ.hom ≫ pullback.snd c₀ g = pullback.snd c₀ g ∧
      ∀ x ∈ A, x.val ≫ τ.hom = x.val ≫ primeGeometricFrobeniusIterate c₀ g hp 2 := by
  classical
  have hc := index_le_card_supersingularGOrbits hK hl ζ G (Fact.out : p.Prime) hζ hsign hdet
  have hidx : 0 < G.index := G.index_pos
  have hpQ : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : 0 < (Nat.card T : ℚ) := lt_of_lt_of_le (by positivity) hc
  have : Finite T := Nat.finite_of_card_ne_zero (fun e ↦ by rw [e, Nat.cast_zero] at ht; exact ht.false)
  have : Nonempty T := Finite.card_pos_iff.mp (by exact_mod_cast ht)
  let E := groundOrbitEmbedding (p := p) g hk hK hl G ζ hζ
  let u := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgood)
  let δ := coarseDiamond hk hl G u
  have hδOver : δ.hom ≫ coarseStructure hk hl G = coarseStructure hk hl G := by
    apply InvariantQuotient.hom_ext (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hk hl G))
    change P₀ ≫ scalarMap hk hl G u ≫ _ = _
    rw [coarseProjection_scalarMap_assoc, coarseProjection_structure, schemeIso_over]
  have : Nonempty Y₀ := ⟨(E (Classical.arbitrary T)) (IsLocalRing.closedPoint K)⟩
  obtain ⟨t, htOver, hδ⟩ := extendOverField (F := k) (U := coarseOpen hk hl G) c₀ i δ (by rw [hi]; exact hδOver)
  exact exists_coarse_agreement_of_scalar g hk hK hl G ζ hζ hp hgood hsign hdet c₀ i hi t htOver hδ
    (fun _ _ h ↦ E.injective ((cancel_mono i).mp h))

#print axioms groundOrbitEmbedding
#print axioms exists_coarse_agreement
end
end Theorem13
