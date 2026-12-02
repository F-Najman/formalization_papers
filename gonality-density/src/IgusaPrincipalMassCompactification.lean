import IgusaPrincipalMassEichler
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Compactifying the full-level curve in Lemma 7.2

The actual smooth affine moduli scheme admits a dense projective closure.
Normalize that closure in the affine curve. The normalization is proper
and normal, and the geometric supersingular interior points are carried
bijectively to their images on this compactification.
-/

open AlgebraicGeometry CategoryTheory Topology
open TauCeti TauCeti.AlgebraicGeometry

namespace IgusaPrincipalMass

noncomputable section

universe u

variable {K : Type u} [Field K]

private theorem isFinite_fromNormalization_of_affine_open
    {X Y : Scheme.{u}} [AlgebraicGeometry.IsReduced X]
    (j : X ⟶ Y) [QuasiCompact j] [IsOpenImmersion j] [IsAffineHom j]
    (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
    IsFinite j.fromNormalization := by
  apply j.isFinite_fromNormalization_iff.mpr
  intro U hU
  let A := Γ(Y, U)
  let B := Γ(X, j ⁻¹ᵁ U)
  let : Algebra K A := ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType K A := g.finiteType_ΓSpecIso_inv_comp_appLE hU
  have : Ring.IsNagata A := Ring.IsUniversallyJapanese.isNagata_of_finiteType K A
  let : Algebra A B := (j.app U).hom.toAlgebra
  have hB : (j.app U).hom.FiniteType := by
    have h := j.finiteType_appLE hU (hU.preimage j) le_rfl
    simpa [Scheme.Hom.appLE] using h
  have : Algebra.FiniteType A B := (RingHom.finiteType_algebraMap).mp hB
  have : _root_.IsReduced B := inferInstanceAs (_root_.IsReduced Γ(X, j ⁻¹ᵁ U))
  exact Ring.IsNagata.finite_integralClosure B

variable (K) (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev fullLevelStructure :
    fullLevelScheme K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN hlevel).hom

private theorem fullLevelStructure_smooth : Smooth (fullLevelStructure K N hN hlevel) := by
  have : SmoothOfRelativeDimension 1 (fullLevelStructure K N hN hlevel) :=
    fullLevelScheme_smooth K N hN hlevel
  exact SmoothOfRelativeDimension.smooth 1 _

include hN hlevel in
private theorem fullLevelScheme_regular : IsRegular (fullLevelScheme K N) := by
  have := fullLevelStructure_smooth K N hN hlevel
  exact IsRegular.of_smooth (fullLevelStructure K N hN hlevel)

private def fullLevelClosure : Compactification (fullLevelStructure K N hN hlevel) := by
  have := fullLevelStructure_smooth K N hN hlevel
  exact (Classical.choice (nonempty_denseCompactification_of_isAffine
    (fullLevelStructure K N hN hlevel))).obj

private instance fullLevelClosure_j_affine : IsAffineHom (fullLevelClosure K N hN hlevel).j := by
  let C := fullLevelClosure K N hN hlevel
  have : IsAffineHom (C.j ≫ C.p) := C.obj.ι_π.symm ▸ inferInstanceAs
    (IsAffineHom (fullLevelStructure K N hN hlevel))
  exact IsAffineHom.of_comp (f := C.j) (g := C.p)

/-- The proper compactification obtained by normalizing the projective closure in the
actual full-level modular curve. -/
def fullLevelNormalCompactification : Compactification (fullLevelStructure K N hN hlevel) := by
  let C := fullLevelClosure K N hN hlevel
  have := fullLevelScheme_regular K N hN hlevel
  have : IsFinite C.j.fromNormalization :=
    isFinite_fromNormalization_of_affine_open C.j C.p
  have : IsOpenImmersion C.j.toNormalization :=
    MorphismProperty.of_isPullback C.j.isPullback_toNormalization.flip inferInstance
  have : IsProper (C.j.fromNormalization ≫ C.p) := inferInstance
  refine Compactification.ofHom C.j.toNormalization (C.j.fromNormalization ≫ C.p) ?_
  rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
  exact C.obj.ι_π

/-- The compactification is a normal scheme. -/
theorem fullLevelNormalCompactification_normal :
    IsNormalScheme (fullLevelNormalCompactification K N hN hlevel).Xbar := by
  have := fullLevelScheme_regular K N hN hlevel
  exact inferInstanceAs (IsNormalScheme (fullLevelClosure K N hN hlevel).j.normalization)

/-- The embedding of the affine full-level curve in its compactification has dense image. -/
theorem fullLevelNormalCompactification_dominant :
    IsDominant (fullLevelNormalCompactification K N hN hlevel).j := by
  have := fullLevelStructure_smooth K N hN hlevel
  have : IsNoetherian (fullLevelScheme K N) :=
    isNoetherian_of_finiteType (fullLevelStructure K N hN hlevel)
  exact inferInstanceAs (IsDominant (fullLevelClosure K N hN hlevel).j.toNormalization)

/-- Every irreducible component of the compactification has dimension one. -/
theorem fullLevelNormalCompactification_component_dimension
    (Z : irreducibleComponents (fullLevelNormalCompactification K N hN hlevel).Xbar) :
    topologicalKrullDim Z.val = 1 := by
  let C := fullLevelNormalCompactification K N hN hlevel
  let U := C.j.opensRange
  have : IsLocallyNoetherian C.Xbar := LocallyOfFiniteType.isLocallyNoetherian C.p
  have : IsDominant C.j := fullLevelNormalCompactification_dominant K N hN hlevel
  have hU : Dense (U : Set C.Xbar) := C.j.denseRange
  have hZc := isClosed_of_mem_irreducibleComponents Z.val Z.property
  have hZU : (Z.val ∩ U).Nonempty := by
    let η := genericPoints.ofComponent Z
    exact ⟨η, (genericPoints.isGenericPoint_ofComponent Z).mem,
      Scheme.Opens.genericPoints_subset_of_dense U hU η.property⟩
  have : Nonempty (fullLevelScheme K N) := by
    obtain ⟨_, _, y, _⟩ := hZU
    exact ⟨y⟩
  have : SmoothOfRelativeDimension 1 (fullLevelStructure K N hN hlevel) :=
    fullLevelScheme_smooth K N hN hlevel
  apply le_antisymm
  · calc
      topologicalKrullDim Z.val = topologicalKrullDim ↥(Z.val ∩ U) :=
        (topologicalKrullDim_inter_eq_of_locallyOfFiniteType C.p Z.property.1 hZc
          U.isOpen hZU).symm
      _ ≤ topologicalKrullDim U :=
        (IsEmbedding.inclusion Set.inter_subset_right).isInducing.topologicalKrullDim_le
      _ = topologicalKrullDim (fullLevelScheme K N) :=
        topologicalKrullDim_range_of_isPreimmersion C.j
      _ = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension (fullLevelStructure K N hN hlevel)
  · let V : (fullLevelScheme K N).Opens :=
      C.j ⁻¹ᵁ ⟨interior Z.val, isOpen_interior⟩
    have : Nonempty V.toScheme := by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
        hU.exists_mem_open isOpen_interior (nonempty_interior_of_mem_irreducibleComponents Z.property)
      exact ⟨⟨y, hy⟩⟩
    have : IsOpenImmersion V.ι := inferInstance
    have : SmoothOfRelativeDimension 0 V.ι := inferInstance
    have : SmoothOfRelativeDimension 1 (V.ι ≫ fullLevelStructure K N hN hlevel) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (V.ι ≫ fullLevelStructure K N hN hlevel))
    calc
      1 = topologicalKrullDim V.toScheme :=
        (topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (V.ι ≫ fullLevelStructure K N hN hlevel)).symm
      _ ≤ topologicalKrullDim Z.val :=
        (C.j.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict Z.val
          (fun y : V ↦ interior_subset y.property) |>.isInducing.topologicalKrullDim_le

/-- The compactification is a smooth proper scheme over a perfect ground field. -/
theorem fullLevelNormalCompactification_smooth [PerfectField K] :
    Smooth (fullLevelNormalCompactification K N hN hlevel).p := by
  let C := fullLevelNormalCompactification K N hN hlevel
  have : IsLocallyNoetherian C.Xbar := LocallyOfFiniteType.isLocallyNoetherian C.p
  have : IsNormalScheme C.Xbar := fullLevelNormalCompactification_normal K N hN hlevel
  have : IsRegular C.Xbar := by
    apply IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one
    rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
    exact iSup_le fun Z ↦ (fullLevelNormalCompactification_component_dimension K N hN hlevel Z).le
  exact C.p.smooth_of_isRegularLocalRing_stalk

/-- The proper compactification is a smooth curve over a perfect ground field. -/
theorem fullLevelNormalCompactification_smoothOfRelativeDimension [PerfectField K] :
    SmoothOfRelativeDimension 1 (fullLevelNormalCompactification K N hN hlevel).p := by
  let C := fullLevelNormalCompactification K N hN hlevel
  let : C.Xbar.Over (Spec (.of K)) := ⟨C.p⟩
  have : LocallyOfFiniteType (C.Xbar ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType C.p)
  refine (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq C.p 1).mpr
    ⟨fullLevelNormalCompactification_smooth K N hN hlevel, fun x hx ↦ ?_⟩
  exact ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed K
    (fun Z hZ ↦ fullLevelNormalCompactification_component_dimension K N hN hlevel ⟨Z, hZ⟩) hx

variable [IsAlgClosed K] [DecidableEq K] (p : ℕ) [CharP K p]
  (ζ : Additive (rootsOfUnity N K))

/-- The noncuspidal points in the fixed Weil-pairing fibre of the compactification that
classify a supersingular elliptic curve. -/
abbrev CompactifiedSupersingularPoints :=
  Set.range fun y : SupersingularPoints K p N hN ζ ↦
    y.val ≫ (fullLevelNormalCompactification K N hN hlevel).j

/-- The supersingular interior points of the proper normal compactification are precisely those
of the smooth affine modular scheme. -/
def supersingularPointsEquivCompactified :
    SupersingularPoints K p N hN ζ ≃ CompactifiedSupersingularPoints K N hN hlevel p ζ :=
  Equiv.ofInjective _
    fun _ _ h ↦ Subtype.ext ((cancel_mono (fullLevelNormalCompactification K N hN hlevel).j).mp h)

/-- **Lemma 7.2 on the compactification.** -/
theorem card_compactifiedSupersingularPoints (hp : p.Prime)
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Nat.card (CompactifiedSupersingularPoints K N hN hlevel p ζ) =
      (p - 1) * IgusaGonality.principalIndex N / 12 := by
  rw [← Nat.card_congr (supersingularPointsEquivCompactified K N hN hlevel p ζ)]
  exact card_supersingularPoints_nat hp hlevel hN ζ hζ

#print axioms fullLevelNormalCompactification_normal
#print axioms fullLevelNormalCompactification_smooth
#print axioms fullLevelNormalCompactification_smoothOfRelativeDimension
#print axioms card_compactifiedSupersingularPoints

section PrimeField

variable {q M : ℕ} [Fact q.Prime] [NeZero M]

local notation "F" => AlgebraicClosure (ZMod q)
noncomputable local instance : DecidableEq F := Classical.decEq _

/-- The compactified supersingular count over the algebraic closure of the prime field. -/
theorem card_compactifiedSupersingularPoints_algClosure (hlevel : 3 ≤ M) (hM : ¬ q ∣ M)
    (ζ : Additive (rootsOfUnity M F)) (hζ : IsPrimitiveRoot (ζ.toMul : Fˣ) M) :
    Nat.card (CompactifiedSupersingularPoints F M
      ((not_congr (CharP.cast_eq_zero_iff F q M)).mpr hM) hlevel q ζ) =
      (q - 1) * IgusaGonality.principalIndex M / 12 :=
  card_compactifiedSupersingularPoints F M _ hlevel q ζ (Fact.out : q.Prime) hζ

#print axioms card_compactifiedSupersingularPoints_algClosure

end PrimeField

end

end IgusaPrincipalMass
