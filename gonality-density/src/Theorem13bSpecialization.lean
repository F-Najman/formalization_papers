import Theorem13bArithmeticComparison

/-! # Comparison of supersingular geometric points with the arithmetic compactification -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaTameAction Theorem12FullLevel IgusaAuxiliaryModuli
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)
variable {k : Type} [Field k] (t : Spec (.of k) ⟶ Spec (.of (DVR p))) (hk : (N : k) ≠ 0)
private abbrev h3 := (by decide : 3 ≤ 4).trans hl
local notation "F" => fieldProjection N (goodPrimeLevel N p hg) t hk (h3 N hl)
local notation "Q" => arithmeticCoarseProjection N G p hg hl
private abbrev normOpen := (coarseProjectiveJ N p G hg hl).toNormalization
local notation "ι" => normOpen N p G hg hl
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "q" => coarseProjection hk (h3 N hl) G
local notation "π" => coarseStructure hk (h3 N hl) G
local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

/-- Classifying a point of the field quotient in the arithmetic total space. -/
def coarseToArithmetic : coarseOpen hk (h3 N hl) G ⟶ arithmeticXG N p G hg hl :=
  InvariantQuotient.desc (fullAction hk (h3 N hl) G) (F ≫ Q ≫ ι) (by
    intro m
    change (schemeIso hk _ m.unop.val).hom ≫ F ≫ Q ≫ ι = _
    rw [← Category.assoc, fieldProjection_action (goodPrimeLevel N p hg) t hk _ G m, Category.assoc]
    exact congrArg (F ≫ ·) (affineSchemeQuotientπ_invariant_assoc _ m ι))

@[reassoc] theorem coarseToArithmetic_full :
    q ≫ coarseToArithmetic N p G hg hl t hk = F ≫ Q ≫ ι := by
  unfold coarseToArithmetic
  apply InvariantQuotient.projection_desc

theorem coarseToArithmetic_over : coarseToArithmetic N p G hg hl t hk ≫ f = π ≫ t := by
  apply InvariantQuotient.hom_ext (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hk (h3 N hl) G))
  rw [coarseToArithmetic_full_assoc, coarseProjection_structure_assoc]
  have hι : ι ≫ f = coarseAffineJ N p G hg hl ≫ Spec.algebraMap (DVR p) (Polynomial (DVR p)) := by
    change (coarseProjectiveJ N p G hg hl).toNormalization ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _ = _
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc, coarseProjectiveJ, Category.assoc, projectiveLine.polynomialChartι_over]
  simp only [hι]
  rw [← Category.assoc Q, coarseAffineJ_comp, goodPrimeAffineJ_over]
  let e := fieldIso N (goodPrimeLevel N p hg) t hk (h3 N hl)
  change (e.inv ≫ pullback.fst _ _) ≫ _ = _
  rw [Category.assoc, pullback.condition, ← Category.assoc, ← fieldIso_over, Iso.inv_hom_id_assoc]

theorem coarseToArithmetic_diamond (u : (ZMod N)ˣ) :
    coarseToArithmetic N p G hg hl t hk ≫ (arithmeticXGDiamond N p G hg hl u).hom =
      (coarseDiamond hk (h3 N hl) G u).hom ≫ coarseToArithmetic N p G hg hl t hk := by
  apply InvariantQuotient.hom_ext (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hk (h3 N hl) G))
  change q ≫ coarseToArithmetic N p G hg hl t hk ≫ _ = q ≫ scalarMap hk (h3 N hl) G u ≫ _
  rw [coarseToArithmetic_full_assoc, coarseProjection_scalarMap_assoc, coarseToArithmetic_full]
  simp only [Category.assoc, arithmeticXGDiamond_on_full]
  have H := fieldProjection_action (goodPrimeLevel N p hg) t hk (h3 N hl) ⊤
    (MulOpposite.op (⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u, Subgroup.mem_top _⟩ :
      (⊤ : Subgroup (GL (Fin 2) (ZMod N)))))
  have h := congrArg (· ≫ Q ≫ ι) H.symm
  simp only [Category.assoc] at h
  exact h

/-- The arithmetic comparison separates geometric supersingular orbits even when p divides |G|. -/
theorem coarseToArithmetic_separates {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (g : Spec (.of K) ⟶ Spec (.of k)) (hK : (N : K) ≠ 0)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Function.Injective (fun x : SupersingularGOrbits (p := p) hK (h3 N hl) ζ G ↦
      groundOrbitEmbedding g hk hK (h3 N hl) G ζ hζ x ≫ coarseToArithmetic N p G hg hl t hk) := by
  let _ := orientedSectionAction (p := p) hK (h3 N hl) ζ G
  let _ : IsAffine (family N (goodPrimeLevel N p hg) (h3 N hl)).base := goodPrimeFamily_affine N p hg hl
  have : IsOpenImmersion ι := arithmeticXG_openImmersion N p G hg hl
  let b := fullLevelBaseChangeProjection g hk hK (h3 N hl)
  intro x y
  refine Quotient.inductionOn₂ x y fun u v h ↦ ?_
  change (u.val ≫ b ≫ q) ≫ coarseToArithmetic N p G hg hl t hk = (v.val ≫ b ≫ q) ≫ _ at h
  simp only [Category.assoc, coarseToArithmetic_full] at h
  have he : ((u.val ≫ b) ≫ F) ≫ Q = ((v.val ≫ b) ≫ F) ≫ Q :=
    (cancel_mono ι).mp (by simpa only [Category.assoc] using h)
  obtain ⟨m, hm⟩ := (affineSchemeQuotientπ_geometric_fibre _ _ _).mp he
  have hbase (w : SupersingularPoints K p N hK ζ) :
      (w.val ≫ b) ≫ (fullLevelSchemeOver k N hk (h3 N hl)).hom = g := by
    rw [Category.assoc, ← universalFamily_structureMap, fullLevelBaseChangeProjection_over]
    change w.val ≫ (universalFamily K N hK (h3 N hl)).structureMap ≫ g = g
    rw [← Category.assoc, universalFamily_structureMap, supersingularPoint_overField, Category.id_comp]
  have hmk : (u.val ≫ b) ≫ (schemeIso hk (h3 N hl) m.unop.val).hom = v.val ≫ b := by
    apply fieldProjection_ext (goodPrimeLevel N p hg) t hk (h3 N hl)
    · rw [Category.assoc, fieldProjection_action _ _ _ _ G m, ← Category.assoc]
      exact hm
    · rw [Category.assoc, schemeIso_over, hbase, hbase]
  apply (groundOrbitEmbedding g hk hK (h3 N hl) G ζ hζ).injective
  change u.val ≫ b ≫ q = v.val ≫ b ≫ q
  calc
    _ = (u.val ≫ b) ≫ (schemeIso hk (h3 N hl) m.unop.val).hom ≫ q := by rw [changeMark_projection, Category.assoc]
    _ = _ := by rw [← Category.assoc, hmk, Category.assoc]

#print axioms coarseToArithmetic_over
#print axioms coarseToArithmetic_diamond
#print axioms coarseToArithmetic_separates
end
end Theorem13
