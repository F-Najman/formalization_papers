import Paper63Standalone34Auxiliary
import Theorem13bArithmeticComparison
import Theorem13bCuspAffineRestriction

/-! # The retained-level moduli interpretation on the arithmetic affine j-cover -/

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti TauCeti.AlgebraicGeometry
open ModuliProblem IgusaAuxiliaryModuli IgusaAuxiliaryCommon IgusaAuxiliaryTameOrbit
open IgusaTameAction IgusaPrincipalMass
open SectionFive.GoodPrime Theorem13 TheoremTwelve.ArithmeticFull
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {K : Type} [Field K] [IsAlgClosed K] {N M : ℕ} [NeZero N] [NeZero M]
  (hNM : N ∣ M) (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)
  (G : Subgroup (GL (Fin 2) (ZMod N)))

private abbrev S := Spec (.of K)

private abbrev overField (E : EllipticCurveGeom (S (K := K))) : EllObj (S (K := K)) :=
  EllObj.mk _ (𝟙 _) E

private abbrev Marks (E : EllipticCurveGeom (S (K := K))) (m : ℕ) [NeZero m] :=
  (gamma (S (K := K)) m).obj (op (overField E))

private abbrev restrictMark {E : EllipticCurveGeom (S (K := K))} (α : Marks E M) : Marks E N :=
  (restrictLevel hNM hN hM).app _ α

/-- An arbitrary marking at an invertible retained level lifts to any finer invertible level. -/
theorem exists_fine_marking (E : EllipticCurveGeom (S (K := K))) (β : Marks E N) :
    ∃ α : Marks E M, restrictMark hNM hN hM α = β := by
  obtain ⟨φ, hφ⟩ := E.exists_isFiberwiseInjective hM
  let α : Marks E M := (gammaNaiveToGamma (S (K := K)) M).app _
    ((naiveLevelEquiv (overField E)).symm ⟨φ, hφ⟩)
  obtain ⟨g, hg⟩ := exists_changeMark hN (𝟙 (S (K := K))) E
    (restrictMark hNM hN hM α) β
  obtain ⟨m, hm⟩ := reduceGL_surjective hNM g
  refine ⟨changeMark m α, ?_⟩
  change (restrictLevel hNM hN hM).app _ (changeMark m α) = β
  rw [restrictLevel_changeMark, hm]
  exact hg

/-- Fine markings have the same retained-level class modulo G precisely when they
differ by a pointed elliptic isomorphism and an element of the pulled-back subgroup. -/
theorem fine_orbit_iff_retained_orbit
    {E F : EllipticCurveGeom (S (K := K))} (α : Marks E M) (β : Marks F M) :
    (∃ (m : G.comap (reduceGL hNM)) (σ : overField E ⟶ overField F), σ.base = 𝟙 _ ∧
      (gamma (S (K := K)) M).map σ.op β = changeMark m.val α) ↔
    (∃ (g : G) (σ : overField E ⟶ overField F), σ.base = 𝟙 _ ∧
      (gamma (S (K := K)) N).map σ.op (restrictMark hNM hN hM β) =
        changeMark g.val (restrictMark hNM hN hM α)) := by
  constructor
  · rintro ⟨m, σ, hσ, h⟩
    refine ⟨⟨reduceGL hNM m.val, m.property⟩, σ, hσ, ?_⟩
    rw [← restrictLevel_map]
    exact (congrArg ((restrictLevel hNM hN hM).app (op (overField E))) h).trans
      (restrictLevel_changeMark hNM hN hM m.val α)
  · rintro ⟨g, σ, hσ, h⟩
    obtain ⟨m, hm⟩ := exists_changeMark hM (𝟙 (S (K := K))) E α
      ((gamma (S (K := K)) M).map σ.op β)
    have hred : reduceGL hNM m = g.val := by
      have hh := congrArg ((restrictLevel hNM hN hM).app (op (overField E))) hm
      rw [restrictLevel_changeMark, restrictLevel_map, h] at hh
      have heq : changeMark ((reduceGL hNM m) * g.val⁻¹)
          (restrictMark hNM hN hM α) = restrictMark hNM hN hM α := by
        rw [changeMark_mul, hh, ← changeMark_mul, mul_inv_cancel, changeMark_one]
      have he := eq_one_of_changeMark_eq_self hN (𝟙 (S (K := K))) E _ _ heq
      calc
        reduceGL hNM m = (reduceGL hNM m * g.val⁻¹) * g.val := by simp [mul_assoc]
        _ = g.val := by rw [he, one_mul]
    refine ⟨⟨m, ?_⟩, σ, hσ, hm.symm⟩
    change reduceGL hNM m ∈ G
    rw [hred]
    exact g.property

variable {p : ℕ} [Fact p.Prime] (hpM : ¬ p ∣ M) (h4M : 4 ≤ M)
  (t : S (K := K) ⟶ Spec (.of (DVR p)))

private abbrev h3M : 3 ≤ M := (by decide : 3 ≤ 4).trans h4M
local notation "R" => DVR p
local notation "H" => G.comap (reduceGL hNM)
local notation "V" => goodPrimeFamily M p hpM h4M
local notation "U" => arithmeticCoarseOpen M H p hpM h4M
local notation "Q" => arithmeticCoarseProjection M H p hpM h4M
local notation "a" => coarseAffineJ M p H hpM h4M ≫ Spec.algebraMap R (Polynomial R)
local notation "e" => fieldIso M (goodPrimeLevel M p hpM) t hM (h3M h4M)
local notation "F₀" => fieldProjection M (goodPrimeLevel M p hpM) t hM (h3M h4M)
local notation "π" => Over.hom (fullLevelSchemeOver K M hM (h3M h4M))

private theorem coarseProjection_over : Q ≫ a = (V).structureMap := by
  rw [← Category.assoc, coarseAffineJ_comp, goodPrimeAffineJ_over]

private def projectionOver : Over.mk (V).structureMap ⟶ Over.mk a :=
  Over.homMk Q (coarseProjection_over hNM G hpM h4M)

/-- The affine j-cover of the arithmetic normalization, over the given coefficient field. -/
abbrev retainedAffineFibre := pullback a t

/-- This affine fibre is taken from the finite-j chart of the arithmetic compactification. -/
theorem affine_chart_isPullback :
    IsPullback (coarseProjectiveJ M p H hpM h4M).toNormalization
      (coarseAffineJ M p H hpM h4M) (coarseProjectiveJ M p H hpM h4M).fromNormalization
      (projectiveLine.polynomialChartι R 0) :=
  arithmeticXG_affineJ_pullback M p hpM h4M H

local notation "f" => arithmeticXGStructure M p H hpM h4M
local notation "ι" => Scheme.Hom.toNormalization (coarseProjectiveJ M p H hpM h4M)

private theorem affine_inclusion_over : ι ≫ f = a := by
  change ι ≫ (coarseProjectiveJ M p H hpM h4M).fromNormalization ≫ _ = a
  rw [Scheme.Hom.toNormalization_fromNormalization_assoc, coarseProjectiveJ, Category.assoc,
    projectiveLine.polynomialChartι_over]

private def affineInclusionOver : Over.mk a ⟶ Over.mk f :=
  Over.homMk ι (affine_inclusion_over hNM G hpM h4M)

/-- Inclusion of the finite-j chart into the arithmetic model over the given field. -/
def retainedAffineInclusion : retainedAffineFibre hNM G hpM h4M t ⟶ pullback f t :=
  ((Over.pullback t).map (affineInclusionOver hNM G hpM h4M)).left

theorem retainedAffineInclusion_isOpenImmersion :
    IsOpenImmersion (retainedAffineInclusion hNM G hpM h4M t) := by
  exact MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left t
    (affineInclusionOver hNM G hpM h4M)).flip (arithmeticXG_openImmersion M p H hpM h4M)

/-- On an integral field fibre the nonempty modular affine chart gives its function field. -/
def retainedAffine_functionField [IsIntegral (pullback f t : Scheme)]
    [IsIntegral (retainedAffineFibre hNM G hpM h4M t)] :
    (pullback f t : Scheme).functionField ≃+*
      (retainedAffineFibre hNM G hpM h4M t).functionField := by
  let i := retainedAffineInclusion hNM G hpM h4M t
  have : IsOpenImmersion i := retainedAffineInclusion_isOpenImmersion hNM G hpM h4M t
  exact i.functionFieldEquiv

include hM in
/-- Forgetting the fine marking in the field fibre of the arithmetic affine j-cover. -/
def fullToRetainedAffine : fullLevelScheme K M ⟶ retainedAffineFibre hNM G hpM h4M t :=
  (e).inv ≫ ((Over.pullback t).map (projectionOver hNM G hpM h4M)).left

@[reassoc] private theorem fullToRetainedAffine_fst :
    fullToRetainedAffine hNM hM G hpM h4M t ≫ pullback.fst a t = F₀ ≫ Q := by
  rw [fullToRetainedAffine, Category.assoc]
  change (e).inv ≫ ((Over.pullback t).map (projectionOver hNM G hpM h4M)).left ≫
    pullback.fst (Over.mk a).hom t = _
  rw [(Over.isPullback_pullback_map_left t (projectionOver hNM G hpM h4M)).w, ← Category.assoc]
  rfl

@[reassoc] private theorem fullToRetainedAffine_snd :
    fullToRetainedAffine hNM hM G hpM h4M t ≫ pullback.snd a t = π := by
  simp only [fullToRetainedAffine, Category.assoc]
  rw [show ((Over.pullback t).map (projectionOver hNM G hpM h4M)).left ≫ pullback.snd a t =
    pullback.snd (V).structureMap t from Over.w _]
  rw [← fieldIso_over M (goodPrimeLevel M p hpM) t hM (h3M h4M), Iso.inv_hom_id_assoc]

private theorem fullToRetainedAffine_finite :
    IsFinite (fullToRetainedAffine hNM hM G hpM h4M t) := by
  have : IsFinite Q := arithmeticCoarseProjection_finite M H p hpM h4M
  have : IsFinite ((Over.pullback t).map (projectionOver hNM G hpM h4M)).left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left t
      (projectionOver hNM G hpM h4M)).flip (inferInstance : IsFinite Q)
  unfold fullToRetainedAffine
  infer_instance

private theorem fullToRetainedAffine_surjective :
    Surjective (fullToRetainedAffine hNM hM G hpM h4M t) := by
  let _ : Finite Hᵐᵒᵖ := Finite.of_equiv H MulOpposite.opEquiv
  let _ : IsAffine (V).base := goodPrimeFamily_affine M p hpM h4M
  have : Surjective Q := IgusaAuxiliaryModuli.affineSchemeQuotientπ_surjective _
  have : Surjective ((Over.pullback t).map (projectionOver hNM G hpM h4M)).left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left t
      (projectionOver hNM G hpM h4M)).flip (inferInstance : Surjective Q)
  unfold fullToRetainedAffine
  infer_instance

private theorem fullToRetainedAffine_eq_iff (x y : S (K := K) ⟶ fullLevelScheme K M)
    (hx : x ≫ π = 𝟙 _) (hy : y ≫ π = 𝟙 _) :
    x ≫ fullToRetainedAffine hNM hM G hpM h4M t =
      y ≫ fullToRetainedAffine hNM hM G hpM h4M t ↔
    ∃ m : H, x ≫ (schemeIso hM (h3M h4M) m.val).hom = y := by
  let _ : Finite Hᵐᵒᵖ := Finite.of_equiv H MulOpposite.opEquiv
  let _ : IsAffine (V).base := goodPrimeFamily_affine M p hpM h4M
  constructor
  · intro h
    have hh := congrArg (· ≫ pullback.fst a t) h
    have he : (x ≫ F₀) ≫ Q = (y ≫ F₀) ≫ Q := by
      simpa only [Category.assoc, fullToRetainedAffine_fst] using hh
    obtain ⟨m, hm⟩ := (affineSchemeQuotientπ_geometric_fibre _ _ _).mp he
    refine ⟨m.unop, ?_⟩
    apply fieldProjection_ext (goodPrimeLevel M p hpM) t hM (h3M h4M)
    · rw [Category.assoc, fieldProjection_action _ _ _ _ H m, ← Category.assoc]
      exact hm
    · rw [Category.assoc, schemeIso_over, hx, hy]
  · rintro ⟨m, rfl⟩
    apply pullback.hom_ext
    · simp only [Category.assoc, fullToRetainedAffine_fst]
      have he := fieldProjection_action_assoc (goodPrimeLevel M p hpM) t hM (h3M h4M) H
        (MulOpposite.op m) Q
      have hQ : ((arithmeticAction M (goodPrimeLevel M p hpM) (h3M h4M) H)
          (MulOpposite.op m)).asIso.hom ≫ Q = Q :=
        affineSchemeQuotientπ_invariant _ _
      rw [hQ] at he
      simpa only [Category.assoc, fieldProjection, MulOpposite.unop_op] using
        congrArg (x ≫ ·) he.symm
    · simp only [Category.assoc, fullToRetainedAffine_snd, schemeIso_over]

/-- The arithmetic affine cover identifies two fine markings exactly when their retained
markings determine the same elliptic curve with G-orbit of level structure. -/
theorem arithmeticAffine_retainedClass_eq_iff
    {E F : EllipticCurveGeom (S (K := K))} (α : Marks E M) (β : Marks F M) :
    classifyFullLevel (K := K) (N := M) α ≫ fullToRetainedAffine hNM hM G hpM h4M t =
      classifyFullLevel (K := K) (N := M) β ≫ fullToRetainedAffine hNM hM G hpM h4M t ↔
    ∃ (g : G) (σ : overField E ⟶ overField F), σ.base = 𝟙 _ ∧
      (gamma (S (K := K)) N).map σ.op (restrictMark hNM hN hM β) =
        changeMark g.val (restrictMark hNM hN hM α) := by
  rw [fullToRetainedAffine_eq_iff hNM hM G hpM h4M t _ _
    (classifyFullLevel_comp_structure hM (h3M h4M) α)
    (classifyFullLevel_comp_structure hM (h3M h4M) β)]
  refine Iff.trans ?_ (fine_orbit_iff_retained_orbit hNM hN hM G α β)
  apply exists_congr
  intro m
  rw [← classify_changeMark hM (h3M h4M), ← Category.id_comp (classifyFullLevel β)]
  exact classifyFullLevel_eq_iff hM (h3M h4M) (X := overField E) (Y := overField F)
    rfl rfl (changeMark m.val α) β (𝟙 (S (K := K)))

/-- Classify a retained marking on the actual arithmetic field fibre using any fine lift. -/
def classifyRetained (E : EllipticCurveGeom (S (K := K))) (β : Marks E N) :
    S (K := K) ⟶ retainedAffineFibre hNM G hpM h4M t :=
  classifyFullLevel (exists_fine_marking hNM hN hM E β).choose ≫
    fullToRetainedAffine hNM hM G hpM h4M t

theorem classifyRetained_of_fine {E : EllipticCurveGeom (S (K := K))} (α : Marks E M) :
    classifyRetained hNM hN hM G hpM h4M t E (restrictMark hNM hN hM α) =
      classifyFullLevel (K := K) (N := M) α ≫ fullToRetainedAffine hNM hM G hpM h4M t := by
  unfold classifyRetained
  apply (arithmeticAffine_retainedClass_eq_iff hNM hN hM G hpM h4M t _ _).mpr
  exact ⟨1, 𝟙 _, rfl, by
    rw [(exists_fine_marking hNM hN hM E
      (restrictMark hNM hN hM α)).choose_spec]
    simp⟩

/-- Two retained markings classify the same point precisely when their G-orbits
are carried to each other by an elliptic isomorphism over the field. -/
theorem classifyRetained_eq_iff {E F : EllipticCurveGeom (S (K := K))}
    (α : Marks E N) (β : Marks F N) :
    classifyRetained hNM hN hM G hpM h4M t E α =
      classifyRetained hNM hN hM G hpM h4M t F β ↔
    ∃ (g : G) (σ : overField E ⟶ overField F), σ.base = 𝟙 _ ∧
      (gamma (S (K := K)) N).map σ.op β = changeMark g.val α := by
  unfold classifyRetained
  rw [arithmeticAffine_retainedClass_eq_iff hNM hN hM G hpM h4M t,
    (exists_fine_marking hNM hN hM E α).choose_spec,
    (exists_fine_marking hNM hN hM F β).choose_spec]

/-- Every geometric point in the arithmetic affine chart arises from an elliptic
curve with a retained marking, in either characteristic. -/
theorem classifyRetained_surjective (z : S (K := K) ⟶ retainedAffineFibre hNM G hpM h4M t)
    (hz : z ≫ pullback.snd a t = 𝟙 _) :
    ∃ (E : EllipticCurveGeom (S (K := K))) (β : Marks E N),
      classifyRetained hNM hN hM G hpM h4M t E β = z := by
  let j := fullToRetainedAffine hNM hM G hpM h4M t
  have : IsFinite j := fullToRetainedAffine_finite hNM hM G hpM h4M t
  have : Surjective j := fullToRetainedAffine_surjective hNM hM G hpM h4M t
  obtain ⟨y, hy⟩ := (j.exists_comp_eq_iff_mem_range z).mpr (j.surjective _)
  have hybase : y ≫ π = 𝟙 _ := by
    rw [← fullToRetainedAffine_snd hNM hM G hpM h4M t, ← Category.assoc, hy, hz]
  obtain ⟨E, α, hα⟩ := classifyFullLevel_surjective hM (h3M h4M) y hybase
  refine ⟨E, restrictMark hNM hN hM α, ?_⟩
  rw [classifyRetained_of_fine, hα]
  exact hy

/-- The arithmetic diamond scales the retained marking by p. This equation holds
on the finite-j chart after any algebraically closed extension of either fibre. -/
theorem classifyRetained_scalar_on_model
    (hpN : ¬ p ∣ N) (E : EllipticCurveGeom (S (K := K))) (β : Marks E N) :
    let uM := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpM)
    let uN := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN)
    let i := pullback.fst a t ≫ (coarseProjectiveJ M p H hpM h4M).toNormalization
    classifyRetained hNM hN hM G hpM h4M t E β ≫ i ≫
      (arithmeticXGDiamond M p H hpM h4M uM).hom =
      classifyRetained hNM hN hM G hpM h4M t E
        (changeMark (Matrix.GeneralLinearGroup.scalar (Fin 2) uN) β) ≫ i := by
  dsimp only
  let uM := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpM)
  let uN := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN)
  let m := Matrix.GeneralLinearGroup.scalar (Fin 2) uM
  let i := pullback.fst a t ≫ (coarseProjectiveJ M p H hpM h4M).toNormalization
  change classifyRetained hNM hN hM G hpM h4M t E β ≫ i ≫
    (arithmeticXGDiamond M p H hpM h4M uM).hom =
    classifyRetained hNM hN hM G hpM h4M t E
      (changeMark (Matrix.GeneralLinearGroup.scalar (Fin 2) uN) β) ≫ i
  obtain ⟨α, hα⟩ := exists_fine_marking hNM hN hM E β
  have hβ := restrictLevel_changeMark hNM hN hM m α
  change restrictMark hNM hN hM (changeMark m α) =
    changeMark (reduceGL hNM m) (restrictMark hNM hN hM α) at hβ
  rw [show reduceGL hNM m = Matrix.GeneralLinearGroup.scalar (Fin 2) uN from
    reduce_scalar hNM _ _, hα] at hβ
  rw [← hβ, ← hα, classifyRetained_of_fine, classifyRetained_of_fine]
  simp only [i, Category.assoc, fullToRetainedAffine_fst_assoc, arithmeticXGDiamond_on_full]
  rw [classify_changeMark hM (h3M h4M) m α]
  let g : (⊤ : Subgroup (GL (Fin 2) (ZMod M))) := ⟨m, Subgroup.mem_top _⟩
  have he := fieldProjection_action_assoc (goodPrimeLevel M p hpM) t hM (h3M h4M) ⊤
    (MulOpposite.op g) (Q ≫ ι)
  simpa only [Category.assoc, fieldProjection, MulOpposite.unop_op, g, m] using
    congrArg (classifyFullLevel (K := K) (N := M) α ≫ ·) he.symm

#print axioms exists_fine_marking
#print axioms fine_orbit_iff_retained_orbit
#print axioms affine_chart_isPullback
#print axioms retainedAffine_functionField
#print axioms arithmeticAffine_retainedClass_eq_iff
#print axioms classifyRetained_eq_iff
#print axioms classifyRetained_surjective
#print axioms classifyRetained_scalar_on_model

end
end Paper63Standalone34
