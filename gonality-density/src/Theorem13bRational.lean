import Theorem13bCriterion
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-! # The density inequality on the rational coarse modular open -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaAuxiliaryModuli
open IgusaTameAction Theorem12FullLevel IgusaFullLevelUniversal
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
private abbrev h3 := (by decide : 3 ≤ 4).trans hl
private theorem ratLevel : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
local notation "R" => DVR p
local notation "κ" => IsLocalRing.ResidueField (DVR p)
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "b" => Spec.algebraMap R κ
local notation "η" => Spec.algebraMap R ℚ
/-- The noncuspidal modular quotient over ℚ, independently of any reduction prime. -/
abbrev rationalCoarseOpen := coarseOpen (ratLevel N) (h3 N hl) G

/-- The structural morphism of the rational modular quotient. -/
abbrev rationalCoarseStructure : rationalCoarseOpen N G hl ⟶ Spec (.of ℚ) :=
  coarseStructure (ratLevel N) (h3 N hl) G

local notation "π" => rationalCoarseStructure N G hl
local notation "q" => coarseProjection (ratLevel N) (h3 N hl) G
local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

/-- The rational coarse modular open maps to the rational fibre of the local arithmetic model. -/
def rationalCoarseToGeneric : rationalCoarseOpen N G hl ⟶ pullback η f :=
  pullback.lift π (coarseToArithmetic N p G hg hl η (ratLevel N))
    (coarseToArithmetic_over N p G hg hl η (ratLevel N)).symm

@[reassoc, simp] theorem rationalCoarseToGeneric_over :
    rationalCoarseToGeneric N p G hg hl ≫ pullback.fst η f = π :=
  pullback.lift_fst _ _ _

private theorem rationalFullToGeneric_props :
    LocallyOfFiniteType (q ≫ rationalCoarseToGeneric N p G hg hl) ∧
      ∀ z, ((q ≫ rationalCoarseToGeneric N p G hg hl) ⁻¹' ({z} : Set _)).Finite := by
  let V := goodPrimeFamily N p hg hl
  let Q := arithmeticCoarseProjection N G p hg hl
  let n := (coarseProjectiveJ N p G hg hl).toNormalization
  let u := arithmeticOpenStructure N p G hg hl
  have hQ : Q ≫ u = V.structureMap := by
    change Q ≫ coarseAffineJ N p G hg hl ≫ _ = _
    rw [← Category.assoc, coarseAffineJ_comp, goodPrimeAffineJ_over]
  have hn : n ≫ f = u := by
    change n ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _ = _
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc, coarseProjectiveJ, Category.assoc,
      projectiveLine.polynomialChartι_over]
  let a : Over.mk V.structureMap ⟶ Over.mk u := Over.homMk Q hQ
  let c : Over.mk u ⟶ Over.mk f := Over.homMk n hn
  let j := ((Over.pullback η).map a).left
  let i := ((Over.pullback η).map c).left
  let e := fieldIso N (goodPrimeLevel N p hg) η (ratLevel N) (h3 N hl)
  let s := pullbackSymmetry f η
  have : IsFinite Q := arithmeticCoarseProjection_finite N G p hg hl
  have : IsFinite j := MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left η a).flip
    (inferInstance : IsFinite Q)
  have : IsOpenImmersion n := arithmeticXG_openImmersion N p G hg hl
  have : IsOpenImmersion i := MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left η c).flip (inferInstance : IsOpenImmersion n)
  have He : q ≫ rationalCoarseToGeneric N p G hg hl = e.inv ≫ j ≫ i ≫ s.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, rationalCoarseToGeneric_over, coarseProjection_structure]
      rw [show s.hom ≫ pullback.fst η f = pullback.snd f η from pullbackSymmetry_hom_comp_fst f η,
        show i ≫ pullback.snd f η = pullback.snd u η from Over.w _,
        show j ≫ pullback.snd u η = pullback.snd V.structureMap η from Over.w _,
        ← fieldIso_over N (goodPrimeLevel N p hg) η (ratLevel N) (h3 N hl), Iso.inv_hom_id_assoc]
    · simp only [Category.assoc, rationalCoarseToGeneric, pullback.lift_snd,
        coarseToArithmetic_full, fieldProjection]
      rw [show s.hom ≫ pullback.snd η f = pullback.fst f η from pullbackSymmetry_hom_comp_snd f η,
        show i ≫ pullback.fst f η = pullback.fst u η ≫ n from pullback.lift_fst _ _ _,
        ← Category.assoc j,
        show j ≫ pullback.fst u η = pullback.fst V.structureMap η ≫ Q from pullback.lift_fst _ _ _]
      rfl
  rw [He]
  have : IsIso s.hom := inferInstanceAs (IsIso (pullbackSymmetry f η).hom)
  have : IsIso e.inv := inferInstanceAs (IsIso (fieldIso N (goodPrimeLevel N p hg) η
    (ratLevel N) (h3 N hl)).inv)
  have : IsOpenImmersion s.hom := inferInstance
  have : IsOpenImmersion e.inv := inferInstance
  have hs : LocallyOfFiniteType s.hom := locallyOfFiniteType_of_isOpenImmersion _
  have hi₀ : LocallyOfFiniteType i := locallyOfFiniteType_of_isOpenImmersion _
  have he : LocallyOfFiniteType e.inv := locallyOfFiniteType_of_isOpenImmersion _
  have hj : LocallyOfFiniteType j := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType j).mp ‹_›).2
  have his : LocallyOfFiniteType (i ≫ s.hom) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType i s.hom hi₀ hs
  have hjis : LocallyOfFiniteType (j ≫ i ≫ s.hom) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType j (i ≫ s.hom) hj his
  refine ⟨MorphismProperty.comp_mem @LocallyOfFiniteType e.inv (j ≫ i ≫ s.hom) he hjis, fun z ↦ ?_⟩
  have hi : Function.Injective (i ≫ s.hom : _ ⟶ _) :=
    s.hom.homeomorph.injective.comp i.isOpenEmbedding.injective
  change (e.inv ⁻¹' (j ⁻¹' ((i ≫ s.hom) ⁻¹' ({z} : Set _)))).Finite
  refine Set.Finite.preimage e.inv.homeomorph.injective.injOn ?_
  exact j.finite_preimage (Set.Finite.preimage hi.injOn (Set.finite_singleton z))

private theorem infinite_degree_image_le
    {X Y Z : Scheme} (w : X ⟶ Y) [Surjective w] (i : Y ⟶ Z)
    (s : Z ⟶ Spec (.of ℚ)) [LocallyOfFiniteType s]
    [LocallyOfFiniteType (w ≫ i)]
    (hFibre : ∀ z, ((w ≫ i) ⁻¹' ({z} : Set Z)).Finite) {d : ℕ}
    (h : (SporadicLifts.pointsOfDegree (i ≫ s) d).Infinite) :
    ∃ n ≤ d, (SporadicLifts.pointsOfDegree s n).Infinite := by
  let j := w ≫ i
  have : LocallyOfFiniteType j := ‹LocallyOfFiniteType (w ≫ i)›
  have : LocallyOfFiniteType (j ≫ s) := inferInstance
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (j ≫ s)
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace s
  have hfin (z : Z) : (i ⁻¹' ({z} : Set Z)).Finite := by
    apply (hFibre z).image w |>.subset
    intro y hy
    obtain ⟨x, rfl⟩ := w.surjective y
    exact ⟨x, hy, rfl⟩
  let S := SporadicLifts.pointsOfDegree (i ≫ s) d
  let A := ⋃ n ∈ (↑(Finset.range (d + 1)) : Set ℕ), SporadicLifts.pointsOfDegree s n
  have hA : i '' S ⊆ A := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨hy₁, hy₂⟩ := hy
    have hne : (w ⁻¹' ({y} : Set Y)).Nonempty := by
      obtain ⟨x, hx⟩ := w.surjective y
      exact ⟨x, hx⟩
    obtain ⟨x, hx, hxcl⟩ := nonempty_inter_closedPoints hne
      (hy₁.preimage w.continuous).isLocallyClosed
    have hxq : w x = y := hx
    have hclosed : IsClosed ({i y} : Set Z) := by
      have : IsClosedImmersion (X.fromSpecResidueField x) :=
        isClosed_singleton_iff_isClosedImmersion.mp hxcl
      let g := X.fromSpecResidueField x ≫ j
      have : IsFinite g := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr (by
        change LocallyOfFiniteType (X.fromSpecResidueField x ≫ j)
        infer_instance)
      have hg := g.isClosedMap.isClosed_range
      change IsClosed (Set.range ((j : X → Z) ∘ (X.fromSpecResidueField x))) at hg
      simpa only [Set.range_comp, Scheme.range_fromSpecResidueField,
        Set.image_singleton, j, Scheme.Hom.comp_apply, hxq] using hg
    have hpos : d ≠ 0 := by
      have h := (j ≫ s).residueDegree_ne_zero_of_isClosed hxcl
      change ((w ≫ i) ≫ s).residueDegree x ≠ 0 at h
      rw [Category.assoc, Scheme.Hom.residueDegree_comp, hxq, hy₂] at h
      exact fun he ↦ h (by simp [he])
    have hd : s.residueDegree (i y) ≤ d := by
      rw [Scheme.Hom.residueDegree_comp] at hy₂
      have hp : 0 < i.residueDegree y := Nat.pos_of_ne_zero fun he ↦ hpos (by simpa [he] using hy₂.symm)
      rw [← hy₂]
      exact Nat.le_mul_of_pos_right _ hp
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), hclosed, rfl⟩⟩
  by_contra! hno
  have hf : A.Finite := (Finset.range (d + 1)).finite_toSet.biUnion fun n hn ↦
    hno n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  apply h
  exact (hf.preimage' fun z _ ↦ hfin z).subset fun y hy ↦ hA ⟨y, hy, rfl⟩

include hd in
/-- The density bound for the rational modular coarse open, which is independent of the good prime. -/
theorem density_bound_of_rationalCoarseOpen [Smooth (pullback.snd f b)]
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree π d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  let i := rationalCoarseToGeneric N p G hg hl
  let s := pullback.fst η f
  have : Surjective q := InvariantQuotient.instSurjectiveProjection
    (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction (ratLevel N) (h3 N hl) G))
  have : IsProper f := arithmeticXG_proper N p G hg hl
  have : LocallyOfFiniteType s := inferInstanceAs (LocallyOfFiniteType (pullback.fst η f))
  have := (rationalFullToGeneric_props N p G hg hl).1
  have hinf' : (SporadicLifts.pointsOfDegree (i ≫ s) d).Infinite := by
    rw [show i ≫ s = π from rationalCoarseToGeneric_over N p G hg hl]
    exact hinf
  obtain ⟨k, hk, hkinf⟩ := infinite_degree_image_le q i s
    (rationalFullToGeneric_props N p G hg hl).2 hinf'
  exact (density_bound_of_arithmeticXG_closed_smooth N p G hg hl hd hs k hkinf).trans (by exact_mod_cast hk)

include hd in
/-- The density bound for the rational modular quotient from regular closed stalks in reduction. -/
theorem density_bound_of_rationalCoarseOpen_closed_regular
    (h : ∀ x : (pullback f b : Scheme), IsClosed ({x} : Set _) →
      IsRegularLocalRing ((pullback f b : Scheme).presheaf.stalk x))
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree π d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  have := arithmeticXG_closed_smooth_of_closed_regular N p G hg hl h
  exact density_bound_of_rationalCoarseOpen N p G hg hl hd hs d hinf

#print axioms rationalCoarseToGeneric_over
#print axioms density_bound_of_rationalCoarseOpen
#print axioms density_bound_of_rationalCoarseOpen_closed_regular
end
end Theorem13
