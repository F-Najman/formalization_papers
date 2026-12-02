import DensityWeightedIntersection
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Independence of polarized surface sections

The repeated Cartier-cut formula gives a canonical weighted Euler intersection number
in arbitrary dimension. Every polarized Cartier flag ending in dimension at most two
computes that number by the actual surface intersection. A finite-flat commuting square
between two sections gives the corresponding ambient weighted projection formula.

This file builds against the pinned Tau Ceti project with DensityWeightedIntersection,
Lemma43Intersection, and SurfaceFrobeniusProjection on the Lean path.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Topology

namespace GonalityDensity

universe u

noncomputable section

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [projX : X.IsProjectiveOver K]

include projX

private theorem affineCover_closedAux (n : ℕ) (Z : Set X) (hZ : IsClosed Z)
    (hZdim : topologicalKrullDim Z ≤ (n : WithBot ℕ∞)) :
    ∃ U : Fin (n + 1) → X.Opens, (∀ i, IsAffineOpen (U i)) ∧
      ∀ x ∈ Z, ∃ i, x ∈ U i := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  rcases isEmpty_or_nonempty Z with hEmpty | hNonempty
  · exact ⟨fun _ ↦ ⊥, fun _ ↦ isAffineOpen_bot X, fun x hx ↦ (hEmpty.false ⟨x, hx⟩).elim⟩
  have hfin : (genericPoints Z).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  obtain ⟨U, hU, hContain, _⟩ := X.exists_isAffineOpen_superset_of_isProjectiveOver K
    (W := ⊤) (hfin.image Subtype.val) (by simp)
  let W : Set Z := Subtype.val ⁻¹' (U : Set X)
  have hDense : Dense W := (dense_iff_closure_eq.mpr genericPoints.closure).mono fun y hy ↦
    hContain ⟨y, hy, rfl⟩
  have hOpen : IsOpen W := U.isOpen.preimage continuous_subtypeVal
  have hFinite : (n : WithBot ℕ∞) ≠ ⊤ := by
    change ((n : ℕ∞) : WithBot ℕ∞) ≠ ((⊤ : ℕ∞) : WithBot ℕ∞)
    exact fun h ↦ ENat.natCast_ne_top n (WithBot.coe_inj.mp h)
  have hDrop := hOpen.topologicalKrullDim_compl_lt hDense (ne_top_of_le_ne_top hFinite hZdim)
  let D : Set X := Z \ (U : Set X)
  let t (x : D) : ↥(Wᶜ) := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  have hind : IsInducing t := by
    apply ((IsInducing.subtypeVal (t := Z)).comp
      (IsInducing.subtypeVal (t := Wᶜ))).of_comp_iff.mp
    exact IsInducing.subtypeVal
  have hDdim := hind.topologicalKrullDim_le.trans_lt (hDrop.trans_le hZdim)
  cases n with
  | zero =>
    refine ⟨fun _ ↦ U, fun _ ↦ hU, fun x hx ↦ ⟨0, ?_⟩⟩
    by_contra! hn
    let z : D := ⟨x, hx, hn⟩
    have : Nonempty (IrreducibleCloseds D) :=
      ⟨{ carrier := closure ({z} : Set D)
         isClosed' := isClosed_closure
         isIrreducible' := isIrreducible_singleton.closure }⟩
    exact (not_lt_of_ge (Order.krullDim_nonneg : 0 ≤ topologicalKrullDim D)) hDdim
  | succ n =>
    have hDle : topologicalKrullDim D ≤ (n : WithBot ℕ∞) := by
      rcases eq_or_ne (topologicalKrullDim D) ⊥ with h | h
      · rw [h]
        exact bot_le
      · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h
        have hlt : a < ((n + 1 : ℕ) : ℕ∞) := by
          exact WithBot.coe_lt_coe.mp (ha ▸ hDdim)
        lift a to ℕ using ne_top_of_lt hlt
        rw [← ha]
        exact WithBot.coe_le_coe.mpr
          (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hlt)))
    obtain ⟨V, hV, hVcover⟩ :=
      affineCover_closedAux n D (hZ.inter U.isOpen.isClosed_compl) hDle
    refine ⟨Fin.cons U V, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hU
      · simpa using hV j
    · intro x hx
      by_cases hxU : x ∈ U
      · exact ⟨0, by simpa using hxU⟩
      · obtain ⟨j, hj⟩ := hVcover x ⟨hx, hxU⟩
        exact ⟨j.succ, by simpa using hj⟩
termination_by n

/-- A projective scheme of dimension at most n can be covered by n+1 affine opens. -/
theorem exists_affineCover_of_projective_dim_le (n : ℕ)
    (hDim : topologicalKrullDim X ≤ (n : WithBot ℕ∞)) :
    ∃ U : Fin (n + 1) → X.Opens, (∀ i, IsAffineOpen (U i)) ∧ Finset.univ.sup U = ⊤ := by
  obtain ⟨U, hU, hw⟩ := affineCover_closedAux (K := K) n (Set.univ : Set X) isClosed_univ
    (topologicalKrullDim_subspace_le X _ |>.trans hDim)
  refine ⟨U, hU, eq_top_iff.mpr (fun x _ ↦ ?_)⟩
  obtain ⟨i, hi⟩ := hw x trivial
  exact Finset.le_sup (f := U) (Finset.mem_univ i) hi

/-- Grothendieck vanishing for projective schemes over a field. -/
theorem subsingleton_cohomology_of_projective_dim_le (n : ℕ)
    (hDim : topologicalKrullDim X ≤ (n : WithBot ℕ∞)) (F : X.Modules)
    [F.IsQuasicoherent] {q : ℕ} (hq : n + 1 ≤ q) : Subsingleton (Cohomology F q) := by
  obtain ⟨U, hU, hcover⟩ := exists_affineCover_of_projective_dim_le (K := K) n hDim
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of K))]
    infer_instance
  exact subsingleton_cohomology_of_isAffineOpen_of_card_le F Finset.univ_nonempty U
    (fun i _ ↦ hU i) hcover q (by simpa using hq)

end

end GonalityDensity

#print axioms GonalityDensity.exists_affineCover_of_projective_dim_le
#print axioms GonalityDensity.subsingleton_cohomology_of_projective_dim_le

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable (K : Type u) [Field K]

section Euler

variable {X : Scheme.{u}} [X.Over (Spec (.of K))] [projX : X.IsProjectiveOver K]

include projX in
private theorem exists_projectiveEulerBound :
    ∃ N : ℕ, ∀ (M : X.Modules) [M.IsQuasicoherent] (n : ℕ), N ≤ n →
      Subsingleton (Cohomology M n) :=
  (X ↘ Spec (.of K)).exists_subsingleton_cohomology_of_isAffine

private def projectiveEulerBound : ℕ := (exists_projectiveEulerBound K (X := X)).choose

private theorem projectiveEulerBound_spec (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (h : projectiveEulerBound K (X := X) ≤ n) : Subsingleton (Cohomology M n) :=
  (exists_projectiveEulerBound K (X := X)).choose_spec M n h

/-- The Euler characteristic of a line-bundle class on a projective scheme in arbitrary
dimension, computed past a uniform cohomological vanishing bound. -/
def projectiveEulerClass (L : LineBundleClass X) : ℤ :=
  LineBundleClass.eulerCharBelow K L (projectiveEulerBound K (X := X))

omit projX in
private theorem eulerCharBelow_class_stable (L : LineBundleClass X) {n m : ℕ} (hnm : n ≤ m)
    (hvan : ∀ (F : X.Modules) [F.IsQuasicoherent] (q : ℕ), n ≤ q →
      Subsingleton (Cohomology F q)) :
    LineBundleClass.eulerCharBelow K L n = LineBundleClass.eulerCharBelow K L m := by
  obtain ⟨E, rfl⟩ := LineBundleClass.mk_surjective L
  simp only [LineBundleClass.eulerCharBelow_mk]
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have := hvan E.obj m hm
    rw [eulerCharBelow_succ, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero]
    exact ih

private theorem projectiveEulerClass_eq_cutoff (L : LineBundleClass X) {n : ℕ}
    (hvan : ∀ (F : X.Modules) [F.IsQuasicoherent] (q : ℕ), n ≤ q →
      Subsingleton (Cohomology F q)) :
    projectiveEulerClass K L = LineBundleClass.eulerCharBelow K L n := by
  unfold projectiveEulerClass
  exact (eulerCharBelow_class_stable K L (le_max_right _ _)
    (projectiveEulerBound_spec K)).trans
      (eulerCharBelow_class_stable K L (le_max_left _ _) hvan).symm

/-- An effective Cartier cut changes Euler characteristic by the finite difference associated
to its inverse line bundle. This formula allows singular and nonreduced intermediate cuts. -/
theorem projectiveEulerClass_cartier_cut {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (L : LineBundleClass X) :
    letI : I.subscheme.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
    projectiveEulerClass K (LineBundleClass.pullback I.subschemeι L) =
      projectiveEulerClass K L -
        projectiveEulerClass K (L * LineBundleClass.mk hI.toInvertibleSheaf) := by
  let : I.subscheme.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  let n := max (projectiveEulerBound K (X := X)) (projectiveEulerBound K (X := I.subscheme))
  have hX : projectiveEulerBound K (X := X) ≤ n + 1 := le_trans (le_max_left _ _) (Nat.le_succ _)
  have hIbound : projectiveEulerBound K (X := I.subscheme) ≤ n := le_max_right _ _
  have hvanI (M : I.subscheme.Modules) [M.IsQuasicoherent] (q : ℕ) (hq : n ≤ q) :=
    projectiveEulerBound_spec K M q (hIbound.trans hq)
  have hvanX (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (hq : n + 1 ≤ q) :=
    projectiveEulerBound_spec K M q (hX.trans hq)
  rw [projectiveEulerClass_eq_cutoff K _ hvanI, projectiveEulerClass_eq_cutoff K L hvanX,
    projectiveEulerClass_eq_cutoff K (L * _) hvanX]
  obtain ⟨E, rfl⟩ := LineBundleClass.mk_surjective L
  let F := (InvertibleSheaf.toFiniteLocallyFree X).obj E
  let e := InvertibleSheaf.tensorProductObjIso E hI.toInvertibleSheaf ≪≫
    whiskerLeftIso E.obj (eqToIso hI.toInvertibleSheaf_obj)
  have h := I.eulerCharBelow_sub_tensor_sheaf K F n
    (fun j _ _ ↦ (finiteDimensional_cohomology_congr K e j).mp inferInstance)
    (fun _ _ ↦ inferInstance)
    (projectiveEulerBound_spec K _ n hIbound)
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk,
    LineBundleClass.eulerCharBelow_mk, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk, eulerCharBelow_congr K e (n + 1)]
  rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at h
  exact h.symm

end Euler

section Flags

open Scheme

/-- Finite difference of a function on line-bundle classes, in a polarization direction. -/
def lineBundleDifference {X : Scheme.{u}} (H : LineBundleClass X)
    (F : LineBundleClass X → ℤ) (L : LineBundleClass X) : ℤ :=
  F L - F (L * H⁻¹)

variable {A : Scheme.{u}} [A.Over (Spec (.of K))] [A.IsProjectiveOver K]
  {H : LineBundleClass A}

private theorem PolarizedCartierFlag.isProjectiveOver {B : Scheme.{u}} {i : B ⟶ A} {n : ℕ}
    (flag : PolarizedCartierFlag H B i n) :
    letI : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
    B.IsProjectiveOver K := by
  let : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
  have := flag.isClosedImmersion
  have : i.IsOver (Spec (.of K)) := ⟨rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion K i

private theorem projectiveEulerClass_over_congr {B : Scheme.{u}} {o o' : B.Over (Spec (.of K))}
    (h : o = o') {p : @Scheme.IsProjectiveOver K _ B o}
    {p' : @Scheme.IsProjectiveOver K _ B o'} (L : LineBundleClass B) :
    @projectiveEulerClass K _ B o p L = @projectiveEulerClass K _ B o' p' L := by
  subst o'
  rfl

/-- The Euler characteristic on a complete-intersection flag is the iterated polarization
difference of the original Euler characteristic. Only the ambient polarization and length
enter the formula. -/
theorem PolarizedCartierFlag.projectiveEulerClass_pullback
    {B : Scheme.{u}} {i : B ⟶ A} {n : ℕ}
    (flag : PolarizedCartierFlag H B i n) (L : LineBundleClass A) :
    letI : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
    letI : B.IsProjectiveOver K := flag.isProjectiveOver K
    projectiveEulerClass K (LineBundleClass.pullback i L) =
      ((lineBundleDifference H)^[n] (projectiveEulerClass K)) L := by
  induction flag generalizing L with
  | base =>
    simp only [LineBundleClass.pullback_id, Function.iterate_zero, id_eq]
    apply projectiveEulerClass_over_congr K
    cases ‹A.Over (Spec (.of K))›
    congr
  | @cut B i n previous I hI hclass ih =>
    let : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
    let : B.IsProjectiveOver K := previous.isProjectiveOver K
    let canonical : I.subscheme.Over (Spec (.of K)) :=
      ⟨(I.subschemeι ≫ i) ≫ A ↘ Spec (.of K)⟩
    let induced : I.subscheme.Over (Spec (.of K)) :=
      ⟨I.subschemeι ≫ i ≫ A ↘ Spec (.of K)⟩
    have ho : canonical = induced :=
      congrArg (fun f : I.subscheme ⟶ Spec (.of K) ↦ (⟨f⟩ : I.subscheme.Over _))
        (Category.assoc I.subschemeι i (A ↘ Spec (.of K)))
    let : I.subscheme.Over (Spec (.of K)) := induced
    have : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
    let : I.subscheme.IsProjectiveOver K :=
      Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
    have hcut := projectiveEulerClass_cartier_cut K hI (LineBundleClass.pullback i L)
    have hInv := congrArg Inv.inv hclass
    rw [inv_inv, ← LineBundleClass.pullback_inv] at hInv
    rw [hInv, ← LineBundleClass.pullback_mul, ih L, ih (L * H⁻¹)] at hcut
    rw [Function.iterate_succ_apply', lineBundleDifference]
    trans projectiveEulerClass K
      (LineBundleClass.pullback I.subschemeι (LineBundleClass.pullback i L))
    · rw [LineBundleClass.pullback_comp]
      exact projectiveEulerClass_over_congr K ho _
    · exact hcut

/-- The two further Euler differences defining the intersection of L and M with n
copies of the polarization. This expression has no choice of flag. -/
def weightedEulerIntersectionNumber (H L M : LineBundleClass A) (n : ℕ) : ℤ :=
  let E := (lineBundleDifference H)^[n] (projectiveEulerClass K)
  E 1 - E L⁻¹ - E M⁻¹ + E (L⁻¹ * M⁻¹)

/-- The weighted Euler intersection on the ambient projective scheme is the actual
surface intersection on any polarized Cartier flag of the indicated length. -/
theorem PolarizedCartierFlag.classIntersectionNumber_eq_weightedEuler
    {B : Scheme.{u}} {i : B ⟶ A} {n : ℕ}
    (flag : PolarizedCartierFlag H B i n) (hdim : topologicalKrullDim B ≤ 2)
    (L M : LineBundleClass A) :
    letI : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
    Chow.classIntersectionNumber K B (LineBundleClass.pullback i L)
      (LineBundleClass.pullback i M) = weightedEulerIntersectionNumber K H L M n := by
  let : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
  let : B.IsProjectiveOver K := flag.isProjectiveOver K
  have he (Q : LineBundleClass B) :
      projectiveEulerClass K Q = LineBundleClass.eulerCharBelow K Q 3 :=
    projectiveEulerClass_eq_cutoff K Q (fun F _ q hq ↦
      subsingleton_cohomology_of_projective_dim_le (K := K) 2 hdim F (q := q) hq)
  have hOne :
      projectiveEulerClass K (1 : LineBundleClass B) =
        ((lineBundleDifference H)^[n] (projectiveEulerClass K)) (1 : LineBundleClass A) := by
    simpa using flag.projectiveEulerClass_pullback K (1 : LineBundleClass A)
  simp only [Chow.classIntersectionNumber_eq, weightedEulerIntersectionNumber,
    ← he, ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul,
    flag.projectiveEulerClass_pullback K, hOne]

/-- Successful polarized Cartier flags ending in dimension at most two always give
the same integral intersection number. The schemes and flags may lie over any field. -/
theorem weightedIntersection_independent_of_flag {B D : Scheme.{u}}
    {i : B ⟶ A} {j : D ⟶ A} {n : ℕ}
    (fi : PolarizedCartierFlag H B i n) (fj : PolarizedCartierFlag H D j n)
    (hB : topologicalKrullDim B ≤ 2) (hD : topologicalKrullDim D ≤ 2)
    (L M : LineBundleClass A) :
    letI : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
    letI : D.Over (Spec (.of K)) := ⟨j ≫ A ↘ Spec (.of K)⟩
    Chow.classIntersectionNumber K B (LineBundleClass.pullback i L)
      (LineBundleClass.pullback i M) =
      Chow.classIntersectionNumber K D (LineBundleClass.pullback j L)
        (LineBundleClass.pullback j M) :=
  (fi.classIntersectionNumber_eq_weightedEuler K hB L M).trans
    (fj.classIntersectionNumber_eq_weightedEuler K hD L M).symm

/-- The weighted projection formula follows from a finite-flat map between any two smooth
surface sections normalized by the same polarization. The ambient morphism need not preserve
either section. -/
theorem weightedEulerIntersectionNumber_pullback_of_sectionMap
    {B D : Scheme.{u}} {i : B ⟶ A} {j : D ⟶ A} {n q : ℕ}
    (fi : PolarizedCartierFlag H B i n) (fj : PolarizedCartierFlag H D j n)
    [IsIntegral B] [IsIntegral D]
    [Smooth (i ≫ A ↘ Spec (.of K))] [Smooth (j ≫ A ↘ Spec (.of K))]
    (hB : topologicalKrullDim B ≤ 2) (hD : topologicalKrullDim D ≤ 2)
    (u : A ⟶ A) [u.IsOver (Spec (.of K))]
    (v : B ⟶ D) [IsFinite v] [Flat v]
    (hv : ∀ x, v.finrank x = q) (hcomm : i ≫ u = v ≫ j)
    (L M : LineBundleClass A) :
    weightedEulerIntersectionNumber K H (LineBundleClass.pullback u L)
      (LineBundleClass.pullback u M) n =
        (q : ℤ) * weightedEulerIntersectionNumber K H L M n := by
  let : B.Over (Spec (.of K)) := ⟨i ≫ A ↘ Spec (.of K)⟩
  let : D.Over (Spec (.of K)) := ⟨j ≫ A ↘ Spec (.of K)⟩
  let : B.IsProjectiveOver K := fi.isProjectiveOver K
  let : D.IsProjectiveOver K := fj.isProjectiveOver K
  have : v.IsOver (Spec (.of K)) := ⟨by
    change v ≫ j ≫ A ↘ Spec (.of K) = i ≫ A ↘ Spec (.of K)
    rw [← Category.assoc, ← hcomm, Category.assoc, comp_over]⟩
  have : Smooth (B ↘ Spec (.of K)) := inferInstanceAs (Smooth (i ≫ A ↘ Spec (.of K)))
  have : Smooth (D ↘ Spec (.of K)) := inferInstanceAs (Smooth (j ≫ A ↘ Spec (.of K)))
  rw [← fi.classIntersectionNumber_eq_weightedEuler K hB,
    ← fj.classIntersectionNumber_eq_weightedEuler K hD]
  simp only [LineBundleClass.pullback_comp, hcomm]
  simpa only [LineBundleClass.pullback_comp] using
    classIntersectionNumber_pullback_of_smooth (k := K) v hv hB hD
      (LineBundleClass.pullback j L) (LineBundleClass.pullback j M)

end Flags

end

end GonalityDensity

#print axioms GonalityDensity.projectiveEulerClass_cartier_cut

#print axioms GonalityDensity.PolarizedCartierFlag.projectiveEulerClass_pullback

#print axioms GonalityDensity.PolarizedCartierFlag.classIntersectionNumber_eq_weightedEuler
#print axioms GonalityDensity.weightedIntersection_independent_of_flag

#print axioms GonalityDensity.weightedEulerIntersectionNumber_pullback_of_sectionMap
