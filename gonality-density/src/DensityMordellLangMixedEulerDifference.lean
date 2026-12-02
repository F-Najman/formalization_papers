import DensityMordellLangProjectiveEulerPolynomial
import DensityMordellLangIntegralLeading
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct

/-!
# Mixed Euler differences of globally generated classes

The order-`d` Euler difference on a projective scheme of dimension at
most `d` is nonnegative when each difference direction is globally
generated. Each direction is cut by a regular section, until the
remaining scheme is finite over the ground field.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

section Algebra

variable {A B : Type*} [CommGroup A] [AddCommGroup B]

/-- The mixed forward difference of a function on a multiplicative commutative group. -/
def mixedDifference (f : A → B) : List A → A → B
  | [], x => f x
  | a :: l, x => mixedDifference f l (x * a) - mixedDifference f l x

theorem mixedDifference_head_comm (f : A → B) (a : A) (l : List A) (x : A) :
    mixedDifference f (a :: l) x = mixedDifference (fun y => f (y * a) - f y) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    simp only [mixedDifference]
    rw [← ih (x * b), ← ih x]
    simp only [mixedDifference]
    have hh : x * a * b = x * b * a := by ac_rfl
    rw [hh]
    abel

theorem mixedDifference_comp {C : Type*} [CommGroup C]
    (g : A →* C) (f : C → B) (l : List A) (x : A) :
    mixedDifference (fun y => f (g y)) l x = mixedDifference f (l.map g) (g x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [mixedDifference, List.map_cons, ih, map_mul]

theorem mixedDifference_translate (f : A → B) (l : List A) (a x : A) :
    mixedDifference (fun y => f (y * a)) l x = mixedDifference f l (x * a) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    simp only [mixedDifference, ih]
    rw [show x * b * a = x * a * b by ac_rfl]

/-- Splitting one difference direction into two factors gives the
sum of the two single-factor differences, with the second translated. -/
theorem mixedDifference_mul_direction (f : A → B) (l r : List A) (a b x : A) :
    mixedDifference f (l ++ (a * b) :: r) x =
      mixedDifference f (l ++ a :: r) x + mixedDifference f (l ++ b :: r) (x * a) := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append, mixedDifference, mul_assoc]
    rw [← mul_assoc]
    abel
  | cons c l ih =>
    simp only [List.cons_append, mixedDifference, ih]
    rw [show x * c * a = x * a * c by ac_rfl]
    abel

theorem mixedDifference_const_zero (l : List A) (x : A) :
    mixedDifference (fun _ => (0 : B)) l x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [mixedDifference, ih]

end Algebra

section Geometry

variable {k : Type u} [Field k] [Infinite k] {N : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))

/-- A Picard class that has a globally generated representative. -/
def globallyGeneratedClass {X : Scheme.{u}} (a : LineBundleClass X) : Prop :=
  ∃ L : InvertibleSheaf X, L.IsGloballyGenerated ∧ LineBundleClass.mk L = a

theorem globallyGeneratedClass_mul {X : Scheme.{u}} {a b : LineBundleClass X}
    (ha : globallyGeneratedClass a) (hb : globallyGeneratedClass b) :
    globallyGeneratedClass (a * b) := by
  obtain ⟨L, hL, rfl⟩ := ha
  obtain ⟨M, hM, rfl⟩ := hb
  exact ⟨L.tensorProduct M, hL.tensorProduct hM, LineBundleClass.mk_tensorProduct _ _⟩

theorem globallyGeneratedClass_pullback {X Y : Scheme.{u}} (i : Y ⟶ X) {a : LineBundleClass X}
    (ha : globallyGeneratedClass a) : globallyGeneratedClass (LineBundleClass.pullback i a) := by
  obtain ⟨L, hL, rfl⟩ := ha
  exact ⟨(InvertibleSheaf.pullback i).obj L, hL.pullback _, (LineBundleClass.pullback_mk _ _).symm⟩

/-- Truncated Euler characteristic at the fixed projective cutoff. -/
abbrev eulerAt {X : Scheme.{u}} [X.Over S] (a : LineBundleClass X) : ℤ :=
  LineBundleClass.eulerCharBelow k a (N + 1)

omit [Infinite k] in
theorem eulerAt_of_isEmpty {X : Scheme.{u}} [X.Over S] [IsEmpty X] (a : LineBundleClass X) :
    eulerAt (k := k) (N := N) a = 0 := by
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective a
  change LineBundleClass.eulerCharBelow k (LineBundleClass.mk M) (N + 1) = 0
  rw [LineBundleClass.eulerCharBelow_mk, eulerCharBelow_def, Finset.sum_eq_zero]
  intro i _
  have := subsingleton_cohomology_of_isEmpty M.obj i
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

omit [Infinite k] in
theorem eulerAt_nonneg_of_dim_zero {X : Scheme.{u}} [X.Over S]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S]
    (hDim : topologicalKrullDim X ≤ 0) (a : LineBundleClass X) :
    0 ≤ eulerAt (k := k) (N := N) a := by
  have : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e
  let f := X ↘ S
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyArtinian X := .of_topologicalKrullDim_le_zero hDim
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsArtinianScheme X := ⟨⟩
  have : LocallyQuasiFinite f :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ => Set.toFinite _
  have : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective a
  have hZero (i : ℕ) (h : i ≠ 0) : Module.finrank k (Cohomology M.obj i) = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact Module.finrank_zero_of_subsingleton
  change 0 ≤ LineBundleClass.eulerCharBelow k (LineBundleClass.mk M) (N + 1)
  rw [LineBundleClass.eulerCharBelow_mk, eulerCharBelow_def,
    Finset.sum_eq_single 0 (fun i _ hi => by rw [hZero i hi, Nat.cast_zero, mul_zero])]
  · simp
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Each globally generated direction is one regular Cartier cut.
After as many cuts as the dimension bound, the Euler difference is nonnegative. -/
theorem mixedEulerDifference_nonneg (d : ℕ) :
    ∀ {X : Scheme.{u}} [X.Over S] (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S],
      topologicalKrullDim X ≤ (d : WithBot ℕ∞) →
      ∀ (l : List (LineBundleClass X)), l.length = d →
        (∀ b ∈ l, globallyGeneratedClass b) → ∀ a : LineBundleClass X,
        0 ≤ mixedDifference (eulerAt (k := k) (N := N)) l a := by
  classical
  induction d with
  | zero =>
    intro X _ e _ _ hDim l hLen _ a
    have hNil := List.eq_nil_of_length_eq_zero hLen
    subst l
    exact eulerAt_nonneg_of_dim_zero e (by simpa using hDim) a
  | succ d ih =>
    intro X _ e _ _ hDim l hLen hGen a
    rcases l with _ | ⟨b, l⟩
    · simp at hLen
    by_cases hX : Nonempty X
    · have : Nonempty X := hX
      have : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e
      have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
      obtain ⟨M, hM, rfl⟩ := hGen b (List.mem_cons_self)
      obtain ⟨I, hI, hClass⟩ := exists_cartierIdeal_of_globallyGenerated (k := k) M hM
      let p := LineBundleClass.pullbackHom I.subschemeι
      have hTop : topologicalKrullDim X ≠ ⊤ :=
        ne_top_of_le_ne_top (fun h => ENat.natCast_ne_top _ (WithBot.coe_injective h)) hDim
      have hSmall := (topologicalKrullDim_cartier_lt I hI hTop).trans_le hDim
      have hY : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) :=
        (ENat.WithBot.lt_add_one_iff (m := d)).mp (by simpa [Nat.cast_succ] using hSmall)
      have hEval (x : LineBundleClass X) :
          eulerAt (k := k) (N := N) (x * LineBundleClass.mk M) - eulerAt (k := k) (N := N) x =
            eulerAt (k := k) (N := N) (p x * p (LineBundleClass.mk M)) := by
        have hh := lineBundleEulerDifference_of_cartier e I hI (x * LineBundleClass.mk M)
        rw [hClass, mul_assoc, mul_inv_cancel, mul_one] at hh
        rw [← map_mul]
        exact hh
      rw [mixedDifference_head_comm]
      simp_rw [hEval]
      rw [mixedDifference_comp p (fun y => eulerAt (k := k) (N := N)
        (y * p (LineBundleClass.mk M))) l a, mixedDifference_translate]
      apply ih (I.subschemeι ≫ e) hY (l.map p) (by simpa using hLen)
      intro c hc
      have hMem : ∃ b ∈ l, p b = c := List.mem_map.mp hc
      obtain ⟨b, hb, hbc⟩ := hMem
      rw [← hbc]
      exact globallyGeneratedClass_pullback I.subschemeι (hGen b (List.mem_cons_of_mem _ hb))
    · have : IsEmpty X := not_nonempty_iff.mp hX
      have hEmpty : (eulerAt (k := k) (N := N) : LineBundleClass X → ℤ) = fun _ => 0 :=
        funext (eulerAt_of_isEmpty (k := k) (N := N))
      rw [hEmpty, mixedDifference_const_zero]

end Geometry

end
end GonalityDensity

#print axioms GonalityDensity.mixedEulerDifference_nonneg
