import DensityMordellLangNumericalPolynomial
import DensityMordellLangCartierEuler
import DensityMordellLangRegularSections
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

/-!
# Euler polynomials of globally generated line bundles

On an actual projective scheme, iterating regular Cartier cuts shows
that the Euler characteristic of any product of integer tensor powers
of globally generated line bundles is a polynomial of bounded degree.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

private theorem eq_of_update_succ {r : ℕ} (f : (Fin r → ℤ) → ℚ)
    (h : ∀ i a, f (Function.update a i (a i + 1)) = f a) (a b : Fin r → ℤ) : f a = f b := by
  classical
  have hUpdate (n : Fin r → ℤ) (i : Fin r) (t : ℤ) :
      f (Function.update n i t) = f n := by
    let g (x : ℤ) := f (Function.update n i x)
    have hP (x : ℤ) : g (x + 1) = g x := by
      simpa only [g, Function.update_self, Function.update_idem] using h i (Function.update n i x)
    have h₀ (x : ℤ) : g x = g 0 := by
      induction x using Int.induction_on with
      | zero => rfl
      | succ k ih => exact (hP (k : ℤ)).trans ih
      | pred k ih =>
        have eq : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
        exact ((congrArg g eq).symm.trans (hP (-(k : ℤ) - 1))).symm.trans ih
    have ha : g (n i) = f n := by simp [g]
    exact (h₀ t).trans ((h₀ (n i)).symm.trans ha)
  have hFin (s : Finset (Fin r)) : ∀ (a b : Fin r → ℤ),
      (∀ j ∉ s, a j = b j) → f a = f b := by
    induction s using Finset.induction_on with
    | empty =>
      intro a b h
      exact congrArg f (funext fun j => h j (by simp))
    | insert i s hi ih =>
      intro a b h
      let n := Function.update a i (b i)
      have hn : f n = f a := hUpdate a i (b i)
      refine hn.symm.trans (ih n b (fun j hj => ?_))
      by_cases hji : j = i
      · subst j
        exact Function.update_self _ _ _
      · rw [show n j = a j from Function.update_of_ne hji _ _]
        exact h j (by simp [hji, hj])
  exact hFin Finset.univ a b (fun j hj => (hj (Finset.mem_univ j)).elim)

private theorem prod_zpow_update {A : Type*} [CommGroup A] {r : ℕ}
    (L : Fin r → A) (n : Fin r → ℤ) (i : Fin r) :
    (∏ j, L j ^ (Function.update n i (n i + 1) j)) = (∏ j, L j ^ n j) * L i := by
  classical
  have hProd (j : Fin r) :
      L j ^ (Function.update n i (n i + 1) j) =
        Function.update (fun j => L j ^ n j) i (L i ^ (n i + 1)) j := by
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  simp_rw [hProd]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), zpow_add, zpow_one,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ac_rfl

section Projective

variable {k : Type u} [Field k] [Infinite k] {N r : ℕ}

local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))
local notation "B" => Spec (CommRingCat.of k)

/-- The Euler characteristic of the product of integer tensor powers
of the given line bundles, truncated at the projective cutoff. -/
def eulerTwists {X : Scheme.{u}} [X.Over B]
    (L : Fin r → InvertibleSheaf X) (n : Fin r → ℤ) : ℚ :=
  (LineBundleClass.eulerCharBelow k (∏ i, LineBundleClass.mk (L i) ^ n i) (N + 1) : ℤ)

omit [Infinite k] in
private theorem eulerTwists_empty {X : Scheme.{u}} [X.Over B] [IsEmpty X]
    (L : Fin r → InvertibleSheaf X) (n : Fin r → ℤ) :
    eulerTwists (k := k) (N := N) L n = 0 := by
  obtain ⟨L', hL'⟩ := LineBundleClass.mk_surjective (∏ i, LineBundleClass.mk (L i) ^ n i)
  unfold eulerTwists
  rw [← hL', LineBundleClass.eulerCharBelow_mk, eulerCharBelow_def, Finset.sum_eq_zero]
  · norm_num
  · intro q _
    have h := subsingleton_cohomology_of_isEmpty L'.obj q
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

set_option backward.isDefEq.respectTransparency false in
omit [Infinite k] in
private theorem eulerTwists_update_of_cartier {X : Scheme.{u}} [X.Over B]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver B] (L : Fin r → InvertibleSheaf X)
    (i : Fin r) (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (h : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk (L i))⁻¹)
    (n : Fin r → ℤ) :
    eulerTwists (k := k) (N := N) L (Function.update n i (n i + 1)) -
      eulerTwists (k := k) (N := N) L n =
    eulerTwists (k := k) (N := N) (fun j => (InvertibleSheaf.pullback I.subschemeι).obj (L j))
      (Function.update n i (n i + 1)) := by
  let a := ∏ j, LineBundleClass.mk (L j) ^ (Function.update n i (n i + 1) j)
  have hMain := lineBundleEulerDifference_of_cartier e I hI a
  have hTwist : a * LineBundleClass.mk hI.toInvertibleSheaf =
      ∏ j, LineBundleClass.mk (L j) ^ n j := by
    rw [h, show a = _ from prod_zpow_update (fun j => LineBundleClass.mk (L j)) n i,
      mul_assoc, mul_inv_cancel, mul_one]
  rw [hTwist] at hMain
  have hPull : LineBundleClass.pullback I.subschemeι a =
      ∏ j, LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj (L j)) ^
        (Function.update n i (n i + 1) j) := by
    change (LineBundleClass.pullbackHom I.subschemeι) (∏ j, _) = _
    simp only [map_prod, map_zpow, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
  rw [hPull] at hMain
  unfold eulerTwists
  exact_mod_cast hMain

private theorem zero_le_topologicalKrullDim_of_nonempty (X : Scheme.{u}) [Nonempty X] :
    0 ≤ topologicalKrullDim X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Order.krullDim_nonneg_iff.mpr
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩

private theorem dim_ne_top_of_dim_le {X : Scheme.{u}} {d : ℕ}
    (hDim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) : topologicalKrullDim X ≠ ⊤ :=
  ne_top_of_le_ne_top (fun h => ENat.natCast_ne_top d (WithBot.coe_injective h)) hDim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The Euler characteristic of twists by a finite family of globally
generated line bundles is a polynomial of total degree at most the
dimension bound on the actual projective scheme. -/
theorem exists_eulerPolynomial_globallyGenerated (d : ℕ) :
    ∀ {X : Scheme.{u}} [X.Over B] (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver B],
      topologicalKrullDim X ≤ (d : WithBot ℕ∞) →
      ∀ (L : Fin r → InvertibleSheaf X), (∀ j, (L j).IsGloballyGenerated) →
        ∃ Q : MvPolynomial (Fin r) ℚ, Q.totalDegree ≤ d ∧
          ∀ n : Fin r → ℤ,
            MvPolynomial.eval (fun j => (n j : ℚ)) Q = eulerTwists (k := k) (N := N) L n := by
  classical
  induction d with
  | zero =>
    intro X hX base _ _ hDim L hL
    let f := eulerTwists (k := k) (N := N) L
    by_cases hEmpty : Nonempty X
    · let := hEmpty
      have hProj : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k base
      have hNoeth : IsNoetherian X := isNoetherian_of_finiteType (X ↘ B)
      have hDiff (i : Fin r) (n : Fin r → ℤ) :
          f (Function.update n i (n i + 1)) = f n := by
        obtain ⟨I, hI, h⟩ := exists_cartierIdeal_of_globallyGenerated (k := k) (L i) (hL i)
        have hIlt : topologicalKrullDim I.subscheme < 0 :=
          (topologicalKrullDim_cartier_lt I hI (dim_ne_top_of_dim_le hDim)).trans_le hDim
        have hVac : IsEmpty I.subscheme :=
          not_nonempty_iff.mp (fun hn => not_lt_of_ge (zero_le_topologicalKrullDim_of_nonempty I.subscheme) hIlt)
        let := hVac
        apply sub_eq_zero.mp
        exact (eulerTwists_update_of_cartier base L i I hI h n).trans (eulerTwists_empty _ _)
      exact ⟨MvPolynomial.C (f 0), by simp, fun n => by
        rw [MvPolynomial.eval_C]; exact eq_of_update_succ f hDiff 0 n⟩
    · let : IsEmpty X := not_nonempty_iff.mp hEmpty
      exact ⟨0, by simp, fun n => by rw [map_zero, eulerTwists_empty]⟩
  | succ d ih =>
    intro X hX base _ _ hDim L hL
    by_cases hEmpty : Nonempty X
    · let := hEmpty
      have hProj : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k base
      have hNoeth : IsNoetherian X := isNoetherian_of_finiteType (X ↘ B)
      have hTop : topologicalKrullDim X ≠ ⊤ := dim_ne_top_of_dim_le hDim
      have hDiff (i : Fin r) : ∃ Q : MvPolynomial (Fin r) ℚ, Q.totalDegree ≤ d ∧
          ∀ n : Fin r → ℤ, MvPolynomial.eval (fun j => (n j : ℚ)) Q =
            eulerTwists (k := k) (N := N) L (Function.update n i (n i + 1)) -
              eulerTwists (k := k) (N := N) L n := by
        obtain ⟨I, hI, h⟩ := exists_cartierIdeal_of_globallyGenerated (k := k) (L i) (hL i)
        have hIlt := (topologicalKrullDim_cartier_lt I hI hTop).trans_le hDim
        have hIdim : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) :=
          (ENat.WithBot.lt_add_one_iff (m := d)).mp (by simpa [Nat.cast_succ] using hIlt)
        let M := fun j => (InvertibleSheaf.pullback I.subschemeι).obj (L j)
        obtain ⟨Q, hQ, hEval⟩ := ih (I.subschemeι ≫ base) hIdim M (fun j => (hL j).pullback _)
        let shift : MvPolynomial (Fin r) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
          MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.X i + 1))
        have hShift : (shift Q).totalDegree ≤ Q.totalDegree := by
          have h (j : Fin r) :
              (Function.update MvPolynomial.X i
                ((MvPolynomial.X i : MvPolynomial (Fin r) ℚ) + 1) j).totalDegree ≤ 1 := by
            by_cases hji : j = i
            · subst j
              simpa using MvPolynomial.totalDegree_add (MvPolynomial.X i : MvPolynomial (Fin r) ℚ) 1
            · simp [Function.update_of_ne hji]
          simpa only [shift, mul_one] using
            (MvPolynomial.totalDegree_aeval_le (D := 1) Q (fun j _ => h j))
        refine ⟨shift Q, hShift.trans hQ, fun n => ?_⟩
        rw [eulerTwists_update_of_cartier base L i I hI h n]
        change _ = eulerTwists (k := k) (N := N) M (Function.update n i (n i + 1))
        rw [← hEval (Function.update n i (n i + 1))]
        have hEvalShift : (MvPolynomial.eval (fun j => (n j : ℚ))).comp shift.toRingHom =
            MvPolynomial.eval (fun j => ((Function.update n i (n i + 1) j : ℤ) : ℚ)) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp [shift]
          · intro j
            by_cases hji : j = i
            · subst j
              simp [shift, Int.cast_add]
            · simp [shift, Function.update_of_ne hji]
        exact DFunLike.congr_fun hEvalShift Q
      choose Q hQ hEval using hDiff
      exact MvPolynomial.exists_totalDegree_le_of_forall_fwdDiff d _ Q hQ hEval
    · let : IsEmpty X := not_nonempty_iff.mp hEmpty
      exact ⟨0, by simp, fun n => by rw [map_zero, eulerTwists_empty]⟩

end Projective
end
end GonalityDensity

#print axioms GonalityDensity.exists_eulerPolynomial_globallyGenerated
