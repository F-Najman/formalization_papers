import DensityMordellLangProjectiveHilbert

/-!
# Serre vanishing for a line with a projective power

The Euler cut-off does not depend on the embedding. A line bundle with
some positive power a projective twisting line has eventual Serre
vanishing by considering its finitely many remainder twists.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

private theorem eulerCharBelow_eq_of_le_of_vanishing {n m : ℕ} (h : n ≤ m)
    (L : InvertibleSheaf X) (hV : ∀ q ≥ n, Subsingleton (Cohomology L.obj q)) :
    eulerCharBelow k X L.obj n = eulerCharBelow k X L.obj m := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ q hq ih =>
    have hFin := hV q hq
    rw [eulerCharBelow_succ, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero]
    exact ih

local notation "P[" N "]" => Proj (homogeneousSubmodule k (Fin ((N : ℕ) + 1) → k))

/-- Projective embeddings give the same truncated Euler characteristic
for every invertible sheaf. -/
theorem lineBundleEulerCharBelow_eq_projective (N M : ℕ)
    (e : X ⟶ P[N]) [IsClosedImmersion e] (f : X ⟶ P[M]) [IsClosedImmersion f]
    (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a (N + 1) = LineBundleClass.eulerCharBelow k a (M + 1) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  simp only [LineBundleClass.eulerCharBelow_mk]
  have hV (T : ℕ) (g : X ⟶ P[T]) [IsClosedImmersion g] (q : ℕ) (hq : T + 1 ≤ q) :
      Subsingleton (Cohomology L.obj q) :=
    g.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
      (Pi.basisFun k (Fin (T + 1))) (Module.Basis.span_eq _) L.obj q (by simpa using hq)
  rcases le_total (N + 1) (M + 1) with hNM | hMN
  · exact eulerCharBelow_eq_of_le_of_vanishing hNM L (hV N e)
  · exact (eulerCharBelow_eq_of_le_of_vanishing hMN L (hV M f)).symm

/-- A positive power of the given line is the twisting class of an
actual closed embedding. -/
def HasProjectivePower (a : LineBundleClass X) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ (N : ℕ) (e : X ⟶ P[N]), IsClosedImmersion e ∧
    a ^ r = LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))

omit [X.Over (Spec (.of k))] in
theorem HasProjectivePower.pullback_of_closedImmersion {a : LineBundleClass X}
    (hA : HasProjectivePower (k := k) a) {Y : Scheme.{u}} (g : Y ⟶ X) [IsClosedImmersion g] :
    HasProjectivePower (k := k) (LineBundleClass.pullback g a) := by
  obtain ⟨r, hr, N, e, he, h⟩ := hA
  refine ⟨r, hr, N, g ≫ e, inferInstance, ?_⟩
  have hPow := (LineBundleClass.pullbackHom g).map_pow a r
  change LineBundleClass.pullback g (a ^ r) = LineBundleClass.pullback g a ^ r at hPow
  rw [← hPow, h, LineBundleClass.pullback_comp]

/-- Serre vanishing with a fixed projective Euler cutoff, given an
embedding realizing a positive power of the twisting line. -/
theorem exists_lineBundleSectionFinrank_eq_eulerCharBelow_of_projectivePower
    {a : LineBundleClass X} (hA : HasProjectivePower (k := k) a)
    (N : ℕ) (e : X ⟶ P[N]) [IsClosedImmersion e] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (lineBundleSectionFinrank k (a ^ n) : ℤ) =
      LineBundleClass.eulerCharBelow k (a ^ n) (N + 1) := by
  classical
  obtain ⟨r, hr, M, f, hf, hClass⟩ := hA
  have hTwist (s : Fin r) : ∃ C : InvertibleSheaf X, LineBundleClass.mk C = a ^ s.val :=
    LineBundleClass.mk_surjective _
  choose C hC using hTwist
  have hSerre (s : Fin r) : ∃ z : ℤ, ∀ m ≥ z,
      (lineBundleSectionFinrank k (a ^ s.val * (a ^ r) ^ m) : ℤ) =
        LineBundleClass.eulerCharBelow k (a ^ s.val * (a ^ r) ^ m) (N + 1) := by
    obtain ⟨z, hz⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_projective_twist f (C s)
    refine ⟨z, fun m hm => ?_⟩
    rw [lineBundleEulerCharBelow_eq_projective N M e f, ← hC, hClass]
    exact hz m hm
  choose z hz using hSerre
  let T := ∑ s : Fin r, (z s).toNat
  refine ⟨T * r, fun n hn => ?_⟩
  let s : Fin r := ⟨n % r, Nat.mod_lt _ hr⟩
  have hS : (z s).toNat ≤ T :=
    Finset.single_le_sum (f := fun i : Fin r => (z i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have hQ : T ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr hn
  have hzQ : z s ≤ (n / r : ℕ) := by
    have hInt : ((z s).toNat : ℤ) ≤ (n / r : ℕ) := by exact_mod_cast hS.trans hQ
    have hNonnegative : z s ≤ ((z s).toNat : ℤ) := by omega
    exact hNonnegative.trans hInt
  have hPow : a ^ s.val * (a ^ r) ^ ((n / r : ℕ) : ℤ) = a ^ n := by
    rw [zpow_natCast, ← pow_mul, ← pow_add]
    change a ^ (n % r + r * (n / r)) = a ^ n
    rw [Nat.mod_add_div]
  simpa only [hPow] using hz s (n / r : ℕ) hzQ

end
end GonalityDensity

#print axioms GonalityDensity.lineBundleEulerCharBelow_eq_projective
#print axioms GonalityDensity.HasProjectivePower.pullback_of_closedImmersion
#print axioms GonalityDensity.exists_lineBundleSectionFinrank_eq_eulerCharBelow_of_projectivePower
