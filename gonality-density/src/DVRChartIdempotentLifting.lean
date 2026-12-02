import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Lifting compatible idempotent classes on two affine charts

A finite obstruction module for the difference of restrictions has bounded power
torsion. Idempotents lift uniquely to higher nilpotent quotients, so a compatible
pair of idempotents on the first quotient can be lifted to a compatible pair of
sections of the two original charts.
-/

open LinearMap Submodule

namespace NajmanSupersingular.YOneModel

universe u

private theorem exists_power_killing_power_torsion
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (π : R) : ∃ n : ℕ, ∀ m : ℕ, ∀ x : M, π ^ m • x = 0 → π ^ n • x = 0 := by
  let f : Module.End R M := π • 1
  have hpow (m : ℕ) : f ^ m = π ^ m • (1 : Module.End R M) := by
    simpa only [f, one_pow] using smul_pow π (1 : Module.End R M) m
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f.iterateKer
  refine ⟨n, fun m x hx ↦ ?_⟩
  have hx' : x ∈ LinearMap.ker (f ^ m) := by
    rw [hpow]
    exact hx
  have hker : LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ n) := by
    rcases le_total m n with h | h
    · exact f.iterateKer.monotone h
    · exact (hn m h).ge
  simpa only [hpow, LinearMap.mem_ker, LinearMap.smul_apply, one_apply_eq_self] using hker hx'

private theorem quotient_factor_pow_ker_isNilpotent {A : Type*} [CommRing A] (I : Ideal A)
    (n : ℕ) (h : I ^ n ≤ I ^ 1) :
    ∀ z ∈ RingHom.ker (Ideal.Quotient.factor h), IsNilpotent z := by
  intro z hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx' : x ∈ I ^ 1 := (Ideal.Quotient.eq_zero_iff_mem).mp (RingHom.mem_ker.mp hz)
  have hx : x ∈ I := by simpa only [pow_one] using hx'
  refine ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hx n

private theorem map_principal_le_comap {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (r : A →ₐ[R] B) (π : R) (n : ℕ) :
    (Ideal.span {algebraMap R A π}) ^ n ≤
      ((Ideal.span {algebraMap R B π}) ^ n).comap r.toRingHom := by
  apply (Ideal.map_le_iff_le_comap).mp
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  change Ideal.span {r (algebraMap R A π)} ^ n ≤ _
  rw [r.commutes]

/-- The difference of the two restrictions on the overlap of two affine charts. -/
def chartRestrictionDifference {R A B C : Type*}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (r : A →ₐ[R] C) (s : B →ₐ[R] C) :
    (A × B) →ₗ[R] C :=
  r.toLinearMap.comp (LinearMap.fst R A B) - s.toLinearMap.comp (LinearMap.snd R A B)

variable {R A B C : Type u}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]


/-- The principal ideal of a coefficient scalar in a chart. -/
def chartPrincipal {T : Type u} [CommRing T] [Algebra R T] (π : R) : Ideal T :=
  Ideal.span {algebraMap R T π}

/-- The chart restriction map modulo a power of the scalar ideal. -/
def chartRestrictionQuotient (π : R) (n : ℕ) (r : A →ₐ[R] C) :
    A ⧸ chartPrincipal π ^ n →+* C ⧸ chartPrincipal π ^ n :=
  Ideal.quotientMap _ r.toRingHom (map_principal_le_comap r π n)

/-- Compatible idempotents modulo the chosen scalar are restrictions of a matching pair of
actual sections whenever the obstruction cokernel of the two chart maps is Noetherian. -/
theorem exists_chart_pair_lift_of_idempotent (r : A →ₐ[R] C) (s : B →ₐ[R] C)
    [IsNoetherian R (C ⧸ LinearMap.range (chartRestrictionDifference r s))]
    (π : R)
    (a₀ : A ⧸ (chartPrincipal π : Ideal A) ^ 1) (b₀ : B ⧸ (chartPrincipal π : Ideal B) ^ 1)
    (ha₀ : IsIdempotentElem a₀) (hb₀ : IsIdempotentElem b₀)
    (h₀ : chartRestrictionQuotient π 1 r a₀ = chartRestrictionQuotient π 1 s b₀) :
    ∃ (a : A) (b : B), r a = s b ∧
      Ideal.Quotient.mk ((chartPrincipal π : Ideal A) ^ 1) a = a₀ ∧
      Ideal.Quotient.mk ((chartPrincipal π : Ideal B) ^ 1) b = b₀ := by
  let d := chartRestrictionDifference r s
  let W := C ⧸ LinearMap.range d
  let u : C →ₗ[R] W := Submodule.mkQ _
  obtain ⟨k, hk⟩ := exists_power_killing_power_torsion (M := W) π
  let n := k + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
  let IA : Ideal A := chartPrincipal π
  let IB : Ideal B := chartPrincipal π
  let IC : Ideal C := chartPrincipal π
  let red (T : Type u) [CommRing T] [Algebra R T] :
      T ⧸ chartPrincipal π ^ n →+* T ⧸ chartPrincipal π ^ 1 :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hn)
  have red_nil (T : Type u) [CommRing T] [Algebra R T] :
      ∀ z ∈ RingHom.ker (red T), IsNilpotent z := by
    exact quotient_factor_pow_ker_isNilpotent _ n (Ideal.pow_le_pow_right hn)
  obtain ⟨an, ⟨han, han₁⟩, -⟩ := existsUnique_isIdempotentElem_eq_of_ker_isNilpotent (red A)
    (red_nil A) a₀ (show a₀ ∈ (red A).range from
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hn) a₀) ha₀
  obtain ⟨bn, ⟨hbn, hbn₁⟩, -⟩ := existsUnique_isIdempotentElem_eq_of_ker_isNilpotent (red B)
    (red_nil B) b₀ (show b₀ ∈ (red B).range from
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hn) b₀) hb₀
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := IA ^ n)) an
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := IB ^ n)) bn
  let rr := chartRestrictionQuotient π n r
  let ss := chartRestrictionQuotient π n s
  have hcompat : rr (Ideal.Quotient.mk (IA ^ n) a) =
      ss (Ideal.Quotient.mk (IB ^ n) b) := by
    apply eq_of_isNilpotent_sub_of_isIdempotentElem (han.map rr) (hbn.map ss)
    apply red_nil C
    apply RingHom.mem_ker.mpr
    rw [map_sub, sub_eq_zero]
    exact (congrArg (chartRestrictionQuotient π 1 r) han₁).trans
      (h₀.trans (congrArg (chartRestrictionQuotient π 1 s) hbn₁).symm)
  have hmem : r a - s b ∈ IC ^ n := Ideal.Quotient.eq.mp hcompat
  have hdvd : algebraMap R C (π ^ n) ∣ r a - s b := by
    simpa only [IC, chartPrincipal, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_pow] using hmem
  obtain ⟨w, hw⟩ := hdvd
  have hδ : d (a, b) = π ^ n • w := by
    simpa only [d, chartRestrictionDifference, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, AlgHom.toLinearMap_apply, Algebra.smul_def] using hw
  have hQ : π ^ n • u w = 0 := by
    rw [← map_smul, ← hδ]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨(a, b), rfl⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (show u (π ^ k • w) = 0 by rw [map_smul]; exact hk n (u w) hQ)
  let a' := a - π • x
  let b' := b - π • y
  have hcancel : d (a', b') = 0 := by
    change d ((a, b) - π • (x, y)) = 0
    rw [map_sub, map_smul, hδ, hxy]
    change π ^ (k + 1) • w - π • π ^ k • w = 0
    rw [pow_succ', mul_smul, sub_self]
  have hm (T : Type u) [CommRing T] [Algebra R T] (z : T) :
      Ideal.Quotient.mk ((chartPrincipal π : Ideal T) ^ 1) (π • z) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Algebra.smul_def, chartPrincipal,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  refine ⟨a', b', sub_eq_zero.mp hcancel, ?_, ?_⟩
  · change Ideal.Quotient.mk _ (a - π • x) = a₀
    rw [map_sub, hm, sub_zero]
    exact han₁
  · change Ideal.Quotient.mk _ (b - π • y) = b₀
    rw [map_sub, hm, sub_zero]
    exact hbn₁

#print axioms exists_chart_pair_lift_of_idempotent

end NajmanSupersingular.YOneModel
