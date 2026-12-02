import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.MinimalGenerators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Unramified.LocalRing
import DensityMordellLangDVRFibreCharpoly
import TauCeti.LinearAlgebra.End.Aeval

/-! # A simple characteristic root at a separated reduced rational branch -/

namespace GonalityDensity

open Polynomial
open scoped TensorProduct

/-- A separator in a finite fibre has a simple characteristic root at a rational
point whose local fibre ring is reduced. The hypothesis on localization is the
vanishing of the maximal ideal there. Other local factors may be nonreduced. -/
theorem fibre_charpoly_simple_root {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Module.Finite k A] (χ : A →ₐ[k] k) (p : Ideal A) [p.IsPrime]
    (hp : p = RingHom.ker χ.toRingHom)
    (hred : ∀ a ∈ p, algebraMap A (Localization.AtPrime p) a = 0)
    (z : A) (hsep : ∀ q : Ideal A, q.IsMaximal → q ≠ p →
      z - algebraMap k A (χ z) ∉ q) :
    (Algebra.lmul k A z).charpoly.rootMultiplicity (χ z) = 1 := by
  let δ := z - algebraMap k A (χ z)
  let V := (Algebra.lmul k A z).maxGenEigenspace (χ z)
  have hχp (a : A) : a ∈ p ↔ χ a = 0 := by rw [hp]; rfl
  have hδ : δ ∈ p := by
    apply (hχp _).2
    simp [δ]
  have hmap : Algebra.lmul k A z - χ z • 1 = Algebra.lmul k A δ := by
    ext x
    simp [δ, Algebra.smul_def]
  have hV (x : A) : x ∈ V ↔ ∃ n : ℕ, δ ^ n * x = 0 := by
    rw [Module.End.mem_maxGenEigenspace, hmap]
    simp only [← map_pow]
    rfl
  let g : V →ₗ[k] k := χ.toLinearMap.comp V.subtype
  have hg (x : V) (hx : g x = 0) : x = 0 := by
    obtain ⟨n, hn⟩ := (hV x).mp x.property
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl
      (Localization.AtPrime p) (x : A)).mp (hred x ((hχp x).2 hx))
    have htop : Ideal.span ({(s : A), δ ^ n} : Set A) = ⊤ := by
      by_contra ht
      obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ ht
      have hsq : (s : A) ∈ q := hle (Ideal.subset_span (by simp))
      have hdq : δ ^ n ∈ q := hle (Ideal.subset_span (by simp))
      have hne : q ≠ p := fun h => s.property (h ▸ hsq)
      exact hsep q hq hne (hq.isPrime.mem_of_pow_mem n hdq)
    have h1 : (1 : A) ∈ Ideal.span ({(s : A), δ ^ n} : Set A) := by simp [htop]
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h1
    apply Subtype.ext
    change (x : A) = 0
    calc
      (x : A) = (a * (s : A) + b * δ ^ n) * x := by rw [hab, one_mul]
      _ = 0 := by rw [add_mul, mul_assoc a, mul_assoc b, hs, hn]; simp
  have hsurj : Function.Surjective g := by
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl
      (Localization.AtPrime p) δ).mp (hred δ hδ)
    have hsχ : χ (s : A) ≠ 0 := fun h => s.property ((hχp _).2 h)
    have hsV : (s : A) ∈ V := (hV _).2 ⟨1, by simpa [mul_comm] using hs⟩
    intro t
    refine ⟨(t / χ (s : A)) • (⟨s, hsV⟩ : V), ?_⟩
    rw [map_smul]
    change (t / χ (s : A)) * χ (s : A) = t
    exact div_mul_cancel₀ _ hsχ
  have he := LinearEquiv.ofBijective g ⟨(LinearMap.ker_eq_bot.1 <|
    LinearMap.ker_eq_bot'.2 hg), hsurj⟩
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  exact he.finrank_eq.trans (Module.finrank_self k)

/-- A separated rational point at which the fibre is formally unramified is
a simple root of the multiplication characteristic polynomial. -/
theorem fibre_charpoly_simple_root_derivative {k A : Type*}
    [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
    (χ : A →ₐ[k] k) (p : Ideal A) [p.IsPrime]
    (hp : p = RingHom.ker χ.toRingHom)
    [Algebra.FormallyUnramified k (Localization.AtPrime p)] (z : A)
    (hsep : ∀ q : Ideal A, q.IsMaximal → q ≠ p →
      z - algebraMap k A (χ z) ∉ q) :
    let P := (Algebra.lmul k A z).charpoly
    P.eval (χ z) = 0 ∧ P.derivative.eval (χ z) ≠ 0 := by
  have hred (a : A) (ha : a ∈ p) :
      algebraMap A (Localization.AtPrime p) a = 0 := by
    have hm := Algebra.FormallyUnramified.map_maximalIdeal
      (R := k) (S := Localization.AtPrime p)
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot] at hm
    have hmem : algebraMap A (Localization.AtPrime p) a ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ ha
    rwa [← hm, Ideal.mem_bot] at hmem
  let μ := χ z
  let P := (Algebra.lmul k (A) z).charpoly
  have hm : P.rootMultiplicity μ = 1 :=
    fibre_charpoly_simple_root χ p hp hred _ hsep
  have hP : P ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hz : P.eval μ = 0 := (rootMultiplicity_pos hP).1 (by rw [hm]; exact Nat.zero_lt_one)
  have he := eval_iterate_derivative_rootMultiplicity (p := P) (t := μ)
  have hn := eval_divByMonic_pow_rootMultiplicity_ne_zero μ hP
  rw [hm] at he hn
  change P.eval μ = 0 ∧ P.derivative.eval μ ≠ 0
  have hd : P.derivative.eval μ = (P /ₘ (X - C μ) ^ 1).eval μ := by
    simpa only [Function.iterate_one, Nat.factorial_one, one_nsmul] using he
  exact ⟨hz, hd.symm ▸ hn⟩

/-- The selected root and its derivative can be tested after any free base change. -/
theorem fibre_charpoly_simple_root_specialization {R k A : Type*}
    [CommRing R] [Field k] [CommRing A] [Algebra R k] [Algebra R A]
    [Module.Free R A] [Module.Finite R A]
    (χ : (k ⊗[R] A) →ₐ[k] k) (p : Ideal (k ⊗[R] A)) [p.IsPrime]
    (hp : p = RingHom.ker χ.toRingHom)
    [Algebra.FormallyUnramified k (Localization.AtPrime p)] (z : A)
    (hsep : ∀ q : Ideal (k ⊗[R] A), q.IsMaximal → q ≠ p →
      (1 ⊗ₜ[R] z) - algebraMap k (k ⊗[R] A) (χ (1 ⊗ₜ[R] z)) ∉ q) :
    let P := (Algebra.lmul R A z).charpoly.map (algebraMap R k)
    P.eval (χ (1 ⊗ₜ[R] z)) = 0 ∧ P.derivative.eval (χ (1 ⊗ₜ[R] z)) ≠ 0 := by
  dsimp only
  rw [← fibre_charpoly_baseChange k z]
  exact fibre_charpoly_simple_root_derivative χ p hp _ hsep

/-- A multiplication lift on a free presentation gives a monic annihilator
even when the algebra itself is nonflat. If the cover is a basis on a fibre,
the characteristic polynomial specializes to the exact fibre characteristic polynomial. -/
theorem fibre_charpoly_of_free_cover {R k A F : Type*} [CommRing R] [Field k]
    [CommRing A] [Algebra R k] [Algebra R A] [Module.Finite R A]
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (π : F →ₗ[R] A) (hπ : Function.Surjective π)
    (hπk : Function.Bijective (π.baseChange k))
    (z : A) (T : Module.End R F)
    (hT : (Algebra.lmul R A z).comp π = π.comp T) :
    aeval z T.charpoly = 0 ∧
      T.charpoly.map (algebraMap R k) =
        (Algebra.lmul k (k ⊗[R] A) (1 ⊗ₜ[R] z)).charpoly := by
  constructor
  · have h := Module.End.aeval_comp_of_comp_eq hT T.charpoly
    rw [LinearMap.aeval_self_charpoly, LinearMap.comp_zero] at h
    obtain ⟨v, hv⟩ := hπ 1
    have hz := LinearMap.congr_fun h v
    rw [LinearMap.comp_apply, hv, LinearMap.zero_apply, aeval_algHom_apply] at hz
    change aeval z T.charpoly * 1 = 0 at hz
    simpa using hz
  · let e := LinearEquiv.ofBijective (π.baseChange k) hπk
    have hk := congrArg (LinearMap.baseChange k) hT
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, Algebra.baseChange_lmul] at hk
    have he : e.conj (T.baseChange k) = Algebra.lmul k (k ⊗[R] A) (1 ⊗ₜ[R] z) := by
      apply LinearMap.ext
      intro w
      have hw := LinearMap.congr_fun hk (e.symm w)
      change (Algebra.lmul k (k ⊗[R] A) (1 ⊗ₜ[R] z)) (e (e.symm w)) =
        e (T.baseChange k (e.symm w)) at hw
      rw [e.apply_symm_apply] at hw
      exact hw.symm
    rw [← LinearMap.charpoly_baseChange, ← he, LinearEquiv.charpoly_conj]

/-- The nonflat free-presentation variant of the simple-root theorem. -/
theorem fibre_charpoly_simple_root_of_free_cover {R k A F : Type*}
    [CommRing R] [Field k] [CommRing A] [Algebra R k] [Algebra R A]
    [Module.Finite R A]
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (π : F →ₗ[R] A) (hπ : Function.Surjective π)
    (hπk : Function.Bijective (π.baseChange k))
    (χ : (k ⊗[R] A) →ₐ[k] k) (p : Ideal (k ⊗[R] A)) [p.IsPrime]
    (hp : p = RingHom.ker χ.toRingHom)
    [Algebra.FormallyUnramified k (Localization.AtPrime p)]
    (z : A) (T : Module.End R F)
    (hT : (Algebra.lmul R A z).comp π = π.comp T)
    (hsep : ∀ q : Ideal (k ⊗[R] A), q.IsMaximal → q ≠ p →
      (1 ⊗ₜ[R] z) - algebraMap k (k ⊗[R] A) (χ (1 ⊗ₜ[R] z)) ∉ q) :
    let P := T.charpoly.map (algebraMap R k)
    aeval z T.charpoly = 0 ∧ P.eval (χ (1 ⊗ₜ[R] z)) = 0 ∧
      P.derivative.eval (χ (1 ⊗ₜ[R] z)) ≠ 0 := by
  obtain ⟨hz, hP⟩ := fibre_charpoly_of_free_cover π hπ hπk z T hT
  dsimp only
  rw [hP]
  exact ⟨hz, fibre_charpoly_simple_root_derivative χ p hp _ hsep⟩

/-- A finite algebra over a local base has a free presentation exact on the
residue fibre, together with a multiplication lift for any chosen element. -/
theorem exists_residue_exact_free_cover {R A : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] [Module.Finite R A] (z : A) :
    ∃ (n : ℕ) (π : (Fin n → R) →ₗ[R] A) (T : Module.End R (Fin n → R)),
      Function.Surjective π ∧ Function.Bijective (π.baseChange (IsLocalRing.ResidueField R)) ∧
        (Algebra.lmul R A z).comp π = π.comp T := by
  classical
  obtain ⟨g, hg, hspan⟩ :=
    (Module.Finite.fg_top (R := R) (M := A)).exists_span_finset_card_eq_spanFinrank
  let e := g.equivFin.symm
  let π := Fintype.linearCombination R (fun j => (e j : A))
  have hrange : Set.range (fun j => (e j : A)) = (g : Set A) :=
    (e.surjective.range_comp (fun j : g => (j : A))).trans Subtype.range_coe
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top]
    simpa [π, hrange] using hspan
  have hfin : (⊤ : Submodule R (Fin g.card → R)).spanFinrank =
      (⊤ : Submodule R A).spanFinrank := by
    rw [← Module.finrank_eq_spanFinrank_of_free, Module.finrank_fin_fun, hg]
  have hπk := π.baseChange_bijective_of_surjective_of_spanFinrank_eq hπ hfin
  obtain ⟨T, hT⟩ := Module.projective_lifting_property π ((Algebra.lmul R A z).comp π) hπ
  exact ⟨g.card, π, T, hπ, hπk, hT.symm⟩

#print axioms fibre_charpoly_simple_root
#print axioms fibre_charpoly_simple_root_specialization
#print axioms fibre_charpoly_of_free_cover
#print axioms fibre_charpoly_simple_root_of_free_cover
#print axioms exists_residue_exact_free_cover

end GonalityDensity
