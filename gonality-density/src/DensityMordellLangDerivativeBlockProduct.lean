import DensityMordellLangDerivativeOneBlockProjection
import DensityMordellLangBlockProductComponent

/-! # The selected high-index component is a component of the block product -/

namespace GonalityDensity

open MvPolynomial Finset TopologicalSpace
open scoped ENNReal

variable {k τ : Type*} [Field k] [NumberField k]

/-- A nonzero equation on the smaller prime cuts a relative codimension-one
component containing the prescribed larger prime. -/
theorem exists_principal_cut_component {k R : Type*}
    [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsNoetherianRing R]
    (q p : Ideal R) [q.IsPrime] [p.IsPrime] (hqp : q ≤ p) (x : R)
    (hxq : x ∉ q) (hxp : x ∈ p) :
    ∃ a : Ideal R, a ∈ (q ⊔ Ideal.span {x}).minimalPrimes ∧ q < a ∧ a ≤ p ∧
      (a.map (Ideal.Quotient.mk q)).height = 1 ∧
      (1 : WithBot ℕ∞) + ringKrullDim (R ⧸ a) = ringKrullDim (R ⧸ q) ∧
      ringKrullDim (R ⧸ a) < ringKrullDim (R ⧸ q) := by
  have hspan : Ideal.span {x} ≤ p := Ideal.span_le.mpr (fun y hy ↦
    (Set.mem_singleton_iff.mp hy).symm ▸ hxp)
  have hle : q ⊔ Ideal.span {x} ≤ p := sup_le hqp hspan
  obtain ⟨a,ha,hap⟩ := Ideal.exists_minimalPrimes_le hle
  have : a.IsPrime := ha.isPrime
  have hqa : q ≤ a := le_sup_left.trans ha.le
  have hxa : x ∈ a := (le_sup_right.trans ha.le) (Ideal.subset_span (by simp))
  have hlt : q < a := lt_of_le_of_ne hqa (fun h ↦ hxq (h.symm ▸ hxa))
  let a' := a.map (Ideal.Quotient.mk q)
  have : a'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqa
  have hx : Ideal.Quotient.mk q x ∈ a' := Ideal.mem_map_of_mem _ hxa
  have hne : a' ≠ ⊥ := by
    intro hz
    rw [hz, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact hxq hx
  have hHeight : a'.height = 1 := by
    apply le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes ha)
    exact Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne)
  have hDim := a'.height_add_ringKrullDim_quotient_of_finiteType k
  rw [hHeight, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hqa)] at hDim
  have hnonneg : 0 ≤ ringKrullDim (R ⧸ a) := ringKrullDim_nonneg_of_nontrivial
  have hnb : ringKrullDim (R ⧸ a) ≠ ⊥ :=
    ne_of_gt ((show (⊥ : WithBot ℕ∞) < 0 from WithBot.bot_lt_coe _).trans_le hnonneg)
  obtain ⟨d,hd⟩ := WithBot.ne_bot_iff_exists.mp hnb
  have hdt : d ≠ ⊤ := by
    have hh := TauCeti.ringKrullDim_lt_top_of_finiteType k (R ⧸ a)
    rw [← hd] at hh
    exact (WithBot.coe_lt_coe.mp hh).ne
  refine ⟨a,ha,hlt,hap,hHeight,hDim,?_⟩
  rw [← hDim, ← hd]
  change (d : WithBot ℕ∞) < ((1 + d : ℕ∞) : WithBot ℕ∞)
  exact WithBot.coe_lt_coe.mpr (by simpa only [zero_add] using
    (ENat.add_lt_add_iff_right hdt).mpr (show (0 : ℕ∞) < 1 by decide))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The selected common high-index component is a component of the product of its
block projections. The same derivative cuts and one-block equations retain their original
multiplicity and arithmetic bounds. -/
theorem exists_weighted_derivative_blockProduct_component
    [Fintype τ] {m : ℕ} (b : τ → Fin m) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    (θ : ℝ) (hθ : 0 < θ) (P : MvPolynomial τ k) (hP : P ≠ 0)
    (hdegP : ∀ i, P.degreeOf i ≤ w (b i))
    (hgap : ∀ n : ℕ, n ≤ Fintype.card τ → ∀ i j : τ, b j < b i →
      (((2*n^2 : ℕ) : ℝ)^(n-1)) * w (b j) < θ^n*w (b i))
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial τ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆
      weightedIndexLocus (w ∘ b) (((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ) P) :
    ∃ (t : ℝ≥0∞) (z : PrimeSpectrum (MvPolynomial τ k)),
      0 < t ∧ (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆ closure {z} ∧
      closure ({z} : Set (PrimeSpectrum (MvPolynomial τ k))) ≠ Set.univ ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) t P).minimalPrimes ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) (t + ENNReal.ofReal θ) P).minimalPrimes ∧
      z.asIdeal ∈ (blockProjectionProductIdeal z.asIdeal b).minimalPrimes ∧
      ∃ (S : Finset (MvPolynomial τ k)) (c : ℕ → S → ℕ),
        (S : Set _) ⊆ weightedDerivativeSet (w ∘ b) t P ∧
        let s := z.asIdeal.height.toNat
        let f := fun i : Fin s ↦ ∑ j : S, c i.val j • j.val
        let I := Ideal.span (Set.range f)
        let ell := localCutIntersectionLength I z.asIdeal
        let C := max 1 (univ.sup (fun i : Fin s ↦ ∑ j : S, c i.val j))
        (∀ i < s, ∑ j, c i j ≤ (parameterCutIdeal (fun j : S ↦ j.val) c i).minimalPrimes.ncard) ∧
        z.asIdeal ∈ I.minimalPrimes ∧ ell ≠ ⊤ ∧
        ∃ (r : ℕ) (pick : Fin r → τ) (e : Fin s ⊕ Fin r ≃ τ),
          ringKrullDim (MvPolynomial τ k ⧸ z.asIdeal) = (r : WithBot ℕ∞) ∧
          Function.Injective pick ∧ AlgebraicIndependent k (residueCoordinates z.asIdeal ∘ pick) ∧
          (∀ i, e (.inr i) = pick i) ∧ (∀ i, e (.inl i) ∉ Set.range pick) ∧
          (letI : Fintype ((Set.range pick)ᶜ : Set τ) := Fintype.ofFinite _
           θ ^ s * (∏ i : ((Set.range pick)ᶜ : Set τ), (w (b i) : ℝ)) ≤ (ell.toNat : ℝ)) ∧
          0 < s ∧ (∀ v : Fin s,
            HasDerivativeOneBlockEquation z.asIdeal ell e b v
              (fun j ↦ w (b (e (.inl j)))) (fun j ↦ w (b (e (.inr j))))
              (univ.sup w) (derivativeCutSupportBound P) (derivativeCutHeightBound P C)) ∧
          ∀ q : Ideal (MvPolynomial τ k), ∀ [q.IsPrime], q < z.asIdeal →
            ∃ v : Fin s,
              let j := b (e (.inl v))
              let B : Set τ := {i | b i = j}
              let qB := coordinateContraction q B
              let pB := coordinateContraction z.asIdeal B
              ∃ (F : MvPolynomial (Fin (r+1)) k) (Q : MvPolynomial B k),
                0 < F.degreeOf 0 ∧ Q ≠ 0 ∧ Q.logHeight = F.logHeight ∧
                rename Subtype.val Q = rename (e ∘ projectionCoordinateList v) F ∧
                rename Subtype.val Q ∈ z.asIdeal ∧ rename Subtype.val Q ∉ q ∧
                BalancedPrimitiveProjectionBounds v (fun j ↦ w (b (e (.inl j))))
                  (fun j ↦ w (b (e (.inr j)))) (univ.sup w) (derivativeCutSupportBound P)
                  (derivativeCutHeightBound P C) ell.toNat F ∧
                ∃ a : Ideal (MvPolynomial B k),
                  a ∈ (qB ⊔ Ideal.span {Q}).minimalPrimes ∧ qB < a ∧ a ≤ pB ∧
                  (a.map (Ideal.Quotient.mk qB)).height = 1 ∧
                  (1 : WithBot ℕ∞) + ringKrullDim (MvPolynomial B k ⧸ a) =
                    ringKrullDim (MvPolynomial B k ⧸ qB) ∧
                  ringKrullDim (MvPolynomial B k ⧸ a) < ringKrullDim (MvPolynomial B k ⧸ qB) := by
  classical
  obtain ⟨t,z,ht,hWz,hproper,hmin,hdeep,S,c,hS,hc,hp,hlen,
    r,pick,e,hdim,hi,hind,he,houtside,hLower,hs,hOne⟩ :=
    exists_weighted_derivative_oneBlock_equations b w hw θ hθ P hP hdegP hgap W hW
  have hind' : AlgebraicIndependent k (residueCoordinates z.asIdeal ∘ e ∘ Sum.inr) := by
    convert hind using 1
    funext j
    exact congrArg (residueCoordinates z.asIdeal) (he j)
  have hprod := minimalPrime_blockProjectionProduct_of_equations z.asIdeal b e hind' (by
    intro v
    obtain ⟨F,Q,_,_,hpos,_,_,_,hr,hQp,_⟩ := hOne v
    exact ⟨F,Q,fun hz ↦ by simp [hz] at hpos,hr,hQp⟩)
  refine ⟨t,z,ht,hWz,hproper,hmin,hdeep,hprod,S,c,hS,hc,hp,hlen,
    r,pick,e,hdim,hi,hind,he,houtside,hLower,hs,hOne,?_⟩
  intro q hq hqp
  choose F Q hFp hvars hpos hQ hQD hQH hr hQp hb using hOne
  obtain ⟨v,hFq⟩ := exists_projection_equation_outside_smaller_prime z.asIdeal q hqp
    e hind' F (fun v hz ↦ by simpa [hz] using hpos v)
  have hQq : rename Subtype.val (Q v) ∉ q := by
    rw [hr v]
    exact hFq
  refine ⟨v,F v,Q v,hpos v,hQ v,hQH v,hr v,hQp v,hQq,hb v,?_⟩
  apply exists_principal_cut_component (k := k)
  · exact Ideal.comap_mono hqp.le
  · exact hQq
  · exact hQp v

end GonalityDensity

#print axioms GonalityDensity.exists_weighted_derivative_blockProduct_component
