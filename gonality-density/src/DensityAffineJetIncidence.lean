import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Affine charts of the first-order hyperplane incidence

In an affine chart of a smooth embedded scheme, choose coordinate functions
whose differentials form a basis. The equations for a hyperplane and its first
derivatives then eliminate its constant coefficient and the coefficients of
these chosen coordinates.
-/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry
open MvPolynomial KaehlerDifferential

namespace GonalityDensity

universe u v

noncomputable section

variable {K R α β : Type u} [CommRing K] [CommRing R] [Algebra K R] [Fintype α] [Fintype β]

/-- The value equation for affine hyperplanes with one constant parameter,
coefficients of the retained coordinates, and coefficients of the basis coordinates. -/
def affineJetValue (x : α → R) (t : β → R) : MvPolynomial (α ⊕ (Unit ⊕ β)) R :=
  X (.inr (.inl ())) + ∑ i, C (x i) * X (.inl i) + ∑ j, C (t j) * X (.inr (.inr j))

/-- The coefficient of the `j`th basis differential in the first derivative of
the universal affine hyperplane, differentiating in the base coordinates. -/
def affineJetCoordinate (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (j : β) :
    MvPolynomial (α ⊕ (Unit ⊕ β)) R :=
  X (.inr (.inr j)) + ∑ i, C (b.repr (D K R (x i)) j) * X (.inl i)

/-- The actual ideal of the affine first-order hyperplane incidence. -/
def affineJetIdeal (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R) :
    Ideal (MvPolynomial (α ⊕ (Unit ⊕ β)) R) :=
  Ideal.span (insert (affineJetValue x t) (Set.range (affineJetCoordinate b x)))

private def jetEliminationBasis (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (j : β) :
    MvPolynomial α R :=
  -(∑ i, C (b.repr (D K R (x i)) j) * X i)

private def jetElimination (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R) :
    Unit ⊕ β → MvPolynomial α R :=
  Sum.elim (fun _ ↦ -((∑ i, C (x i) * X i) +
    ∑ j, C (t j) * jetEliminationBasis b x j)) (jetEliminationBasis b x)

private theorem affineJetCoordinate_eq_graph
    (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R) (j : β) :
    affineJetCoordinate b x j =
      X (.inr (.inr j)) - rename Sum.inl (jetElimination b x t (.inr j)) := by
  simp [affineJetCoordinate, jetElimination, jetEliminationBasis, sub_neg_eq_add]

private theorem affineJetValue_eq_graph_add
    (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R) :
    affineJetValue x t =
      (X (.inr (.inl ())) - rename Sum.inl (jetElimination b x t (.inl ()))) +
        ∑ j, C (t j) * affineJetCoordinate b x j := by
  simp only [affineJetValue, jetElimination, Sum.elim_inl, map_neg, map_add, map_sum,
    map_mul, rename_C, rename_X, sub_neg_eq_add, jetEliminationBasis, mul_neg,
    Finset.sum_neg_distrib, affineJetCoordinate, mul_add, Finset.sum_add_distrib]
  ring

private def affineJetEvaluation (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R) :
    MvPolynomial (α ⊕ (Unit ⊕ β)) R →ₐ[R] MvPolynomial α R :=
  aeval (R := R) (Sum.elim (X (R := R)) (jetElimination b x t))

private theorem affineJetIdeal_eq_ker_evaluation (b : Module.Basis β R Ω[R⁄K])
    (x : α → R) (t : β → R) :
    affineJetIdeal b x t = RingHom.ker (affineJetEvaluation b x t) := by
  classical
  let g := jetElimination b x t
  have he := MvPolynomial.ker_aeval_sumElim g
  rw [show RingHom.ker (affineJetEvaluation b x t) = _ from he]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | ⟨j, rfl⟩
    · rw [affineJetValue_eq_graph_add b]
      apply Ideal.add_mem _ (Ideal.subset_span (Set.mem_range_self (Sum.inl ())))
      apply Ideal.sum_mem
      intro j _
      rw [affineJetCoordinate_eq_graph b x t]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self (Sum.inr j)))
    · rw [affineJetCoordinate_eq_graph b x t]
      exact Ideal.subset_span (Set.mem_range_self (Sum.inr j))
  · apply Ideal.span_le.mpr
    rintro _ ⟨j | j, rfl⟩
    · cases j
      change X (R := R) (Sum.inr (α := α) (Sum.inl (β := β) ())) -
          rename Sum.inl (jetElimination b x t (Sum.inl ())) ∈ _
      have h := affineJetValue_eq_graph_add b x t
      rw [eq_sub_of_add_eq (Eq.symm h)]
      apply Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      apply Ideal.sum_mem
      intro j _
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
    · change X (R := R) (Sum.inr (α := α) (Sum.inr (α := Unit) j)) -
          rename Sum.inl (jetElimination b x t (Sum.inr j)) ∈ _
      rw [← affineJetCoordinate_eq_graph b x t]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))

/-- The affine first-order incidence ring is the polynomial algebra in the
retained coefficients, by explicitly solving the first-order equations. -/
noncomputable def affineJetIncidenceRingEquiv
    (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R) :
    (MvPolynomial (α ⊕ (Unit ⊕ β)) R ⧸ affineJetIdeal b x t) ≃+* MvPolynomial α R := by
  classical
  let e := affineJetEvaluation b x t
  have hj := affineJetIdeal_eq_ker_evaluation b x t
  have heSurj : Function.Surjective e := by
    intro f
    refine ⟨rename Sum.inl f, ?_⟩
    simpa only [e, affineJetEvaluation, aeval_rename, Function.comp_def, Sum.elim_inl] using aeval_X_left_apply f
  exact (Ideal.quotEquivOfEq hj).trans
    (RingHom.quotientKerEquivOfSurjective (f := e.toRingHom) heSurj)

/-- The actual affine chart of the first-order incidence has dimension
`dim R + card α`, where α indexes its free hyperplane parameters. -/
theorem topologicalKrullDim_affineJetIncidence [IsNoetherianRing R]
    (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R) :
    topologicalKrullDim (Spec (.of (MvPolynomial (α ⊕ (Unit ⊕ β)) R ⧸ affineJetIdeal b x t))) =
      ringKrullDim R + Nat.card α := by
  rw [topologicalKrullDim_Spec, ringKrullDim_eq_of_ringEquiv (affineJetIncidenceRingEquiv b x t)]
  exact MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite


/-- At any ground-field coefficient vector, the incidence equations really are
the coordinates of the derivative of the specialized hypersurface equation. -/
theorem affineJetCoordinate_specializes_to_differential
    (b : Module.Basis β R Ω[R⁄K]) (x : α → R) (t : β → R)
    (ht : ∀ j, D K R (t j) = b j) (a : α ⊕ (Unit ⊕ β) → K) (j : β) :
    let ev := aeval (R := R) (fun i ↦ algebraMap K R (a i))
    ev (affineJetCoordinate b x j) = b.repr (D K R (ev (affineJetValue x t))) j := by
  classical
  dsimp only
  have hD (v : R) (c : K) : D K R (v * algebraMap K R c) =
      algebraMap K R c • D K R v := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add]
  simp only [affineJetValue, affineJetCoordinate, map_add, map_sum, map_mul, aeval_X, aeval_C,
    Derivation.map_algebraMap, hD, map_smul, Finsupp.add_apply, Finset.sum_apply',
    Finsupp.smul_apply, zero_add, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [ht, mul_comm, add_comm]
  · intro i _ hij
    simp [ht, Ne.symm hij]
  · simp


/-- If the smooth affine chart has dimension at most the number of basis
differentials, the image of its actual first-order incidence is contained in
the zero set of a nonzero polynomial in the ground-field parameters. -/
theorem exists_parameter_polynomial_of_affineJetIncidence
    {k : Type u} [Field k] [Algebra k R] [IsDomain R] [Algebra.FiniteType k R]
    (b : Module.Basis β R Ω[R⁄k]) (x : α → R) (t : β → R)
    (hR : ringKrullDim R ≤ Nat.card β) :
    ∃ q : MvPolynomial (α ⊕ (Unit ⊕ β)) k, q ≠ 0 ∧
      aeval (R := k) (X : (α ⊕ (Unit ⊕ β)) → MvPolynomial (α ⊕ (Unit ⊕ β)) R) q ∈
        affineJetIdeal b x t := by
  let U := MvPolynomial (α ⊕ (Unit ⊕ β)) k
  let V := MvPolynomial α R
  let M : U →ₐ[k] MvPolynomial (α ⊕ (Unit ⊕ β)) R := aeval (R := k) X
  let E : U →ₐ[k] V := ((affineJetEvaluation b x t).restrictScalars k).comp M
  have hV : Algebra.FiniteType k V := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k R) (inferInstance : Algebra.FiniteType R V)
  have hRNoeth : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hDim : ringKrullDim V < ringKrullDim U := by
    change ringKrullDim (MvPolynomial α R) <
      ringKrullDim (MvPolynomial (α ⊕ (Unit ⊕ β)) k)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
    calc
      _ ≤ (Nat.card β : WithBot ℕ∞) + (Nat.card α : WithBot ℕ∞) := add_le_add hR le_rfl
      _ < _ := by
        have hn : Nat.card β + Nat.card α < Nat.card (α ⊕ (Unit ⊕ β)) := by
          simp
          omega
        exact_mod_cast hn
  have hN : ¬ Function.Injective E := by
    intro h
    apply hDim.not_ge
    rw [ringKrullDim_eq_toNat_trdeg k U, ringKrullDim_eq_toNat_trdeg k V]
    exact_mod_cast Cardinal.toNat_le_toNat (trdeg_le_of_injective E h)
      trdeg_lt_aleph0_of_finiteType
  rw [← show Function.Injective E.toRingHom ↔ Function.Injective E from Iff.rfl,
    RingHom.injective_iff_ker_eq_bot] at hN
  obtain ⟨q, hq, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  refine ⟨q, hnz, ?_⟩
  rw [affineJetIdeal_eq_ker_evaluation]
  exact hq


omit [Fintype β] in
private theorem smooth_affine_of_cotangent_span_eq_top
    {k : Type u} [Field k] [PerfectField k] [Algebra k R] [Algebra.Smooth k R]
    (b : Module.Basis β R Ω[R⁄k]) (f : R)
    (hs : Ideal.span (insert f (Set.range fun j ↦ b.repr (D k R f) j)) = ⊤) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (R ⧸ Ideal.span {f})))) := by
  let J : Ideal R := Ideal.span {f}
  let S := R ⧸ J
  let g : Spec (.of S) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k S))
  have hg : LocallyOfFiniteType g := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k S))
  have hreg : IsRegularRing R := IsRegularRing.of_smooth (R := k)
  have hstalk (z : Spec (.of S)) : IsRegularLocalRing ((Spec (.of S)).presheaf.stalk z) := by
    apply (isRegularLocalRing_stalk_Spec_iff _ z).mpr
    have hz : z.asIdeal.IsPrime := z.isPrime
    let Q := z.asIdeal.comap (Ideal.Quotient.mk J)
    obtain ⟨j, hj⟩ : ∃ j, b.repr (D k R f) j ∉ Q := by
      by_contra! h
      have hQ : Q.IsPrime := z.isPrime.comap (Ideal.Quotient.mk J)
      apply hQ.ne_top
      rw [eq_top_iff, ← hs, Ideal.span_le]
      intro r hr
      rcases Set.mem_insert_iff.mp hr with he | ⟨j, he⟩
      · rw [he]
        change Ideal.Quotient.mk J f ∈ z.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
        exact zero_mem _
      · exact he ▸ h j
    let δ : Derivation k R R := (b.coord j).compDer (D k R)
    exact Ideal.isRegularLocalRing_localization_of_derivation_notMem z.asIdeal (D := δ) hj
  exact g.smooth_of_isRegularLocalRing_stalk

/-- A nonempty Zariski-open condition on the coefficients ensures smoothness
of the actual affine hyperplane cut on a chart equipped with coordinate
differentials forming a basis. The open is specified by one nonzero
polynomial over the parameter field. -/
theorem exists_parameter_polynomial_for_smooth_affine_hyperplanes
    {k : Type u} [Field k] [PerfectField k] [Algebra k R] [IsDomain R]
    [Algebra.Smooth k R]
    (b : Module.Basis β R Ω[R⁄k]) (x : α → R) (t : β → R)
    (hR : ringKrullDim R ≤ Nat.card β) (ht : ∀ j, D k R (t j) = b j) :
    ∃ q : MvPolynomial (α ⊕ (Unit ⊕ β)) k, q ≠ 0 ∧
      ∀ a : α ⊕ (Unit ⊕ β) → k, eval a q ≠ 0 →
        let f := aeval (R := R) (fun i ↦ algebraMap k R (a i)) (affineJetValue x t)
        f ≠ 0 ∧ Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (R ⧸ Ideal.span {f})))) := by
  obtain ⟨q, hq, hmem⟩ := exists_parameter_polynomial_of_affineJetIncidence b x t hR
  refine ⟨q, hq, fun a ha ↦ ?_⟩
  let ev : MvPolynomial (α ⊕ (Unit ⊕ β)) R →ₐ[R] R :=
    aeval (R := R) (fun i ↦ algebraMap k R (a i))
  let inc : MvPolynomial (α ⊕ (Unit ⊕ β)) k →ₐ[k] MvPolynomial (α ⊕ (Unit ⊕ β)) R :=
    aeval (R := k) X
  have hcomp : (ev.restrictScalars k).comp inc =
      (Algebra.ofId k R).comp (aeval (R := k) a) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ev, inc]
  have hqmap : algebraMap k R (eval a q) ∈ Ideal.map ev.toRingHom (affineJetIdeal b x t) := by
    have h := Ideal.mem_map_of_mem ev.toRingHom hmem
    have hval : ev (inc q) = algebraMap k R (eval a q) := by
      exact DFunLike.congr_fun hcomp q
    exact hval ▸ h
  have htop : Ideal.map ev.toRingHom (affineJetIdeal b x t) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ hqmap ((isUnit_iff_ne_zero.mpr ha).map (algebraMap k R))
  let f := ev (affineJetValue x t)
  have hs : Ideal.span (insert f (Set.range fun j ↦ b.repr (D k R f) j)) = ⊤ := by
    have hcalc (j : β) : ev (affineJetCoordinate b x j) = b.repr (D k R f) j :=
      affineJetCoordinate_specializes_to_differential b x t ht a j
    rw [affineJetIdeal, Ideal.map_span, Set.image_insert_eq, ← Set.range_comp] at htop
    change Ideal.span (insert f (Set.range fun j ↦ ev (affineJetCoordinate b x j))) = ⊤ at htop
    rw [show (fun j ↦ ev (affineJetCoordinate b x j)) =
      (fun j ↦ b.repr (D k R f) j) from funext hcalc] at htop
    exact htop
  have hne : f ≠ 0 := by
    intro hf
    have hbot : Ideal.span (insert f (Set.range fun j ↦ b.repr (D k R f) j)) ≤ ⊥ := by
      apply Ideal.span_le.mpr
      intro r hr
      rcases Set.mem_insert_iff.mp hr with he | ⟨j, rfl⟩
      · rw [he, hf]
        exact zero_mem _
      · simp [hf]
    rw [hs] at hbot
    exact not_le_of_gt bot_lt_top hbot
  exact ⟨hne, smooth_affine_of_cotangent_span_eq_top b f hs⟩


/-- Over an infinite perfect field one coefficient vector is smooth on every
specified affine chart. The charts may use different sets of basis
coordinates. An additional nonzero polynomial in the same coefficients
can enforce other open conditions. -/
theorem exists_common_smooth_coefficients_for_affine_jet_charts
    {k : Type u} [Field k] [PerfectField k] [Infinite k] {σ : Type u}
    {ι : Type v} [Finite ι]
    (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] [∀ i, IsDomain (S i)]
    [∀ i, Algebra.Smooth k (S i)]
    (αs βs : ι → Type u) [∀ i, Fintype (αs i)] [∀ i, Fintype (βs i)]
    (indices : ∀ i, (αs i ⊕ (Unit ⊕ βs i)) ≃ σ)
    (b : ∀ i, Module.Basis (βs i) (S i) Ω[S i⁄k])
    (x : ∀ i, αs i → S i) (t : ∀ i, βs i → S i)
    (hd : ∀ i, ringKrullDim (S i) ≤ Nat.card (βs i)) (ht : ∀ i j, D k (S i) (t i j) = b i j)
    (Q : MvPolynomial σ k) (hQ : Q ≠ 0) :
    ∃ a : σ → k, eval a Q ≠ 0 ∧ ∀ i,
      let f := aeval (R := S i) (fun j ↦ algebraMap k (S i) (a (indices i j)))
        (affineJetValue (x i) (t i))
      f ≠ 0 ∧ Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (S i ⧸ Ideal.span {f})))) := by
  classical
  let F := Fintype.ofFinite ι
  choose P hP hCut using fun i ↦
    exists_parameter_polynomial_for_smooth_affine_hyperplanes (b i) (x i) (t i) (hd i) (ht i)
  let P' (i : ι) : MvPolynomial σ k := rename (indices i) (P i)
  have hP' (i : ι) : P' i ≠ 0 :=
    map_ne_zero_iff (rename (indices i)) (rename_injective _ (indices i).injective) |>.mpr (hP i)
  let U := Q * ∏ i, P' i
  have hU : U ≠ 0 := mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hP' i))
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hU
  have hnonzero : eval a Q * ∏ i, eval a (P' i) ≠ 0 := by
    simpa only [U, map_mul, map_prod] using ha
  refine ⟨a, left_ne_zero_of_mul hnonzero, fun i ↦ hCut i (a ∘ indices i) ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hnonzero) i (Finset.mem_univ i)
  change aeval (R := k) a (rename (indices i) (P i)) ≠ 0 at hi
  rw [aeval_rename] at hi
  exact hi

end

end GonalityDensity

#print axioms GonalityDensity.affineJetIncidenceRingEquiv
#print axioms GonalityDensity.topologicalKrullDim_affineJetIncidence

#print axioms GonalityDensity.affineJetCoordinate_specializes_to_differential

#print axioms GonalityDensity.exists_parameter_polynomial_of_affineJetIncidence

#print axioms GonalityDensity.exists_parameter_polynomial_for_smooth_affine_hyperplanes

#print axioms GonalityDensity.exists_common_smooth_coefficients_for_affine_jet_charts
