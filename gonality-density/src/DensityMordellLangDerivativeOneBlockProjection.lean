import DensityMordellLangBalancedIsolatedDerivative
import DensityMordellLangOneBlockProjection
import DensityMordellLangFlagAnnihilatingEquation

/-! # The one-block equation on the actual high-index component -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues TopologicalSpace
open scoped ENNReal Polynomial Nat

private theorem projectionCoordinateList_injective {σ : Type*} {r : ℕ} (v : σ) :
    Function.Injective (projectionCoordinateList (r := r) v) := by
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · intro _; rfl
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact congrArg Fin.succ (Sum.inr.inj h)

/-- A flagged algebraic dependence gives an annihilating prefix equation directly
in the projected variables, retaining the original prime before renumbering. -/
theorem exists_flag_annihilating_equation_from_partition
    {k τ : Type*} [Field k] {s r b : ℕ} (p : Ideal (MvPolynomial τ k)) [p.IsPrime]
    (e : Fin s ⊕ Fin r ≃ τ) (block : τ → Fin b) (v : Fin s)
    (hAlg : IsAlgebraic (Algebra.adjoin k (Set.range (fun j :
      {j : Fin r // block (e (.inr j)) ≤ block (e (.inl v))} ↦
        residueCoordinates p (e (.inr j.val))))) (residueCoordinates p (e (.inl v)))) :
    ∃ G : MvPolynomial (Fin (r+1)) k, G ≠ 0 ∧
      (G.vars : Set (Fin (r+1))) ⊆ insert 0 (Fin.succ ''
        {j | block (e (.inr j)) ≤ block (e (.inl v))}) ∧
      rename (e ∘ projectionCoordinateList v) G ∈ p := by
  classical
  let S : Set (Fin r) := {j | block (e (.inr j)) ≤ block (e (.inl v))}
  let y (j : S) := residueCoordinates p (e (.inr j.val))
  let x := residueCoordinates p (e (.inl v))
  obtain ⟨G₀,hG₀,hG⟩ := exists_option_annihilating_equation x y hAlg
  let i : Option S → Fin (r+1) := fun j ↦ j.elim 0 (fun j ↦ j.val.succ)
  have hi : Function.Injective i := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact False.elim ((Fin.succ_ne_zero _).symm hab)
    · exact False.elim (Fin.succ_ne_zero _ hab)
    · exact congrArg Option.some (Subtype.ext ((Fin.succ_injective _).eq_iff.mp hab))
  refine ⟨rename i G₀, (map_ne_zero_iff _ (rename_injective _ hi)).mpr hG₀, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, _, rfl⟩ := mem_vars_rename i G₀ hj
    cases a
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨_, Subtype.property _, rfl⟩
  · rw [← coordinateEvaluationPrime_residueCoordinates p]
    change MvPolynomial.aeval (residueCoordinates p) _ = 0
    rw [aeval_rename, aeval_rename]
    have he : (residueCoordinates p ∘ (e ∘ projectionCoordinateList v)) ∘ i = fun j ↦ j.elim x y := by
      funext j
      cases j <;> rfl
    rw [he]
    exact hG

variable {k τ : Type*} [Field k] [NumberField k] {s r b : ℕ}

local notation "Orig" => MvPolynomial (Fin s ⊕ Fin r) k
local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "Fibre" => MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))

/-- The arithmetic equation in the retained block, together with the primitive
projection model from which it descends. -/
def HasDerivativeOneBlockEquation
    (p : Ideal (MvPolynomial τ k)) (ell : ℕ∞) (e : Fin s ⊕ Fin r ≃ τ)
    (block : τ → Fin b) (v : Fin s) (w : Fin s → ℕ) (δ : Fin r → ℕ)
    (L M : ℕ) (h : ℝ) : Prop :=
  let T : Set τ := {i | block i = block (e (.inl v))}
  let S : Set (Fin (r+1)) := insert 0 (Fin.succ '' {j | block (e (.inr j)) = block (e (.inl v))})
  ∃ (F : MvPolynomial (Fin (r+1)) k) (Q : MvPolynomial T k),
    (finSuccEquiv k r F).IsPrimitive ∧ (F.vars : Set (Fin (r+1))) ⊆ S ∧
    0 < F.degreeOf 0 ∧ Q ≠ 0 ∧
    Q.degreeOf (⟨e (.inl v), rfl⟩ : T) = F.degreeOf 0 ∧ Q.logHeight = F.logHeight ∧
    rename Subtype.val Q = rename (e ∘ projectionCoordinateList v) F ∧
    rename Subtype.val Q ∈ p ∧ BalancedPrimitiveProjectionBounds v w δ L M h ell.toNat F

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option backward.isDefEq.respectTransparency false in
/-- The prefix annihilator and degree gap force the balanced primitive equation
into a single original block, where it vanishes on the selected component. -/
theorem derivative_side_equation_from_balanced_projection
    (f : Fin s → Orig) (p : Ideal (MvPolynomial τ k)) [p.IsPrime]
    (e : Fin s ⊕ Fin r ≃ τ) (block : τ → Fin b) (v : Fin s)
    (hi : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr))
    (ell : ℕ∞) (w : Fin s → ℕ) (δ : Fin r → ℕ) (L M : ℕ) (h μ : ℝ)
    (hw : ∀ i, 0 < w i) (hmul : μ * (∏ i, (w i : ℝ)) ≤ ell.toNat)
    (hgap : ∀ j, block (e (.inr j)) < block (e (.inl v)) →
      (((2*s^2 : ℕ) : ℝ)^(s-1)) * δ j < μ*w v)
    (hAlg : IsAlgebraic (Algebra.adjoin k (Set.range (fun j :
      {j : Fin r // block (e (.inr j)) ≤ block (e (.inl v))} ↦
        residueCoordinates p (e (.inr j.val))))) (residueCoordinates p (e (.inl v))))
    (hbal : HasBalancedDerivativeIsolatedProjection f (p.map (renameEquiv k e.symm))
      ell v w L δ h M) :
    HasDerivativeOneBlockEquation p ell e block v w δ L M h := by
  classical
  let E := (renameEquiv k e.symm).toRingEquiv
  let p' := p.map E
  have hk : RingHom.ker E.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp E.injective
  let : p'.IsPrime := Ideal.map_isPrime_of_surjective (f := E.toRingHom) E.surjective (by rw [hk]; exact bot_le)
  have hi' := residue_projection_independent_of_rename p e hi
  let Io := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))
  let q := p'.map (coordinateFibreHom (k := k) (σ := Fin s) (r := r))
  obtain ⟨hq,hfin,hloc,F,H,hFp,_,hχ,_,_,hb,_⟩ := hbal
  have : q.IsMaximal := hq
  let B := localCutQuotient q Io
  let : CommRing B := inferInstanceAs (CommRing (localCutQuotient q Io))
  let : Algebra K₀ B := inferInstanceAs (Algebra K₀ (localCutQuotient q Io))
  let : Module.Finite K₀ B := hfin
  let : IsLocalRing B := hloc
  let η := localCutResidueMap (K := K₀) q Io
  let x := η (MvPolynomial.X v)
  have hχ' : Associated (normVariableMap (K := K₀) F)
      (Algebra.lmul K₀ (IsLocalRing.ResidueField B) x).charpoly := hχ
  obtain ⟨G,hG₀,hGvars,hGp⟩ := exists_flag_annihilating_equation_from_partition p e block v hAlg
  have hGp' : rename (projectionCoordinateList v) G ∈ p' := by
    have hm := Ideal.mem_map_of_mem E hGp
    change rename e.symm (rename (e ∘ projectionCoordinateList v) G) ∈ p' at hm
    simpa only [rename_rename, Function.comp_def, Equiv.symm_apply_apply] using hm
  have hGa : Polynomial.aeval x (normVariableMap (K := K₀) G) = 0 :=
    projected_equation_aeval_eq_zero_localCutResidueMap p' q Io rfl v G hGp'
  obtain ⟨hFvars,hpos,Q₀,hQ₀,hQF⟩ := primitive_equation_in_retained_block
    (fun j ↦ block (e (.inr j))) (block (e (.inl v))) v w δ L M ell.toNat h μ hw hmul
    (by simpa only [Fintype.card_fin] using hgap) x F G hb hFp hχ' hG₀ hGa hGvars
  have hFp' : rename (projectionCoordinateList v) F ∈ p' :=
    projected_residue_equation_mem_original η p' hi' (ker_localCutResidueMap q Io) v F hχ'
  have hc : p'.comap E = p := Ideal.comap_map_of_bijective E E.bijective
  have hvan : rename (e ∘ projectionCoordinateList v) F ∈ p := by
    rw [← hc]
    change rename e.symm (rename (e ∘ projectionCoordinateList v) F) ∈ p'
    simpa only [rename_rename, Function.comp_def, Equiv.symm_apply_apply] using hFp'
  unfold HasDerivativeOneBlockEquation
  intro T S
  let j : S → T := fun i ↦ ⟨e (projectionCoordinateList v i.val), by
    rcases i.property with hi | ⟨j,hj,he⟩
    · change i.val = 0 at hi
      simp only [hi, projectionCoordinateList, Fin.cases_zero]
      exact rfl
    · change block (e (projectionCoordinateList v i.val)) = block (e (.inl v))
      rw [← he]
      exact hj⟩
  have hj : Function.Injective j := by
    intro a b hab
    exact Subtype.ext (projectionCoordinateList_injective v
      (e.injective (congrArg Subtype.val hab)))
  let Q := rename j Q₀
  have hQ : Q ≠ 0 := (map_ne_zero_iff _ (rename_injective _ hj)).mpr hQ₀
  have hQr : rename Subtype.val Q = rename (e ∘ projectionCoordinateList v) F := by
    rw [show Q = rename j Q₀ from rfl, ← hQF, rename_rename, rename_rename]
    rfl
  have h0 : (0 : Fin (r+1)) ∈ S := Set.mem_insert _ _
  let zeroS : S := ⟨0,h0⟩
  have hQD : Q.degreeOf (⟨e (.inl v), rfl⟩ : T) = F.degreeOf 0 := by
    have h₁ := degreeOf_rename_of_injective (p := Q₀) hj zeroS
    have h₂ := degreeOf_rename_of_injective (p := Q₀)
      (Subtype.val_injective : Function.Injective (Subtype.val : S → _)) zeroS
    rw [hQF] at h₂
    exact h₁.trans h₂.symm
  have hQ₀H : F.logHeight = Q₀.logHeight := by
    rw [← hQF]
    exact MvPolynomial.logHeight_rename _ Subtype.val_injective
  have hQH : Q.logHeight = F.logHeight :=
    (MvPolynomial.logHeight_rename _ hj).trans hQ₀H.symm
  exact ⟨F,Q,hFp,hFvars,hpos,hQ,hQD,hQH,hQr,by rw [hQr]; exact hvan,hb⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The actual derivative cuts at a common high-index component give a bounded
equation on each transverse coordinate's original block. The separation of early
and late weights is imposed only through the numerical gap needed by the degree bound. -/
theorem exists_weighted_derivative_oneBlock_equations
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
          0 < s ∧ ∀ v : Fin s,
            HasDerivativeOneBlockEquation z.asIdeal ell e b v
              (fun j ↦ w (b (e (.inl j)))) (fun j ↦ w (b (e (.inr j))))
              (univ.sup w) (derivativeCutSupportBound P) (derivativeCutHeightBound P C) := by
  classical
  obtain ⟨t,z,ht,hWz,hproper,hmin,hdeep,Scut,c,hs,hc,hsupport,hp,hlen,hlower⟩ :=
    exists_commonIndexPrime_with_bounded_derivative_cuts b w hw θ hθ hP W hW
  refine ⟨t,z,ht,hWz,hproper,hmin,hdeep,Scut,c,hs,?_⟩
  intro s f I ell C
  have hI : I = parameterCutIdeal (fun j : Scut ↦ j.val) c s := by
    apply congrArg Ideal.span
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩,
      fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩
  have hp' : z.asIdeal ∈ I.minimalPrimes := hI.symm ▸ hp
  have hEll : ell = localCutIntersectionLength (parameterCutIdeal (fun j : Scut ↦ j.val) c s) z.asIdeal :=
    congrArg (fun J ↦ localCutIntersectionLength J z.asIdeal) hI
  have hEsc : ell ≠ ⊤ := by rw [hEll]; exact hlen
  have hdeg (i : Fin s) (a : τ → ℕ) : (f i).weightedTotalDegree a ≤ P.weightedTotalDegree a := by
    apply Finset.sup_le
    intro m hm
    obtain ⟨n, hn, hmn⟩ := hsupport i m hm
    have hh := congrArg (Finsupp.weight a) (tsub_add_cancel_of_le hmn)
    rw [map_add] at hh
    exact (by omega : Finsupp.weight a m ≤ Finsupp.weight a n).trans (le_weightedTotalDegree a hn)
  have hH (i : Fin s) : (f i).logHeight ≤ derivativeCutHeightBound P C := by
    apply logHeight_bounded_derivative_cut_le P (w := w ∘ b) (t := t) Scut hs (c i.val)
    · exact le_max_left 1 _
    · exact (le_sup (f := fun i : Fin s ↦ ∑ j : Scut, c i.val j) (mem_univ i)).trans
        (le_max_right 1 _)
  obtain ⟨ρ,pick,hdim,hi,hind,hflag⟩ := exists_mixedSlice_flagged_coordinates z.asIdeal b
  obtain ⟨e,he,houtside⟩ := exists_equiv_sum_of_residue_projection z.asIdeal pick hdim hi
  let S := Set.range pick
  let ePick : Fin ρ ≃ S := Equiv.ofInjective pick hi
  have hOn : AlgebraicIndepOn k (residueCoordinates z.asIdeal) S := by
    change AlgebraicIndependent k (fun i : S => residueCoordinates z.asIdeal i)
    convert hind.comp ePick.symm ePick.symm.injective using 1
    funext i
    change residueCoordinates z.asIdeal i = residueCoordinates z.asIdeal (ePick (ePick.symm i) : S)
    rw [ePick.apply_symm_apply]
  let : Fintype (Sᶜ : Set τ) := Fintype.ofFinite _
  have hweight := prod_transverse_blockWeights_eq_contractionHeight z.asIdeal S b w hOn hflag
  have hLower : θ ^ s * (∏ i : (Sᶜ : Set τ), (w (b i) : ℝ)) ≤ (ell.toNat : ℝ) := by
    rw [hweight, hEll]
    exact hlower
  have hheight : z.asIdeal.height = s :=
    (ENat.natCast_toNat_eq_self.mpr Ideal.height_ne_top_of_isPrime).symm
  have hsp : 0 < s := by
    by_contra! h
    have hb : z.asIdeal = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp (by simpa [Nat.eq_zero_of_le_zero h] using hheight)
    exact hproper (by rw [PrimeSpectrum.closure_singleton, hb, PrimeSpectrum.zeroLocus_bot])
  refine ⟨hc,hp',hEsc,ρ,pick,e,hdim,hi,hind,he,houtside,hLower,hsp,?_⟩
  let w' (j : Fin s) := w (b (e (.inl j)))
  let δ (j : Fin ρ) := w (b (e (.inr j)))
  let h := derivativeCutHeightBound P C
  have hh : 0 ≤ h := by
    have hC : (1 : ℝ) ≤ C := by exact_mod_cast (le_max_left 1 (univ.sup (fun i : Fin s ↦ ∑ j : Scut, c i.val j)))
    unfold h derivativeCutHeightBound
    exact add_nonneg (MvPolynomial.logHeight_nonneg _)
      (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hC)
        (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))))
  have hind' : AlgebraicIndependent k (residueCoordinates z.asIdeal ∘ e ∘ Sum.inr) := by
    convert hind using 1
    funext j
    exact congrArg (residueCoordinates z.asIdeal) (he j)
  let ec (i : Fin s) : (Sᶜ : Set τ) := ⟨e (.inl i), houtside i⟩
  have hec : Function.Bijective ec := by
    refine ⟨fun i j h ↦ Sum.inl.inj (e.injective (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨a, ha⟩ := e.surjective x.val
    cases a with
    | inl a => exact ⟨a, Subtype.ext ha⟩
    | inr j => exact (x.property ⟨j, (he j).symm.trans ha⟩).elim
  have hProd : (∏ i, (w' i : ℝ)) = ∏ i : (Sᶜ : Set τ), (w (b i) : ℝ) :=
    Equiv.prod_comp (Equiv.ofBijective ec hec) (fun i : (Sᶜ : Set τ) ↦ (w (b i) : ℝ))
  have hsle : s ≤ Fintype.card τ := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : Fin s ↦ e (.inl i)) (e.injective.comp Sum.inl_injective)
  intro v
  have hbal := derivativeCuts_balanced_projection_of_partition_with_caps P f z.asIdeal
    hp' hheight e hind' hdeg w' (univ.sup w) δ
    (fun j ↦ hw (b (e (.inl j)))) (fun j ↦ le_sup (f := w) (mem_univ _))
    (fun j ↦ hdegP _) (fun j ↦ hdegP _) hh hH v
  let U : Set (Fin ρ) := {j | b (e (.inr j)) ≤ b (e (.inl v))}
  have hRange : Set.range (fun j : U ↦ residueCoordinates z.asIdeal (e (.inr j.val))) =
      residueCoordinates z.asIdeal '' (Set.range pick ∩ coordinateBlockPrefix b ((b (e (.inl v))).val+1)) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨e (.inr j.val), ⟨⟨j.val, (he j.val).symm⟩, Nat.lt_succ_of_le j.property⟩, rfl⟩
    · rintro ⟨i,⟨⟨j,rfl⟩,hj⟩,rfl⟩
      have hh' : b (e (.inr j)) ≤ b (e (.inl v)) := by
        rw [he]
        exact Nat.le_of_lt_succ hj
      refine ⟨⟨j,hh'⟩, ?_⟩
      exact congrArg (residueCoordinates z.asIdeal) (he j)
  have hn : (b (e (.inl v))).val + 1 ≤ m := (b (e (.inl v))).isLt
  have hv : e (.inl v) ∈ coordinateBlockPrefix b ((b (e (.inl v))).val+1) := Nat.lt_succ_self _
  have hAlg := hRange.symm ▸ hflag _ hn _ hv
  exact derivative_side_equation_from_balanced_projection _ z.asIdeal e b v hind' ell w' δ
    (univ.sup w) (derivativeCutSupportBound P) h (θ ^ s) (fun j ↦ hw (b (e (.inl j))))
    (by rw [hProd]; exact hLower)
    (fun j hj ↦ hgap s hsle (e (.inl v)) (e (.inr j)) hj) hAlg hbal

end GonalityDensity

#print axioms GonalityDensity.derivative_side_equation_from_balanced_projection

#print axioms GonalityDensity.exists_weighted_derivative_oneBlock_equations
