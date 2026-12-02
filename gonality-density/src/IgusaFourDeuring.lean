import IgusaPrincipalMassEichler

/-!
# Supersingular parameters in the level-four conic family

The map to the smooth Legendre line has four geometric points over every
parameter. The two conic coordinates are independently chosen square roots
of `λ` and `1 - λ`.
-/

open TauCeti WeierstrassCurve IgusaPrincipalMass

namespace IgusaLevelFour

noncomputable section

variable {K : Type*} [Field K]

private def conicU (t : K) : K := 2 * t / (1 + t ^ 2)
private def conicV (t : K) : K := (1 - t ^ 2) / (1 + t ^ 2)

/-- The finite-parameter formula of the rational level-four family. -/
def conicLegendreValue (t : K) : K := conicU t ^ 2

/-- Finite parameters in the open part of the conic lying over the smooth Legendre line. -/
def SmoothConicParameter (K : Type*) [Field K] :=
  {t : K // 1 + t ^ 2 ≠ 0 ∧ conicLegendreValue t ≠ 0 ∧ conicLegendreValue t ≠ 1}

/-- Parameters for which the associated smooth Legendre curve is supersingular. -/
def SupersingularConicParameter (K : Type*) [Field K] (p : ℕ) :=
  {t : SmoothConicParameter K // (legendre (conicLegendreValue t.val)).IsSupersingular p}

private theorem conicU_sq_add_conicV_sq (t : K) (hd : 1 + t ^ 2 ≠ 0) :
    conicU t ^ 2 + conicV t ^ 2 = 1 := by
  unfold conicU conicV
  field_simp [hd]
  ring

private theorem conicV_sq (t : K) (hd : 1 + t ^ 2 ≠ 0) :
    conicV t ^ 2 = 1 - conicLegendreValue t := by
  unfold conicLegendreValue
  linear_combination conicU_sq_add_conicV_sq t hd

private theorem one_add_conicV (t : K) (hd : 1 + t ^ 2 ≠ 0) :
    1 + conicV t = 2 / (1 + t ^ 2) := by
  unfold conicV
  field_simp [hd]
  ring

private theorem conicU_div_one_add_conicV (h2 : (2 : K) ≠ 0) (t : K)
    (hd : 1 + t ^ 2 ≠ 0) : conicU t / (1 + conicV t) = t := by
  rw [one_add_conicV t hd]
  unfold conicU
  field_simp [hd, h2]

private theorem conic_inverse (h2 : (2 : K) ≠ 0) {u v : K}
    (huv : u ^ 2 + v ^ 2 = 1) (hv : 1 + v ≠ 0) :
    let t := u / (1 + v)
    1 + t ^ 2 ≠ 0 ∧ conicU t = u ∧ conicV t = v := by
  dsimp only
  have hd : 1 + (u / (1 + v)) ^ 2 = 2 / (1 + v) := by
    field_simp [hv]
    linear_combination huv
  refine ⟨hd ▸ div_ne_zero h2 hv, ?_, ?_⟩
  · rw [conicU, hd]
    field_simp [hv, h2]
  · rw [conicV, hd]
    field_simp [hv, h2]
    linear_combination -huv

private abbrev SquareRoot (a : K) := {u : K // u ^ 2 = a}

private def conicFibreEquivSquareRoots (h2 : (2 : K) ≠ 0) {l : K} (h0 : l ≠ 0) :
    {t : K // 1 + t ^ 2 ≠ 0 ∧ conicLegendreValue t = l} ≃
      SquareRoot l × SquareRoot (1 - l) := by
  classical
  refine Equiv.ofBijective (fun t ↦
    (⟨conicU t.val, t.property.2⟩,
      ⟨conicV t.val, (conicV_sq t.val t.property.1).trans (congrArg (1 - ·) t.property.2)⟩)) ?_
  constructor
  · intro s t h
    have hu := congrArg (fun z : SquareRoot l × SquareRoot (1 - l) ↦ z.1.val) h
    have hv := congrArg (fun z : SquareRoot l × SquareRoot (1 - l) ↦ z.2.val) h
    change conicU s.val = conicU t.val at hu
    change conicV s.val = conicV t.val at hv
    apply Subtype.ext
    rw [← conicU_div_one_add_conicV h2 s.val s.property.1, hu, hv,
      conicU_div_one_add_conicV h2 t.val t.property.1]
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have huv : u ^ 2 + v ^ 2 = 1 := by rw [hu, hv]; ring
    have hv' : 1 + v ≠ 0 := by
      intro h
      have hv'' : v = -1 := by linear_combination h
      rw [hv''] at hv
      apply h0
      linear_combination hv
    obtain ⟨hd, hu', hv'⟩ := conic_inverse h2 huv hv'
    let t := u / (1 + v)
    refine ⟨⟨t, hd, ?_⟩, Prod.ext (Subtype.ext hu') (Subtype.ext hv')⟩
    change conicU t ^ 2 = l
    rw [hu', hu]

variable [IsAlgClosed K]

private def squareRootEquivBool (h2 : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0) :
    SquareRoot a ≃ Bool := by
  classical
  let rootExists : ∃ u : K, u ^ 2 = a := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
  let u := Classical.choose rootExists
  have hu : u ^ 2 = a := Classical.choose_spec rootExists
  have hu0 : u ≠ 0 := fun h ↦ ha (by simpa [h] using hu.symm)
  have huneq : u ≠ -u := by
    intro h
    apply mul_ne_zero h2 hu0
    linear_combination h
  let root : Bool → SquareRoot a := fun b ↦
    if b then ⟨u, hu⟩ else ⟨-u, (neg_sq _).trans hu⟩
  apply Equiv.symm (Equiv.ofBijective root ?_)
  constructor
  · intro b c h
    have hv := congrArg Subtype.val h
    cases b <;> cases c <;> simp_all [root]
  · intro w
    rcases eq_or_eq_neg_of_sq_eq_sq w.val u (w.property.trans hu.symm) with h | h
    · exact ⟨true, Subtype.ext h.symm⟩
    · exact ⟨false, Subtype.ext h.symm⟩

/-- Over every smooth Legendre parameter there are precisely four finite conic parameters. -/
def conicFibreEquivBoolPair (h2 : (2 : K) ≠ 0) {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    {t : K // 1 + t ^ 2 ≠ 0 ∧ conicLegendreValue t = l} ≃ Bool × Bool :=
  (conicFibreEquivSquareRoots h2 h0).trans
    (Equiv.prodCongr (squareRootEquivBool h2 h0)
      (squareRootEquivBool h2 (sub_ne_zero.mpr h1.symm)))

variable {p m : ℕ} [CharP K p] [Fact p.Prime]

private abbrev ConicDeuringRoot (K : Type*) [Field K] (m : ℕ) :=
  {l : K // (deuringPolynomial K m).eval l = 0}

omit [IsAlgClosed K] in
private theorem deuringRoot_ne_zero (l : ConicDeuringRoot K m) : l.val ≠ 0 := by
  intro h
  have hl := l.property
  rw [h, deuringPolynomial_eval_zero] at hl
  exact one_ne_zero hl

omit [IsAlgClosed K] in
private theorem deuringRoot_ne_one (hm : 2 * m < p) (l : ConicDeuringRoot K m) :
    l.val ≠ 1 := by
  intro h
  have hl := l.property
  rw [h] at hl
  exact deuringPolynomial_eval_one_ne_zero (Fact.out : p.Prime) hm hl

/-- A supersingular conic parameter amounts to a geometric Deuring root and
an independent choice of sign for each conic coordinate. -/
def supersingularConicEquivDeuringSigns (hp : p = 2 * m + 1) (h2 : (2 : K) ≠ 0) :
    SupersingularConicParameter K p ≃
      {l : K // (deuringPolynomial K m).eval l = 0} × (Bool × Bool) := by
  have hm : 2 * m < p := by omega
  let F := fun l : ConicDeuringRoot K m ↦
    {t : K // 1 + t ^ 2 ≠ 0 ∧ conicLegendreValue t = l.val}
  let toRoot : SupersingularConicParameter K p → Σ l, F l := fun t ↦ by
    let l := conicLegendreValue t.val.val
    letI : (legendre l).IsElliptic :=
      (isElliptic_legendre_iff_ne_zero l h2).mpr t.val.property.2
    exact ⟨⟨l, (legendre_supersingular_iff_deuring_root hp h2 l).mp t.property⟩,
      ⟨t.val.val, t.val.property.1, rfl⟩⟩
  let fromRoot : (Σ l, F l) → SupersingularConicParameter K p := fun ⟨l, t⟩ ↦ by
    have h0 := deuringRoot_ne_zero l
    have h1 := deuringRoot_ne_one hm l
    letI : (legendre l.val).IsElliptic :=
      (isElliptic_legendre_iff_ne_zero l.val h2).mpr ⟨h0, h1⟩
    refine ⟨⟨t.val, t.property.1, ?_, ?_⟩, ?_⟩
    · rw [t.property.2]; exact h0
    · rw [t.property.2]; exact h1
    · change (legendre (conicLegendreValue t.val)).IsSupersingular p
      rw [t.property.2]
      exact (legendre_supersingular_iff_deuring_root hp h2 l.val).mpr l.property
  refine (Equiv.mk toRoot fromRoot ?_ ?_).trans
    ((Equiv.sigmaCongrRight fun l : ConicDeuringRoot K m ↦
      conicFibreEquivBoolPair h2 (deuringRoot_ne_zero l) (deuringRoot_ne_one hm l)).trans
        (Equiv.sigmaEquivProd _ _))
  · intro t
    rfl
  · rintro ⟨⟨l, hl⟩, ⟨t, ht, he⟩⟩
    dsimp only at he
    subst l
    rfl

/-- The smooth level-four conic family has `2 * (p - 1)` geometric supersingular parameters. -/
theorem card_supersingularConicParameter (hp : p = 2 * m + 1) (h2 : (2 : K) ≠ 0) :
    Nat.card (SupersingularConicParameter K p) = 2 * (p - 1) := by
  rw [Nat.card_congr (supersingularConicEquivDeuringSigns hp h2), Nat.card_prod, Nat.card_prod,
    card_deuringRoots (Fact.out : p.Prime) (show 2 * m < p by omega)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

/-- The count in any algebraically closed field of odd prime characteristic. -/
theorem card_supersingularConicParameter_of_ne_two (hp2 : p ≠ 2) :
    Nat.card (SupersingularConicParameter K p) = 2 * (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have hp' := hp.eq_two_or_odd.resolve_left hp2
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using hz)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    exact hp2 (le_antisymm hle hp.two_le)
  exact card_supersingularConicParameter (m := p / 2) (by omega) h2

/-- The geometric supersingular locus of the smooth conic parameter line is finite. -/
theorem finite_supersingularConicParameter (hp2 : p ≠ 2) :
    Finite (SupersingularConicParameter K p) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_supersingularConicParameter_of_ne_two hp2]
  have hp := (Fact.out : p.Prime).two_le
  omega

#print axioms card_supersingularConicParameter_of_ne_two
#print axioms finite_supersingularConicParameter

end

end IgusaLevelFour
