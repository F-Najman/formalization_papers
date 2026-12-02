import TateCuspPointedAutomorphisms

/-! # Sign rigidity at the ordinary cusp in residue characteristic two -/

open AlgebraicGeometry CategoryTheory IsLocalRing WeierstrassCurve Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

universe u

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

section Sign

variable [IsLocalRing R]

private theorem ordinary_a₁_isUnit (h2 : residue R (2 : R) = 0) (hc4 : IsUnit W.c₄) :
    IsUnit W.a₁ := by
  apply (residue_ne_zero_iff_isUnit _).mp
  intro h
  have h2' : (2 : ResidueField R) = 0 := by simpa only [map_ofNat] using h2
  have h4 : (4 : ResidueField R) = 0 := by linear_combination 2 * h2'
  have h24 : (24 : ResidueField R) = 0 := by linear_combination 12 * h2'
  apply (hc4.map (residue R)).ne_zero
  simp [c₄, b₂, map_ofNat, h, h4, h24]

private theorem ordinary_three_isUnit (h2 : residue R (2 : R) = 0) : IsUnit (3 : R) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  have h2' : (2 : ResidueField R) = 0 := by simpa only [map_ofNat] using h2
  have h3 : (3 : ResidueField R) = 1 := by linear_combination h2'
  simpa only [map_ofNat, h3] using (one_ne_zero : (1 : ResidueField R) ≠ 0)

omit [IsLocalRing R] in
private theorem ordinary_scale_sq (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆)
    {C : VariableChange R} (hC : C • W = W) : (C.u : R) ^ 2 = 1 := by
  have h4 : (↑(C.u⁻¹) : R) ^ 4 = 1 := by
    apply hc4.mul_right_cancel
    simpa only [variableChange_c₄, one_mul] using congrArg WeierstrassCurve.c₄ hC
  have h6 : (↑(C.u⁻¹) : R) ^ 6 = 1 := by
    apply hc6.mul_right_cancel
    simpa only [variableChange_c₆, one_mul] using congrArg WeierstrassCurve.c₆ hC
  have hsq : (↑(C.u⁻¹) : R) ^ 2 = 1 := by
    linear_combination h6 - (↑(C.u⁻¹) : R) ^ 2 * h4
  have h := pow_mul_pow_eq_one 2 C.u.mul_inv
  rw [hsq, mul_one] at h
  exact h

private theorem residue_sign_parameter (h2 : residue R (2 : R) = 0)
    (ha : IsUnit W.a₁) (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆)
    {C : VariableChange R} (hC : C • W = W) :
    residue R C.s = 0 ∨ residue R C.s = -(residue R W.a₁) := by
  have hu := ordinary_scale_sq W hc4 hc6 hC
  let u := (C.u : R)
  have hnormal (m : ℕ) {a b : R} (e : (↑(C.u⁻¹) : R)^m * a = b) : a = u^m * b := by
    rw [← e, ← mul_assoc, ← mul_pow]
    simp [u]
  have h₁ := hnormal 1
    (by simpa only [variableChange_a₁, pow_one] using (congrArg WeierstrassCurve.a₁ hC))
  have h₂ := hnormal 2 (by simpa only [variableChange_a₂] using congrArg WeierstrassCurve.a₂ hC)
  have h₃ := hnormal 3 (by simpa only [variableChange_a₃] using congrArg WeierstrassCurve.a₃ hC)
  dsimp only [u] at h₁ h₂ h₃
  have hu3 : (C.u : R) ^ 3 = C.u := by rw [pow_succ, hu, one_mul]
  simp only [pow_one, hu, hu3, one_mul] at h₁ h₂ h₃
  have h2' : (2 : ResidueField R) = 0 := by simpa only [map_ofNat] using h2
  have hau : IsUnit (residue R W.a₁) := ha.map (residue R)
  have hu' : residue R (C.u : R) = 1 := by
    apply hau.mul_right_cancel
    simpa only [map_add, map_mul, map_ofNat, h2', zero_mul, add_zero, one_mul] using
      (congrArg (residue R) h₁).symm
  have hr : residue R C.r = 0 := by
    apply hau.mul_right_cancel
    have e := congrArg (residue R) h₃
    simp only [map_add, map_mul, hu', map_ofNat, h2', zero_mul, add_zero, one_mul, zero_mul] at e
    linear_combination e
  have hs : residue R C.s * (residue R W.a₁ + residue R C.s) = 0 := by
    have e := congrArg (residue R) h₂
    simp only [map_add, map_sub, map_mul, map_pow, hr, mul_zero, add_zero] at e
    linear_combination -e
  rcases mul_eq_zero.mp hs with hs | hs
  · exact .inl hs
  · exact .inr (eq_neg_of_add_eq_zero_right hs)

private theorem ordinary_variableChange_eq_one_of_residue_s_zero
    (h2 : residue R (2 : R) = 0) (ha : IsUnit W.a₁) (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆)
    {C : VariableChange R} (hC : C • W = W) (hs : residue R C.s = 0) : C = 1 := by
  have hu := ordinary_scale_sq W hc4 hc6 hC
  let u := (C.u : R)
  have hnormal (m : ℕ) {a b : R} (e : (↑(C.u⁻¹) : R)^m * a = b) : a = u^m * b := by
    rw [← e, ← mul_assoc, ← mul_pow]
    simp [u]
  have e₁ := hnormal 1 (by simpa only [variableChange_a₁, pow_one] using congrArg WeierstrassCurve.a₁ hC)
  have e₂ := hnormal 2 (by simpa only [variableChange_a₂] using congrArg WeierstrassCurve.a₂ hC)
  have e₃ := hnormal 3 (by simpa only [variableChange_a₃] using congrArg WeierstrassCurve.a₃ hC)
  have e₄ := hnormal 4 (by simpa only [variableChange_a₄] using congrArg WeierstrassCurve.a₄ hC)
  dsimp only [u] at e₁ e₂ e₃ e₄
  have hu3 : (C.u : R) ^ 3 = C.u := by rw [pow_succ, hu, one_mul]
  have hu4 : (C.u : R) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hu, one_pow]
  simp only [pow_one, hu, hu3, hu4, one_mul] at e₁ e₂ e₃ e₄
  let a := W.a₁ + 2 * C.s
  let b := 2 * W.a₂ - C.s * W.a₁ + 3 * C.r
  let D := a * W.a₁^2 * (W.a₁ + C.s) - 6 * a * W.a₃ - 6 * W.a₁ * W.a₃
    + 2 * W.a₁ * (W.a₁ + C.s) * b
  have hD : C.s * D = 0 := by
    dsimp [D, a, b]
    linear_combination 3 * W.a₁ * (W.a₁ + 2 * C.s) * e₃
      - 3 * (W.a₁ + 2 * C.s) * W.a₃ * e₁ + 6 * W.a₁ * e₄
      - ((W.a₁ + 2 * C.s) * W.a₁^2 + 2 * W.a₁ * (2 * W.a₂ - C.s * W.a₁ + 3 * C.r)) * e₂
  have h2' : (2 : ResidueField R) = 0 := by simpa only [map_ofNat] using h2
  have h6 : (6 : ResidueField R) = 0 := by linear_combination 3 * h2'
  have hDu : IsUnit D := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hne := (ha.map (residue R)).ne_zero
    simp [D, a, b, map_ofNat, hs, h2', h6, hne]
  have hs0 : C.s = 0 := hDu.mul_right_cancel (hD.trans (zero_mul D).symm)
  have hu0 : C.u = 1 := Units.ext (ha.mul_right_cancel (by simpa [hs0] using e₁.symm))
  have hr0 : C.r = 0 := by
    apply (ordinary_three_isUnit h2).mul_left_cancel
    rw [hs0] at e₂
    linear_combination e₂
  have ht0 : C.t = 0 := by
    apply ha.mul_right_cancel
    rw [hs0, hr0] at e₄
    linear_combination -e₄
  exact VariableChange.ext hu0 hr0 hs0 ht0

/-- At the ordinary cusp in residue characteristic two, the automorphism group of a local
Weierstrass equation consists of the identity and the sign change. -/
theorem variableChange_eq_one_or_neg_of_residue_two_zero
    (h2 : residue R (2 : R) = 0) (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆)
    {C : VariableChange R} (hC : C • W = W) : C = 1 ∨ C = W.negVariableChange := by
  have ha := ordinary_a₁_isUnit W h2 hc4
  rcases residue_sign_parameter W h2 ha hc4 hc6 hC with hs | hs
  · exact .inl (ordinary_variableChange_eq_one_of_residue_s_zero W h2 ha hc4 hc6 hC hs)
  · have hd : (C * W.negVariableChange) • W = W := by simp [mul_smul, hC]
    have hds : residue R (C * W.negVariableChange).s = 0 := by
      change residue R ((-1 : R) * C.s + -W.a₁) = 0
      simp [hs]
    have he := ordinary_variableChange_eq_one_of_residue_s_zero W h2 ha hc4 hc6 hd hds
    right
    calc
      C = (C * W.negVariableChange) * W.negVariableChange := by simp [mul_assoc]
      _ = W.negVariableChange := by rw [he, one_mul]

/-- At the ordinary cusp in residue characteristic two, an automorphism of the pointed
projective Weierstrass scheme is the identity or group negation. -/
theorem pointedProjModel_aut_eq_id_or_neg_of_residue_two_zero
    (h2 : residue R (2 : R) = 0) (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆)
    (e : W.projModel ≅ W.projModel)
    (hover : e.hom ≫ W.projModelOver = W.projModelOver)
    (hzero : W.projModelZero ≫ e.hom = W.projModelZero) :
    e.hom = 𝟙 _ ∨ e.hom = W.projModelNeg := by
  obtain ⟨C, ⟨hC, he⟩, -⟩ :=
    WeierstrassCurve.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e hover hzero
  rcases variableChange_eq_one_or_neg_of_residue_two_zero W h2 hc4 hc6 hC with rfl | rfl
  · exact .inl (he.trans ((W.eqToHom_comp_projModelVariableChangeIso_hom_eq_id_iff hC).2 rfl))
  · exact .inr (he.trans (by rfl))


end Sign

private theorem ordinary_a₆_eq_of_coeffs_of_Δ [IsLocalRing R] (V : WeierstrassCurve R)
    (h2 : residue R (2 : R) = 0) (ha : IsUnit V.a₁)
    (h₁ : W.a₁ = V.a₁) (h₂ : W.a₂ = V.a₂) (h₃ : W.a₃ = V.a₃) (h₄ : W.a₄ = V.a₄)
    (hΔ : W.Δ = V.Δ) : W.a₆ = V.a₆ := by
  let L := -V.b₂ ^ 3 - 108 * (W.b₆ + V.b₆) + 36 * V.b₂ * V.b₄
  have hL : (W.a₆ - V.a₆) * L = W.Δ - V.Δ := by
    simp only [L, Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄]
    ring
  have h2' : (2 : ResidueField R) = 0 := by simpa only [map_ofNat] using h2
  have h4 : (4 : ResidueField R) = 0 := by linear_combination 2 * h2'
  have h108 : (108 : ResidueField R) = 0 := by linear_combination 54 * h2'
  have h36 : (36 : ResidueField R) = 0 := by linear_combination 18 * h2'
  have hLu : IsUnit L := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hne := (ha.map (residue R)).ne_zero
    simp [L, b₂, map_ofNat, h4, h108, h36, hne]
  rw [hΔ, sub_self] at hL
  exact sub_eq_zero.mp (hLu.mul_right_cancel (hL.trans (zero_mul L).symm))

private theorem j_mul_discriminant (V : WeierstrassCurve R) [V.IsElliptic] :
    V.j * V.Δ = V.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, ← V.coe_Δ', mul_right_comm, Units.inv_mul, one_mul]

private theorem ordinary_c₄_isUnit (V : WeierstrassCurve R) [V.IsElliptic]
    (hj : IsUnit V.j) : IsUnit V.c₄ := by
  rw [WeierstrassCurve.j] at hj
  exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp ((V.Δ'⁻¹.isUnit_units_mul _).mp hj)

private theorem ordinary_c₆_isUnit (V : WeierstrassCurve R) [V.IsElliptic]
    (hj : IsUnit (V.j - 1728)) : IsUnit V.c₆ := by
  have h : V.c₆ ^ 2 = (V.j - 1728) * V.Δ := by
    linear_combination V.c_relation - j_mul_discriminant V
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (by rw [h]; exact hj.mul V.isUnit_Δ)

set_option maxHeartbeats 900000 in
/-- Ordinary Weierstrass equations with the same j over a strictly Henselian local ring
of residue characteristic two differ by an admissible coordinate change. -/
theorem exists_variableChange_of_j_eq_of_residue_two_zero
    [IsStrictlyHenselianLocalRing R] [W.IsElliptic] (V : WeierstrassCurve R) [V.IsElliptic]
    (h2 : residue R (2 : R) = 0) (hJ : W.j = V.j) (hj : IsUnit V.j) :
    ∃ C : VariableChange R, C • W = V := by
  have hW₁ := ordinary_a₁_isUnit W h2 (ordinary_c₄_isUnit W (by rwa [hJ]))
  have hV₁ := ordinary_a₁_isUnit V h2 (ordinary_c₄_isUnit V hj)
  obtain ⟨av, hav⟩ := hV₁
  obtain ⟨three, hthree⟩ := ordinary_three_isUnit h2
  let L : R[X] := C W.a₁ + C (2 : R) * X
  let U : R[X] := C (↑av⁻¹ : R) * L
  let P : R[X] := C (↑three⁻¹ : R) * (U^2 * C V.a₂ - C W.a₂ + X * C W.a₁ + X^2)
  let Q : R[X] := C W.a₄ - X * C W.a₃ + C (2 : R) * P * C W.a₂ - P * X * C W.a₁
    + C (3 : R) * P^2 - U^4 * C V.a₄
  let F : R[X] := L * (C W.a₃ + P * C W.a₁ - U^3 * C V.a₃) + C (2 : R) * Q
  let a := residue R W.a₁
  let i := residue R (↑three⁻¹ : R)
  let u₀ := residue R (↑av⁻¹ : R) * a
  let A := a^2 * i
  let B := a^3 * i
  let D := a * (residue R W.a₃ + i * (u₀^2 * residue R V.a₂ - residue R W.a₂) * a
      - u₀^3 * residue R V.a₃)
  have h2' : (2 : ResidueField R) = 0 := by simpa only [map_ofNat] using h2
  have hb : B ≠ 0 := mul_ne_zero (pow_ne_zero _ (hW₁.map (residue R)).ne_zero)
    ((three⁻¹.isUnit).map (residue R)).ne_zero
  have hf : F.map (residue R) = C A * X^2 + C B * X + C D := by
    simp only [F, U, P, L, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, h2, C_0, zero_mul,
      add_zero, A, B, D, u₀, a, i, map_mul, map_pow, map_add, map_sub]
    ring
  have : IsSepClosed (ResidueField R) := IsStrictlyHenselianLocalRing.isSepClosed_residueField
  obtain ⟨s₀, hs₀⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    (n := 2) A B D (by simpa only [Nat.cast_ofNat] using h2') (by decide) hb
  obtain ⟨s₁, h₁⟩ := IsLocalRing.residue_surjective (R := R) s₀
  have hmem : F.eval s₁ ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    rw [← eval_map_apply, h₁, hf]
    simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X] using hs₀
  have hder : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (F.derivative.eval s₁)) := by
    change IsUnit (residue R (F.derivative.eval s₁))
    rw [← eval_map_apply, ← derivative_map, hf]
    simpa only [derivative_add, derivative_C_mul, derivative_X_sq, derivative_X, derivative_C,
      eval_add, eval_mul, eval_C, eval_X, h2', zero_mul, mul_zero, zero_add, add_zero, mul_one]
      using hb.isUnit
  obtain ⟨s, hs, _⟩ := F.exists_isRoot_sub_mem hmem hder
  let l := W.a₁ + 2 * s
  have hlu : IsUnit l := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [l, map_add, map_mul, h2, zero_mul, add_zero] using
      (hW₁.map (residue R)).ne_zero
  let lu := hlu.unit
  let u := av⁻¹ * lu
  let r := P.eval s
  let t := (↑lu⁻¹ : R) * Q.eval s
  have hl : (lu : R) = l := hlu.unit_spec
  have hU : U.eval s = (u : R) := by simp [U, L, u, hl, l]
  have hL : L.eval s = l := by simp [L, l]
  have e₁ : W.a₁ + 2*s = (u : R) * V.a₁ := by
    change l = _
    rw [← hav, ← hl, ← Units.val_mul]
    exact congrArg Units.val (by simp [u, mul_comm])
  have hr : 3 * r = (u : R)^2 * V.a₂ - W.a₂ + s * W.a₁ + s^2 := by
    have hr' : r = (↑three⁻¹ : R) *
       ((u : R)^2 * V.a₂ - W.a₂ + s * W.a₁ + s^2) := by
      simp only [r, P, eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X, hU]
    rw [hr', ← hthree, ← mul_assoc, Units.mul_inv, one_mul]
  have e₂ : W.a₂ - s * W.a₁ + 3*r - s^2 = (u : R)^2 * V.a₂ := by
    linear_combination hr
  have hQ : Q.eval s = W.a₄ - s * W.a₃ + 2*r*W.a₂ - r*s*W.a₁
      + 3*r^2 - (u : R)^4 * V.a₄ := by
    simp only [Q, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, hU, r]
  have ht : l * t = Q.eval s := by
    change l * ((↑lu⁻¹ : R) * Q.eval s) = _
    rw [← hl, ← mul_assoc, Units.mul_inv, one_mul]
  have e₄ : W.a₄ - s*W.a₃ + 2*r*W.a₂ - (t+r*s)*W.a₁ + 3*r^2 - 2*s*t =
      (u : R)^4 * V.a₄ := by
    rw [hQ] at ht
    dsimp [l] at ht
    linear_combination -ht
  have e₃ : W.a₃ + r*W.a₁ + 2*t = (u : R)^3 * V.a₃ := by
    apply hlu.mul_left_cancel
    have hf' := hs.eq_zero
    simp only [F, eval_add, eval_sub, eval_mul, eval_C, eval_pow, hU, hL] at hf'
    linear_combination hf' + 2 * ht
  let T : VariableChange R := ⟨u, r, s, t⟩
  let M := T • W
  have scale (m : ℕ) {x y : R} (e : x = (u : R)^m * y) :
      (↑u⁻¹ : R)^m * x = y := by
    rw [e, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have hm₁ : M.a₁ = V.a₁ := by
    simpa only [M, T, variableChange_a₁, pow_one] using scale 1 (by simpa only [pow_one] using e₁)
  have hm₂ : M.a₂ = V.a₂ := by simpa only [M, T, variableChange_a₂] using scale 2 e₂
  have hm₃ : M.a₃ = V.a₃ := by simpa only [M, T, variableChange_a₃] using scale 3 e₃
  have hm₄ : M.a₄ = V.a₄ := by simpa only [M, T, variableChange_a₄] using scale 4 e₄
  have hm₄' : M.c₄ = V.c₄ := by simp only [c₄, b₂, b₄, hm₁, hm₂, hm₃, hm₄]
  have hj' : M.j = V.j := (variableChange_j W T).trans hJ
  have hΔ : M.Δ = V.Δ := by
    apply hj.mul_left_cancel
    calc
      V.j * M.Δ = M.c₄^3 := hj' ▸ j_mul_discriminant M
      _ = V.c₄^3 := by rw [hm₄']
      _ = V.j * V.Δ := (j_mul_discriminant V).symm
  have hm₆ := ordinary_a₆_eq_of_coeffs_of_Δ M V h2
    (ordinary_a₁_isUnit V h2 (ordinary_c₄_isUnit V hj)) hm₁ hm₂ hm₃ hm₄ hΔ
  exact ⟨T, WeierstrassCurve.ext hm₁ hm₂ hm₃ hm₄ hm₆⟩

section Pointed

open EllipticCurveGeom

private noncomputable abbrev localJ (E : EllipticCurveGeom (Spec (.of R))) : R :=
  (Scheme.ΓSpecIso (.of R)).hom E.j

/-- Two elliptic schemes over a strictly Henselian local ring with the same nonexceptional j
are isomorphic over the base with their zero sections. -/
theorem exists_pointedEllipticIso_of_j_eq
    [IsStrictlyHenselianLocalRing R] (E F : EllipticCurveGeom (Spec (.of R)))
    (hj : E.j = F.j) (hj0 : IsUnit (localJ E)) (hj1728 : IsUnit (localJ E - 1728)) :
    ∃ e : F.carrier ≅ E.carrier,
      e.hom ≫ E.structureMap = F.structureMap ∧ F.zero ≫ e.hom = E.zero := by
  refine exists_pointedEllipticIso_of_weierstrass_comparison E F ?_ hj hj0 hj1728
  intro W V _ _ h h0 h1728
  by_cases h2 : IsUnit (2 : R)
  · exact exists_pointedProjModelIso_of_j_eq_of_two_isUnit W V h2 h h0 h1728
  · have h2' : residue R (2 : R) = 0 := (residue_eq_zero_iff _).2 h2
    obtain ⟨T, rfl⟩ := exists_variableChange_of_j_eq_of_residue_two_zero W V h2' h (h ▸ h0)
    exact ⟨⟨W.projModelVariableChangeIso T, W.projModelVariableChangeIso_hom_projModelOver T,
      W.projModelZero_projModelVariableChangeIso_hom T⟩⟩

/-- A pointed automorphism of an elliptic scheme with nonexceptional j over a local
base is the identity or negation. -/
theorem pointedElliptic_aut_eq_id_or_neg [IsLocalRing R]
    (E : EllipticCurveGeom (Spec (.of R))) (hj0 : IsUnit (localJ E))
    (hj1728 : IsUnit (localJ E - 1728)) (e : E.carrier ≅ E.carrier)
    (ho : e.hom ≫ E.structureMap = E.structureMap) (hz : E.zero ≫ e.hom = E.zero) :
    e.hom = 𝟙 _ ∨ e.hom = E.neg := by
  by_cases h2 : IsUnit (2 : R)
  · exact pointedElliptic_aut_eq_id_or_neg_of_two_isUnit E h2 hj0 hj1728 e ho hz
  · have h2' : residue R (2 : R) = 0 := (residue_eq_zero_iff _).2 h2
    exact pointedElliptic_aut_eq_id_or_neg_of_weierstrass_classification E
      (fun W _ h0 h1728 ↦ pointedProjModel_aut_eq_id_or_neg_of_residue_two_zero W h2'
        (ordinary_c₄_isUnit W h0) (ordinary_c₆_isUnit W h1728)) hj0 hj1728 e ho hz

end Pointed

#print axioms variableChange_eq_one_or_neg_of_residue_two_zero
#print axioms pointedProjModel_aut_eq_id_or_neg_of_residue_two_zero
#print axioms exists_variableChange_of_j_eq_of_residue_two_zero
#print axioms exists_pointedEllipticIso_of_j_eq
#print axioms pointedElliptic_aut_eq_id_or_neg

end NajmanSupersingular.YOneModel
