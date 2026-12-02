import IgusaLevelFourLegendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Normalization

/-! # The square roots detected by full level four on the Legendre curve -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj TauCeti
  TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine

namespace IgusaFourDivision

noncomputable section

attribute [local instance] Classical.decEq

variable {F : Type*} [Field F]

private theorem nonsingularScaledRoot {d l : F} [(scaledLegendre d l).IsElliptic]
    (a : F) (ha : a = 0 ∨ a = d) : (scaledLegendre d l).toAffine.Nonsingular a 0 := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (show (scaledLegendre d l).Δ ≠ 0 from
    (isUnit_Δ _).ne_zero)).mp
  rw [equation_scaledLegendre_iff]
  rcases ha with rfl | rfl <;> simp

private theorem two_nsmul_scaledRoot {d l : F} [(scaledLegendre d l).IsElliptic]
    (a : F) (ha : a = 0 ∨ a = d) :
    2 • Point.some a 0 (nonsingularScaledRoot (l := l) a ha) = 0 := by
  rw [two_nsmul]
  apply Point.add_self_of_Y_eq
  simp [negY, scaledLegendre]

private theorem exists_two_nsmul_prod (x : ZMod 4 × ZMod 4) (hx : 2 • x = 0) :
    ∃ z : ZMod 4 × ZMod 4, 2 • z = x := by
  have scalar (a : ZMod 4) : (2 : ℕ) • a = 0 → ∃ b : ZMod 4, 2 • b = a := by
    revert a
    decide
  obtain ⟨a, ha⟩ := scalar x.1 (congrArg Prod.fst hx)
  obtain ⟨b, hb⟩ := scalar x.2 (congrArg Prod.snd hx)
  exact ⟨(a, b), Prod.ext ha hb⟩

private theorem exists_fullLevelHom {V : WeierstrassCurve F} [V.IsElliptic]
    (h₂ : (2 : F) ≠ 0) {S : Scheme} (f : Spec (.of F) ⟶ S)
    (m : (ModuliProblem.gamma S 4).obj
      (op (EllObj.mk (Spec (.of F)) f V.toEllipticCurveGeom))) :
    ∃ φ : (ZMod 4 × ZMod 4) →+ V.toAffine.Point, Function.Injective φ ∧
      ∀ T : V.toAffine.Point, 4 • T = 0 → ∃ x, φ x = T := by
  let E := EllObj.mk (Spec (.of F)) f V.toEllipticCurveGeom
  let marking := ModuliProblem.gammaEquiv E m
  let e := V.toEllipticCurveGeomPointsMulEquiv
  let φ : (ZMod 4 × ZMod 4) →+ V.toAffine.Point :=
    (e.toMonoidHom.comp marking.val).toAdditive
  have h₄ : (4 : F) ≠ 0 := by simpa [pow_two] using pow_ne_zero 2 h₂
  refine ⟨φ, e.injective.comp (marking.property.injective h₄), fun T hT ↦ ?_⟩
  have hmem : e.symm (Multiplicative.ofAdd T) ∈ marking.val.range := by
    rw [marking.property.range_eq_ker, MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
    apply (V.comp_mulBy_eq_one_iff _ (4 : ℤ)).mpr
    rw [e.apply_symm_apply]
    change (↑(4 : ℕ) : ℤ) • T = 0
    simpa only [natCast_zsmul] using hT
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x.toAdd, (congrArg (fun y ↦ (e y).toAdd) hx).trans (by rw [e.apply_symm_apply]; rfl)⟩

/-- Every rational 2-torsion point has a rational half in the presence of full level four. -/
theorem exists_half_of_fullLevel {V : WeierstrassCurve F} [V.IsElliptic]
    (h₂ : (2 : F) ≠ 0) {S : Scheme} (f : Spec (.of F) ⟶ S)
    (m : (ModuliProblem.gamma S 4).obj
      (op (EllObj.mk (Spec (.of F)) f V.toEllipticCurveGeom)))
    (T : V.toAffine.Point) (hT : 2 • T = 0) :
    ∃ Q : V.toAffine.Point, 2 • Q = T := by
  obtain ⟨φ, hφ, hsurj⟩ := exists_fullLevelHom h₂ f m
  obtain ⟨x, hx⟩ := hsurj T (by
    rw [show (4 : ℕ) = 2 * 2 by decide, ← smul_smul, hT, nsmul_zero])
  have hx₂ : 2 • x = 0 := hφ (by rw [map_nsmul, hx, hT, map_zero])
  obtain ⟨z, hz⟩ := exists_two_nsmul_prod x hx₂
  exact ⟨φ z, by rw [← map_nsmul, hz, hx]⟩

/-- The rational 2-torsion of an elliptic curve with full level four has four elements. -/
theorem card_two_torsion_of_fullLevel {V : WeierstrassCurve F} [V.IsElliptic]
    (h₂ : (2 : F) ≠ 0) {S : Scheme} (f : Spec (.of F) ⟶ S)
    (m : (ModuliProblem.gamma S 4).obj
      (op (EllObj.mk (Spec (.of F)) f V.toEllipticCurveGeom))) :
    Nat.card (nsmulAddMonoidHom (α := V.toAffine.Point) 2).ker = 4 := by
  obtain ⟨φ, hφ, hsurj⟩ := exists_fullLevelHom h₂ f m
  have hker (x : ZMod 4 × ZMod 4) : 2 • φ x = 0 ↔ 2 • x = 0 := by
    rw [← map_nsmul, ← map_zero φ, hφ.eq_iff]
  let g (x : {x : ZMod 4 × ZMod 4 // 2 • x = 0}) :
      {T : V.toAffine.Point // 2 • T = 0} := ⟨φ x, (hker x).mpr x.property⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h ↦ Subtype.ext (hφ (congrArg Subtype.val h)), ?_⟩
    rintro ⟨T, hT⟩
    obtain ⟨x, hx⟩ := hsurj T (by
      rw [show (4 : ℕ) = 2 * 2 by decide, ← smul_smul, hT, nsmul_zero])
    exact ⟨⟨x, (hker x).mp (hx ▸ hT)⟩, Subtype.ext hx⟩
  change Nat.card {T : V.toAffine.Point // 2 • T = 0} = 4
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card]
  decide

/-- Divisibility of rational 2-torsion by two on a scaled Legendre curve forces both
complementary parameters to be squares. -/
theorem parameter_squares_of_halves {d l : F} [(scaledLegendre d l).IsElliptic] (hd : d ≠ 0)
    (halves : ∀ T : (scaledLegendre d l).toAffine.Point, 2 • T = 0 →
      ∃ Q : (scaledLegendre d l).toAffine.Point, 2 • Q = T) :
    IsSquare l ∧ IsSquare (1 - l) := by
  have h₀ := halves _ (two_nsmul_scaledRoot (l := l) 0 (Or.inl rfl))
  have h₁ := halves _ (two_nsmul_scaledRoot (l := l) d (Or.inr rfl))
  have s₀ := (scaledLegendre_halving_iff_squares (nonsingularScaledRoot (l := l) 0 (Or.inl rfl))).mp h₀
  have s₁ := (scaledLegendre_halving_iff_squares (nonsingularScaledRoot (l := l) d (Or.inr rfl))).mp h₁
  constructor
  · have c := s₀.2.2.div s₀.2.1
    rwa [zero_sub, zero_sub, neg_div_neg_eq, mul_div_cancel_left₀ _ hd] at c
  · have c := s₁.2.2.div s₁.1
    rwa [← mul_one_sub, mul_div_cancel_left₀ _ hd] at c

/-- Full level four gives a Legendre parameter whose value and complement are squares and whose
Legendre j-formula is the j-invariant of the original elliptic curve. -/
theorem exists_parameter_squares_j_of_fullLevel {V : WeierstrassCurve F} [V.IsElliptic]
    (h₂ : (2 : F) ≠ 0) {S : Scheme} (f : Spec (.of F) ⟶ S)
    (m : (ModuliProblem.gamma S 4).obj
      (op (EllObj.mk (Spec (.of F)) f V.toEllipticCurveGeom))) :
    ∃ l : F, l ≠ 0 ∧ l ≠ 1 ∧ IsSquare l ∧ IsSquare (1 - l) ∧
      V.j = 256 * (l^2 - l + 1)^3 / (l^2 * (1 - l)^2) := by
  obtain ⟨C, d, l, hd, hl₀, hl₁, hC⟩ :=
    V.exists_scaledLegendre_of_full_two_torsion (card_two_torsion_of_fullLevel h₂ f m)
  have ih : (scaledLegendre d l).IsElliptic :=
    (isElliptic_scaledLegendre_iff_ne_zero d l h₂).mpr ⟨hd, hl₀, hl₁⟩
  have carry (V' : WeierstrassCurve F) [V'.IsElliptic] (e' : V' = C • V) :
      V'.j = V.j ∧ ∀ T : V'.toAffine.Point, 2 • T = 0 →
        ∃ Q : V'.toAffine.Point, 2 • Q = T := by
    subst V'
    refine ⟨variableChange_j V C, fun T hT ↦ ?_⟩
    let e := Point.addEquivVariableChange V C
    obtain ⟨Q, hQ⟩ := exists_half_of_fullLevel h₂ f m (e T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨e.symm Q, e.injective (by rw [map_nsmul, e.apply_symm_apply, hQ])⟩
  obtain ⟨hJ, hhalves⟩ := carry (scaledLegendre d l) hC.symm
  obtain ⟨h₀, h₁⟩ := parameter_squares_of_halves hd hhalves
  exact ⟨l, hl₀, hl₁, h₀, h₁, hJ.symm.trans (scaledLegendre_j d l)⟩

section Legendre

variable {l : F} [(scaledLegendre 1 l).IsElliptic]

private abbrev W (l : F) := scaledLegendre 1 l

/-- The two fixed nonzero 2-torsion points of the Legendre equation used in the level-four cover. -/
def root (a : F) (ha : a = 0 ∨ a = 1) : (W l).toAffine.Point :=
  .some a 0 (nonsingularScaledRoot a ha)

/-- On a Legendre curve with full level four, the two complementary parameters are squares. -/
theorem parameter_squares_of_fullLevel
    (h₂ : (2 : F) ≠ 0) {S : Scheme} (f : Spec (.of F) ⟶ S)
    (m : (ModuliProblem.gamma S 4).obj
      (op (EllObj.mk (Spec (.of F)) f (W l).toEllipticCurveGeom))) :
    IsSquare l ∧ IsSquare (1 - l) :=
  parameter_squares_of_halves one_ne_zero (exists_half_of_fullLevel h₂ f m)

/-- The shifted x-coordinate of a half of either Legendre point squares to the corresponding
parameter. This description uses only the coordinate invariant under negation. -/
theorem square_of_half_x {a x y : F} (ha : a = 0 ∨ a = 1)
    (hxy : (W l).toAffine.Nonsingular x y)
    (h : 2 • (Point.some x y hxy) = root (l := l) a ha) :
    (x - a)^2 = if a = 0 then l else 1 - l := by
  have hn : y ≠ (W l).toAffine.negY x y := by
    intro hy
    rw [two_nsmul, Point.add_self_of_Y_eq hy, root] at h
    exact (Point.some_ne_zero _ h.symm)
  have hd := ((W l).toAffine.den_duplication_eq_zero_iff hxy.1).not.mpr hn
  have hx := congrArg (fun P : (W l).toAffine.Point ↦ P.xRep 0)
    ((two_nsmul (Point.some x y hxy)).symm.trans h)
  rw [Point.xRep_add_self_of_Y_ne hxy hn, root, Point.xRep_some] at hx
  change _ / _ = a at hx
  have he := (div_eq_iff hd).mp hx
  have hs : ((x - a)^2 - (if a = 0 then l else 1 - l))^2 = 0 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, W, scaledLegendre] at he
    rcases ha with rfl | rfl
    · simp only [sub_zero, ite_true]
      linear_combination he
    · simp only [one_ne_zero, ite_false]
      linear_combination he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

/-- If two halves have x-coordinates in the ground field, their sign classes already recover
both square roots, even when the points themselves are only defined over an extension. -/
theorem parameter_squares_of_half_x {K : Type*} [Field K] [Algebra K F] {t x₀ x₁ : K}
    (ht : algebraMap K F t = l) {y₀ y₁ : F}
    (h₀ : (W l).toAffine.Nonsingular (algebraMap K F x₀) y₀)
    (h₁ : (W l).toAffine.Nonsingular (algebraMap K F x₁) y₁)
    (e₀ : 2 • Point.some (algebraMap K F x₀) y₀ h₀ = root (l := l) 0 (Or.inl rfl))
    (e₁ : 2 • Point.some (algebraMap K F x₁) y₁ h₁ = root (l := l) 1 (Or.inr rfl)) :
    IsSquare t ∧ IsSquare (1 - t) := by
  have sq₀ := square_of_half_x (Or.inl rfl) h₀ e₀
  have sq₁ := square_of_half_x (Or.inr rfl) h₁ e₁
  refine ⟨⟨x₀, ?_⟩, ⟨x₁ - 1, ?_⟩⟩
  · apply (algebraMap K F).injective
    simpa [pow_two, ht] using sq₀.symm
  · apply (algebraMap K F).injective
    simpa [pow_two, ht] using sq₁.symm

end Legendre

#print axioms exists_parameter_squares_j_of_fullLevel
#print axioms parameter_squares_of_fullLevel
#print axioms parameter_squares_of_half_x

end

end IgusaFourDivision
