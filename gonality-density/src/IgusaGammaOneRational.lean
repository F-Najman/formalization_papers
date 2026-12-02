import IgusaGammaOneTate
import IgusaTameConnectedYOne

/-! # Rational function fields of the actual fine curves Y₁(7), Y₁(8), and Y₁(9) -/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj Polynomial
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve EllipticCurveGeom
open NajmanSupersingular.YOneModel
attribute [local instance] Classical.decEq

namespace IgusaGammaOne

noncomputable section

variable {K : Type} [Field K]

private theorem j_transcendental_of_polynomial_family
    (W₀ : WeierstrassCurve K[X]) (W : WeierstrassCurve (RatFunc K)) [W.IsElliptic]
    (hm : W₀.map (aeval (RatFunc.X : RatFunc K)).toRingHom = W)
    (hΔ : W₀.Δ.eval 1 = 0) (hc : W₀.c₄.eval 1 = 1) : Transcendental K W.j := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a, ha⟩
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', mul_comm, ← div_eq_mul_inv, div_eq_iff W.isUnit_Δ.ne_zero] at ha
  have hD : W.Δ = aeval (RatFunc.X : RatFunc K) W₀.Δ := by rw [←hm, map_Δ]; rfl
  have hC : W.c₄ = aeval (RatFunc.X : RatFunc K) W₀.c₄ := by rw [←hm, map_c₄]; rfl
  rw [hC,hD] at ha
  have hp : W₀.c₄^3 = C a * W₀.Δ :=
    (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := K))) (by
      simpa only [map_mul, map_pow, aeval_C, RatFunc.algebraMap_eq_C] using ha)
  have he := congrArg (Polynomial.eval (1 : K)) hp
  simp only [eval_mul, eval_pow, eval_C, hΔ, hc, one_pow, mul_zero, one_ne_zero] at he

variable (K)

/-- The nonconstant invariant of the order-seven family. -/
theorem tateSeven_j_transcendental : Transcendental K (tateSeven (RatFunc.X : RatFunc K)).j := by
  apply j_transcendental_of_polynomial_family (tateSeven (X : K[X]))
  · ext <;> simp [tateSeven, scaledTate]
  · simp [tateSeven_discriminant]
  · simp [tateSeven, scaledTate, c₄, b₂, b₄]

/-- The nonconstant invariant of the order-eight family. -/
theorem tateEight_j_transcendental : Transcendental K (tateEight (RatFunc.X : RatFunc K)).j := by
  apply j_transcendental_of_polynomial_family (tateEight (X : K[X]))
  · ext <;> simp [tateEight, scaledTate] <;> simp only [map_ofNat, true_or]
  · simp [tateEight_discriminant]
  · simp [tateEight, scaledTate, c₄, b₂, b₄]

/-- The nonconstant invariant of the order-nine family. -/
theorem tateNine_j_transcendental : Transcendental K (tateNine (RatFunc.X : RatFunc K)).j := by
  apply j_transcendental_of_polynomial_family (tateNine (X : K[X]))
  · ext <;> simp [tateNine, scaledTate]
  · simp [tateNine_discriminant]
  · simp [tateNine, scaledTate, c₄, b₂, b₄]

variable [IsAlgClosed K] (p N : ℕ) [Fact p.Prime] [CharP K p] [NeZero N] (h4 : 4 ≤ N) (hp : ¬ p ∣ N)

include h4 hp in
/-- The fine `Y₁(N)` is integral in good characteristic. -/
theorem yOne_integral : IsIntegral (geometricCurve N K) :=
  IgusaTameConnected.yOne_integral K p N h4 hp

omit [IsAlgClosed K] [Fact p.Prime] in
include h4 hp in
private theorem yOne_smooth : SmoothOfRelativeDimension 1 (structureMap N K) := by
  apply EllObj.smoothOfRelativeDimension_one_yOne_structureMap _ _ _ h4
  intro x
  apply (Spec.natCast_residueField_ne_zero_iff x).mpr
  exact ((CharP.cast_eq_zero_iff K p N).not.mpr hp)

/-- The actual fine moduli scheme has a one-variable function field. -/
theorem yOne_functionField :
    letI := yOne_integral K p N h4 hp
    IsFunctionField K (geometricCurve N K).functionField := by
  let := yOne_integral K p N h4 hp
  let := yOne_smooth K p N h4 hp
  let : LocallyOfFiniteType (geometricCurve N K ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType (structureMap N K))
  exact (isFunctionField_functionField_iff K).mpr
    (by exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension (structureMap N K))

private abbrev F := RatFunc K
private abbrev baseMap : Spec (.of (F K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (F K)))

/-- A rational family with a point of exact order `N` and a nonconstant `j`-invariant
makes the actual geometrically integral fine `Y₁(N)` rational by Lüroth. -/
def rational_of_parametrized_family (W : WeierstrassCurve (F K)) [W.IsElliptic]
    (P : W.toAffine.Point) (hP : addOrderOf P = N) (hj : Transcendental K W.j) :
    letI := yOne_integral K p N h4 hp
    (geometricCurve N K).functionField ≃ₐ[K] RatFunc K := by
  let : IsIntegral (geometricCurve N K) := yOne_integral K p N h4 hp
  let Z := Spec (.of (F K))
  let E := EllObj.mk Z (baseMap K) W.toEllipticCurveGeom
  let e := W.toEllipticCurveGeomPointsMulEquiv.symm
  have ht : E.curve.IsOfNaiveExactOrder (e (Multiplicative.ofAdd P)) N := by
    apply (isOfNaiveExactOrder_iff_orderOf_eq (E := E.curve)).mpr
    change orderOf (e.toMonoidHom (Multiplicative.ofAdd P)) = N
    rw [orderOf_injective e.toMonoidHom e.injective, orderOf_ofAdd_eq_addOrderOf, hP]
  let hrep := EllObj.existsUnique_hom_yOne (X := E) h4 ht
  let g := hrep.exists.choose
  let f : Z ⟶ geometricCurve N K := g.base
  have hOver : f ≫ structureMap N K = baseMap K := g.base_structureMap
  let _ : LocallyOfFiniteType (structureMap N K) := by
    let := yOne_smooth K p N h4 hp
    infer_instance
  let _ : SmoothOfRelativeDimension 1 (structureMap N K) := yOne_smooth K p N h4 hp
  have hd : topologicalKrullDim (geometricCurve N K) ≤ 1 := by
    exact_mod_cast (topologicalKrullDim_eq_of_smoothOfRelativeDimension (structureMap N K)).le
  let U := EllObj.yOne (Spec (.of K)) N
  have hDom : IsDominant f := by
    apply IgusaLevelFour.dominant_of_transcendental_section (structureMap N K) hd f hOver U.curve.j
    change Transcendental K ((Scheme.ΓSpecIso (.of (F K))).hom (g.base.appTop U.curve.j))
    rw [EllipticCurveGeom.appTop_j_of_isPullback g.isPullback g.zero_total]
    change Transcendental K ((Scheme.ΓSpecIso (.of (F K))).hom (W.toEllipticCurveGeom.j))
    rw [WeierstrassCurve.j_toEllipticCurveGeom, Iso.inv_hom_id_apply]
    exact hj
  let _ : Z.Over (Spec (.of K)) := ⟨baseMap K⟩
  let _ : f.IsOver (Spec (.of K)) := ⟨hOver⟩
  let _ : IsDominant f := hDom
  let e₀ := Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion (k := K) (R := F K)
    (Y := Z) (𝟙 Z) (Category.id_comp _) (F K)
  let a := e₀.toAlgHom.comp (f.functionFieldAlgHom K)
  have hn : a.fieldRange ≠ ⊥ := by
    obtain ⟨z,hz⟩ := (yOne_functionField K p N h4 hp).exists_transcendental
    intro h
    have hm : a z ∈ a.fieldRange := ⟨z,rfl⟩
    rw [h, IntermediateField.mem_bot] at hm
    obtain ⟨b,hb⟩ := hm
    exact hz (a.injective ((a.commutes b).trans hb) ▸ isAlgebraic_algebraMap b)
  exact (AlgEquiv.ofInjectiveField a).trans (RatFunc.Luroth.algEquiv hn).symm

/-- In every good prime characteristic, the function field of the actual fine Y₁(7) is K(t). -/
def yOneSeven_rational (hp : ¬ p ∣ 7) :
    letI := yOne_integral K p 7 (by decide) hp
    (geometricCurve 7 K).functionField ≃ₐ[K] RatFunc K :=
  rational_of_parametrized_family K p 7 (by decide) hp (tateSeven RatFunc.X)
    (markedPoint K rfl) (tateSeven_order K) (tateSeven_j_transcendental K)

/-- In every good prime characteristic, the function field of the actual fine Y₁(8) is K(t). -/
def yOneEight_rational (hp : ¬ p ∣ 8) :
    letI := yOne_integral K p 8 (by decide) hp
    (geometricCurve 8 K).functionField ≃ₐ[K] RatFunc K :=
  rational_of_parametrized_family K p 8 (by decide) hp (tateEight RatFunc.X)
    (markedPoint K rfl) (tateEight_order K) (tateEight_j_transcendental K)

/-- In every good prime characteristic, the function field of the actual fine Y₁(9) is K(t). -/
def yOneNine_rational (hp : ¬ p ∣ 9) :
    letI := yOne_integral K p 9 (by decide) hp
    (geometricCurve 9 K).functionField ≃ₐ[K] RatFunc K :=
  rational_of_parametrized_family K p 9 (by decide) hp (tateNine RatFunc.X)
    (markedPoint K rfl) (tateNine_order K) (tateNine_j_transcendental K)

#print axioms yOneSeven_rational
#print axioms yOneEight_rational
#print axioms yOneNine_rational

end
end IgusaGammaOne
