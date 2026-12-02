import IgusaLevelFourJDegree
import TauCeti.FieldTheory.RatFunc.PowerTower

/-! # Recovering the full level-four parameter field from a marked Legendre model -/
open TauCeti Polynomial
open scoped IntermediateField
namespace IgusaLevelFour
noncomputable section

/-- Legendre's rational j expression, including in positive characteristic. -/
def legendreJValue {F : Type*} [Field F] (l : F) : F :=
  256*(l^2-l+1)^3/(l^2*(1-l)^2)

private def lambdaAt {F : Type*} [Field F] (x : F) : F := (2*x/(1+x^2))^2

/-- A smooth Legendre parameter whose two square roots are rational lifts to the
rational level-four parameter over the same field. -/
theorem exists_conic_parameter {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {l : F}
    (hl : l ≠ 0) (ha : IsSquare l) (hb : IsSquare (1-l)) :
    ∃ t : F, 1+t^2 ≠ 0 ∧ (2*t/(1+t^2))^2 = l := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have H : u^2+v^2 = 1 := by linear_combination -hu - hv
  have hn : 1+v ≠ 0 := by
    intro he
    have hh : v = -1 := by linear_combination he
    rw [hh] at hv
    apply hl
    linear_combination -hv
  let t := u/(1+v)
  have he : 1+t^2 = 2/(1+v) := by
    dsimp [t]
    field_simp [hn]
    linear_combination H
  refine ⟨t,he ▸ div_ne_zero h2 hn, ?_⟩
  rw [he]
  have h : 2*t/(2/(1+v)) = u := by dsimp [t]; field_simp [hn,h2]
  rw [h,pow_two,hu]

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

abbrev genericJ := (scaledLegendre 1 (conicParameter K)).j

/-- A subfield of K(t) containing a conic parameter with the same generic j-value
as the original parameter must be the full field. The new parameter can be any sheet. -/
theorem field_eq_top_of_second_parameter (J : IntermediateField K (RatFunc K)) (z : J)
    (hj : legendreJValue (lambdaAt (z : RatFunc K)) = genericJ K) : J = ⊤ := by
  let w : RatFunc K := z
  have ht : Transcendental K w := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c,hc⟩
    apply conic_j_transcendental K
    have he : genericJ K = RatFunc.C (legendreJValue (lambdaAt c)) := by
      rw [← hj]
      change legendreJValue (lambdaAt w) = _
      rw [hc]
      simp only [legendreJValue,lambdaAt,map_div₀,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow]
    change IsAlgebraic K (genericJ K)
    rw [he, ← RatFunc.algebraMap_eq_C]
    exact isAlgebraic_algebraMap _
  let φ := K⟮w⟯.val.comp (RatFunc.algEquivOfTranscendental w ht).toAlgHom
  have hX : φ RatFunc.X = w := RatFunc.algEquivOfTranscendental_X w ht
  have hJ : φ (genericJ K) = genericJ K := by
    change φ (scaledLegendre 1 (conicParameter K)).j = _
    rw [scaledLegendre_j]
    change φ (legendreJValue (lambdaAt (RatFunc.X : RatFunc K))) = _
    rw [← hj]
    change _ = legendreJValue (lambdaAt w)
    simp only [legendreJValue,lambdaAt,map_div₀,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,hX]
  have degree : IntermediateField.relfinrank K⟮genericJ K⟯ K⟮w⟯ = 24 := by
    calc
      _ = IntermediateField.relfinrank (K⟮genericJ K⟯.map φ) (K⟮(RatFunc.X : RatFunc K)⟯.map φ) := by
        simp only [IntermediateField.adjoin_map, Set.image_singleton, hJ, hX]
      _ = 24 := by rw [IntermediateField.relfinrank_map_map, RatFunc.adjoin_X, IntermediateField.relfinrank_top_right, conic_j_degree]
  have hsub : K⟮genericJ K⟯ ≤ K⟮w⟯ := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    rw [← hJ]
    exact ((RatFunc.algEquivOfTranscendental w ht) (genericJ K)).property
  have h := IntermediateField.relfinrank_mul_finrank_top hsub
  rw [degree, conic_j_degree K] at h
  have htop : K⟮w⟯ = ⊤ := by
    apply top_unique
    apply IntermediateField.relfinrank_eq_one_iff.mp
    rw [IntermediateField.relfinrank_top_right]
    omega
  apply top_unique
  rw [← htop]
  exact IntermediateField.adjoin_simple_le_iff.mpr z.property

/-- A Legendre j-expression with rational square roots recovers K(t), even when
the Legendre parameter differs from the original one by an anharmonic substitution. -/
theorem field_eq_top_of_legendre (J : IntermediateField K (RatFunc K)) (l : J)
    (hl : l ≠ 0) (ha : IsSquare l) (hb : IsSquare (1-l))
    (hj : ((legendreJValue l : J) : RatFunc K) = genericJ K) :
    J = ⊤ := by
  have h2 : (2 : J) ≠ 0 := by simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K J)).mpr (NeZero.ne (2 : K))
  obtain ⟨z,_,hz⟩ := exists_conic_parameter (F := J) h2 hl ha hb
  apply field_eq_top_of_second_parameter K J z
  have H : lambdaAt (z : RatFunc K) = (l : RatFunc K) := by
    change (2 * J.val z / (1 + (J.val z)^2))^2 = J.val l
    have H := congrArg (fun x : J => J.val x) hz
    simpa only [map_pow, map_div₀, map_mul, map_one, map_add, map_ofNat] using H
  rw [H]
  exact hj

end
end IgusaLevelFour
