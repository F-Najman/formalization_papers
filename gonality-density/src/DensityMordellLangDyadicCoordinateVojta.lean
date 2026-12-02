import DensityMordellLangCoordinateVojtaReduction
import DensityMordellLangDyadicVojtaGap

/-! # From one projective coordinate and dyadic weights to the ordered gap -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Finset
open CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]
variable {J : AbelianVariety k} {X : Over (Spec (CommRingCat.of k))}

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)
local notation "G" => J.toOver
local notation "Jpt" => (U ⟶ G)

/-- The single-coordinate height bound needs to be established only for
weights that are powers of two. -/
def RationalAbelianDyadicOneCoordinateHeightBound (e : X ⟶ G) (h : Jpt → ℝ) : Prop :=
  ∃ (n C : ℕ) (A b : ℝ), 0 < n ∧ 0 ≤ A ∧ 0 ≤ b ∧
    ∃ V : Set ((∏ᶜ fun _ : Fin (n + 1) ↦ X) : Over B).left,
      IsOpen V ∧ V.Nonempty ∧
        ∀ (p : U ⟶ (∏ᶜ fun _ : Fin (n + 1) ↦ X)) (_ : rationalSectionValue p ∈ V)
          (a : Fin (n + 1) → ℕ) (_ : a (Fin.last n) = 1)
          (_ : ∀ i, ∃ d : ℕ, a i = 2^d)
          (_ : ∀ i : Fin n, (C : ℝ) ≤ (a i.castSucc : ℝ) / (a i.succ : ℝ)),
          ∃ j : Fin (n+1),
            (a j : ℝ)^2 * h (p ≫ Pi.π (fun _ : Fin (n+1) ↦ X) j ≫ e) ≤
            A * rationalAbelianProductHeight h (p ≫ weightedAbelianDifference (fun _ ↦ e) a) +
              b * (∑ i, (a i : ℝ)^2)

private theorem adjacent_sum_bounds {n : ℕ} (hn : 0 < n)
    (s : Fin (n+1) → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ i, s i) ≤ (∑ i : Fin n, (s i.castSucc + s i.succ)) ∧
      (∑ i : Fin n, (s i.castSucc + s i.succ)) ≤ 2 * (∑ i, s i) := by
  rw [sum_add_distrib]
  have hHead := Fin.sum_univ_succ s
  have hTail := Fin.sum_univ_castSucc s
  refine ⟨?_,?_⟩
  · have hz : s 0 ≤ ∑ i : Fin n, s i.castSucc := by
      let i : Fin n := ⟨0,hn⟩
      exact single_le_sum (f := fun j : Fin n ↦ s j.castSucc)
        (fun j _ ↦ hs j.castSucc) (mem_univ i)
    linarith only [hHead,hz]
  · linarith only [hHead,hTail,hs 0,hs (Fin.last n)]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform bounded errors between the input height and the quadratic
height are absorbed by the weighted error term, even when only one
coordinate is controlled and weights are restricted to powers of two. -/
theorem rationalDyadicVojtaHeightLowerBound_of_abelianOneCoordinate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (e : X ⟶ G) (h : Jpt → ℝ) (v : Additive Jpt →+ E)
    (err : ℝ) (hErr : 0 ≤ err)
    (hClose : ∀ t : Jpt, |‖v (Additive.ofMul t)‖^2 - h t| ≤ err)
    (hOne : RationalAbelianDyadicOneCoordinateHeightBound e h) :
    RationalDyadicVojtaHeightLowerBound X (fun x ↦ v (Additive.ofMul (x ≫ e))) := by
  obtain ⟨n,C,A,b,hn,hA,hb,V,hV,hVne,hOne⟩ := hOne
  let K := 2 * ((n : ℝ)+1)^2
  have hK : 0 ≤ K := by positivity
  refine ⟨n,C,2*K*(A+1),2*K*(b+(A+1)*err),hn,by positivity,by positivity,V,hV,hVne,?_⟩
  intro p hp a haEnd haDyadic haRatio
  let w (i : Fin (n+1)) : ℕ := a i.val
  let t (i : Fin (n+1)) : Jpt := p ≫ Pi.π (fun _ : Fin (n+1) ↦ X) i ≫ e
  let u (i : Fin (n+1)) : E := (w i : ℝ) • v (Additive.ofMul (t i))
  let x := finiteTupleExtend (fun i ↦ v (Additive.ofMul (t i)))
  let d := p ≫ weightedAbelianDifference (fun _ ↦ e) w
  let W := ∑ i, (w i : ℝ)^2
  let D := ∑ i : Fin n, ‖u i.succ - u i.castSucc‖^2
  let S := ∑ i, ‖u i‖^2
  have hX (i : Fin (n+1)) : x i.val = v (Additive.ofMul (t i)) := finiteTupleExtend_coe _ i
  have hTerm (i : Fin (n+1)) : ‖u i‖^2 =
      (w i : ℝ)^2 * ‖v (Additive.ofMul (t i))‖^2 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_natCast, mul_pow]
  have hTotal : vojtaWeightedTupleHeight n a x =
      ∑ i : Fin n, (‖u i.castSucc‖^2 + ‖u i.succ‖^2) := by
    rw [vojtaWeightedTupleHeight, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have h₀ : x i.val = v (Additive.ofMul (t i.castSucc)) := hX i.castSucc
    have h₁ : x (i.val+1) = v (Additive.ofMul (t i.succ)) := hX i.succ
    simp only [h₀,h₁,u,w,Fin.val_castSucc,Fin.val_succ]
  have hDiff : vojtaWeightedDifferenceHeight n a x = D := by
    rw [vojtaWeightedDifferenceHeight, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have h₀ : x i.val = v (Additive.ofMul (t i.castSucc)) := hX i.castSucc
    have h₁ : x (i.val+1) = v (Additive.ofMul (t i.succ)) := hX i.succ
    simp only [h₀,h₁,u,w,Fin.val_castSucc,Fin.val_succ,norm_sub_rev]
  have hW : W ≤ vojtaAdjacentWeightSquareSum n a := by
    rw [vojtaAdjacentWeightSquareSum, ← Fin.sum_univ_eq_sum_range]
    exact (adjacent_sum_bounds hn (fun i ↦ (w i : ℝ)^2) (fun _ ↦ sq_nonneg _)).1
  have hWn : (n : ℝ) ≤ W := by
    calc
      (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      _ = ∑ _ : Fin (n+1), (1 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ W := by
        unfold W
        apply sum_le_sum
        intro i _
        obtain ⟨g,hg⟩ := haDyadic i.val (Nat.le_of_lt_succ i.isLt)
        have hi : (1 : ℝ) ≤ w i := by
          change (1 : ℝ) ≤ a i.val
          rw [hg,Nat.cast_pow,Nat.cast_ofNat]
          exact one_le_pow₀ (by norm_num)
        simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ (1 : ℝ)) hi 2
  have hHdiff : rationalAbelianProductHeight h d ≤ D + err * W := by
    have hPair (i : Fin n) : h (d ≫ Pi.π (fun _ : Fin n ↦ G) i) ≤
        ‖u i.succ - u i.castSucc‖^2 + err := by
      let t' := d ≫ Pi.π (fun _ : Fin n ↦ G) i
      have hh := (abs_le.mp (hClose t')).1
      have hD : t' = t i.succ ^ w i.succ / t i.castSucc ^ w i.castSucc := by
        dsimp only [t',d,t]
        rw [Category.assoc, comp_weightedAbelianDifference_π]
      rw [hD,ofMul_div,ofMul_pow,ofMul_pow,map_sub,map_nsmul,map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hh
      change -err ≤ ‖u i.succ - u i.castSucc‖^2 - h _ at hh
      rw [← hD] at hh
      linarith
    calc
      _ ≤ ∑ i : Fin n, (‖u i.succ - u i.castSucc‖^2 + err) :=
        sum_le_sum fun i _ ↦ hPair i
      _ = D + err * n := by simp [D,sum_add_distrib,nsmul_eq_mul,mul_comm]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hWn hErr)
  obtain ⟨j,hj⟩ := hOne p hp w haEnd (fun i ↦ haDyadic i.val (Nat.le_of_lt_succ i.isLt))
    (fun i ↦ haRatio i.val i.isLt)
  have hj' : ‖u j‖^2 ≤ A * D + (b+(A+1)*err) * W := by
    have hC := (abs_le.mp (hClose (t j))).2
    have hSq : (w j : ℝ)^2 ≤ W :=
      single_le_sum (f := fun i ↦ (w i : ℝ)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)
    calc
      ‖u j‖^2 = (w j : ℝ)^2 * ‖v (Additive.ofMul (t j))‖^2 := hTerm j
      _ ≤ (w j : ℝ)^2 * (h (t j)+err) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ (w j : ℝ)^2 * h (t j) + err * W := by
        rw [mul_add,mul_comm ((w j : ℝ)^2) err]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSq hErr)
      _ ≤ A * rationalAbelianProductHeight h d + b * W + err * W :=
        add_le_add hj (le_refl _)
      _ ≤ A * (D + err * W) + b * W + err * W := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHdiff hA) (le_refl _)) (le_refl _)
      _ = _ := by ring
  have hChain : S ≤ K * (‖u j‖^2 + D) := sum_norm_sq_le_of_coordinate_and_adjacent u j
  change vojtaWeightedTupleHeight n a x ≤
    2*K*(A+1) * vojtaWeightedDifferenceHeight n a x +
      2*K*(b+(A+1)*err) * vojtaAdjacentWeightSquareSum n a
  calc
    _ ≤ 2 * S := by
      rw [hTotal]
      exact (adjacent_sum_bounds hn (fun i ↦ ‖u i‖^2) (fun _ ↦ sq_nonneg _)).2
    _ ≤ 2 * (K * (‖u j‖^2 + D)) := mul_le_mul_of_nonneg_left hChain (by positivity)
    _ ≤ 2 * (K * (A * D + (b+(A+1)*err) * W + D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hj' (le_refl _)) hK)
        (by positivity)
    _ = 2*K*(A+1) * D + 2*K*(b+(A+1)*err) * W := by ring
    _ ≤ _ := by
      rw [hDiff]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hW (by positivity))

set_option backward.isDefEq.respectTransparency false in
/-- The projective one-coordinate hypothesis for powers of two yields the
ordered gap on the original scheme. -/
theorem rationalOrderedHeightGap_of_projectiveAbelianDyadicOneCoordinate
    [NumberField k] (e : X ⟶ G) [Mono e] (D : AbelianProjectiveHeightData J)
    (hOne : RationalAbelianDyadicOneCoordinateHeightBound e D.pointHeight) :
    Nonempty (RationalOrderedHeightGap X) := by
  have : Northcott D.quadraticHeight := D.northcott
  have : Module.Finite ℤ (Additive Jpt) :=
    moduleFinite_rationalPointGroup_of_quadraticNorthcott J D.quadraticHeight D.height_nonnegative
  obtain ⟨r,v,_,hv⟩ := exists_euclideanRealization_of_northcottQuadratic D.quadraticHeight
  let j (a : U ⟶ X) : Additive Jpt := Additive.ofMul (a ≫ e)
  have hj : Function.Injective j := fun _ _ h ↦ (cancel_mono e).mp (Additive.ofMul.injective h)
  have hFinite (r : ℝ) : {a : U ⟶ X | ‖v (j a)‖ ≤ r}.Finite := by
    apply ((Northcott.finite_le (h := D.quadraticHeight) (r ^ 2)).preimage hj.injOn).subset
    intro a ha
    change D.quadraticHeight (j a) ≤ r^2
    rw [← hv]
    exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hClose (t : Jpt) : |‖v (Additive.ofMul t)‖^2 - D.pointHeight t| ≤ D.comparisonBound := by
    rw [hv]
    exact D.height_comparison (Additive.ofMul t)
  exact rationalOrderedHeightGap_of_dyadicVojtaHeightLowerBound (fun a ↦ v (j a)) hFinite
    (rationalDyadicVojtaHeightLowerBound_of_abelianOneCoordinate e D.pointHeight v
      D.comparisonBound D.comparisonBound_nonnegative hClose hOne)

/-- The dyadic projective one-coordinate hypothesis on every positive-dimensional
geometrically integral reduced subvariety with finite translation stabilizer. -/
def NumberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds
    (k L : Type u) [Field k] [NumberField k] [Field L] [Algebra k L] : Prop :=
  ∀ (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z),
    GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom →
    ¬ Z.Subsingleton →
    (translationStabilizerLocus (J.baseChange L)
      (pullback.fst J.toOver.hom (Spec.algebraMap k L) ⁻¹' Z)).Finite →
    ∃ D : AbelianProjectiveHeightData J,
      RationalAbelianDyadicOneCoordinateHeightBound (mordellLangReducedInclusion J Z hZ) D.pointHeight

set_option backward.isDefEq.respectTransparency false in
theorem mordellLangFiniteStabilizerNonDensity_of_dyadicOneCoordinateHeightBounds
    {L : Type u} [Field L] [Algebra k L] [NumberField k] [PerfectField k]
    (hOne : NumberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds k L) :
    MordellLangFiniteStabilizerNonDensity (L := L) k := by
  apply mordellLangFiniteStabilizerNonDensity_of_orderedHeightGap
  intro J Z hZ hInt hPos hStab
  obtain ⟨D,hD⟩ := hOne J Z hZ hInt hPos hStab
  let e := mordellLangReducedInclusion J Z hZ
  have : IsClosedImmersion e.left := isClosedImmersion_mordellLangReducedInclusion J Z hZ
  have : Mono e := Over.mono_of_mono_left e
  exact rationalOrderedHeightGap_of_projectiveAbelianDyadicOneCoordinate e D hD

end
end GonalityDensity

#print axioms GonalityDensity.rationalDyadicVojtaHeightLowerBound_of_abelianOneCoordinate

#print axioms GonalityDensity.rationalOrderedHeightGap_of_projectiveAbelianDyadicOneCoordinate
#print axioms GonalityDensity.mordellLangFiniteStabilizerNonDensity_of_dyadicOneCoordinateHeightBounds
