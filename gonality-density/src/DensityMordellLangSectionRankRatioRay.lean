import DensityMordellLangNumeratorRankUpper
import DensityMordellLangCommonFiniteDifferenceOpen

/-! # A common ray for the auxiliary section and its external numerators -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry Finset

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n : ℕ}
local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver

set_option backward.isDefEq.respectTransparency false in
/-- On arbitrarily large prescribed multiples there is a single auxiliary
degree and a positive proportional twist satisfying both the lower bound
for the auxiliary rank and the upper bound for the numerator rank. The
density and rank constants use only the dimension and degree budgets. -/
theorem exists_weighted_section_rank_ratio_ray
    {X : Fin (n+1) → Over B} (hn : 0 < n) (d : Fin (n+1) → ℕ)
    (hD : 0 < ∑ i, d i) (hd : ∀ i, topologicalKrullDim (X i).left = (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) [∀ i, IsClosedImmersion (e i).left]
    (hGI : ∀ i, GeometricallyIntegral (X i).hom) (L : InvertibleSheaf J.toScheme)
    (hG : L.IsGloballyGenerated) (hA : (LineBundleClass.mk L).IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L))
    (β : Fin (n+1) → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hCap : ∀ i, HasFactorEulerDegreeBound (X i)
      (LineBundleClass.pullback (e i).left (LineBundleClass.mk L)) (d i) (β i))
    (hFinite : let f := (weightedAbelianDifference e (fun _ ↦ 1)).left
      ∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧
        IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V)) :
    letI : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
    let D := ∑ i, d i
    let T := (2:ℝ)^D * ∏ i, β i
    let ε := min 1 (1/(4*(D.factorial:ℝ)*((D:ℝ)*T*2^(D-1)+1)))
    let K := ((4:ℝ)^D * ∏ i, (β i+1))*(8*(D.factorial:ℝ))
    let l := LineBundleClass.mk L
    0 < ε ∧ ∀ (w : Fin (n+1) → ℕ), (∀ i, 0 < w i) → ∀ q z : ℕ, 0 < q →
      ∃ S t : ℕ, 0 < S ∧ z ≤ S ∧ q ∣ S ∧ ε/2*(S:ℝ) ≤ t ∧ t ≤ S ∧
        let r := lineBundleSectionFinrank k
          ((LineBundleClass.pullback (weightedAbelianDifference e w).left
            (differenceTargetClass (n := n) l))^S / weightedFactorClass e w l^t)
        let u := overLineBundleSectionFinrank (∏ᶜ X) (∏ i,
          LineBundleClass.pullback (Pi.π X i).left ((LineBundleClass.pullback (e i).left l) ^
            weightedAuxiliaryMultidegree w S t i))
        0 < r ∧ (u:ℝ) ≤ K*r := by
  classical
  let : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
  intro D T ε K l
  obtain ⟨hε,hε₁,hl⟩ := exists_effective_weighted_sections_of_finite_open hn d hD hd e hGI L
    hG hA hSym hCube β hβ hCap hFinite
  change 0 < ε at hε
  change ε ≤ 1 at hε₁
  refine ⟨hε,?_⟩
  intro w hw q z hq
  obtain ⟨a,ha,a₀,hlo⟩ := hl w hw
  obtain ⟨b₀,hhi⟩ := exists_weighted_external_numerator_rank_upper X
    (fun i ↦ LineBundleClass.pullback (e i).left l) d β hβ hn (fun i ↦ (hd i).le)
    (fun i ↦ hA.pullback (e i).left) (fun i ↦ globallyGeneratedClass_pullback _ ⟨L,hG,rfl⟩) hCap
  let m := q*(1+z+b₀+a₀+⌈2/ε⌉₊)
  let S := a*m
  have hm : 1+z+b₀+a₀+⌈2/ε⌉₊ ≤ m := Nat.le_mul_of_pos_left _ hq
  have hmS : m ≤ S := Nat.le_mul_of_pos_left _ ha
  have hs : 0 < S := by omega
  have hbig : 2 ≤ ε*(S:ℝ) := by
    have H := Nat.le_ceil (2/ε)
    have H' : (⌈2/ε⌉₊:ℝ) ≤ S := by exact_mod_cast (show ⌈2/ε⌉₊ ≤ S by omega)
    rw [mul_comm]; exact (div_le_iff₀ hε).mp (H.trans H')
  let t := ⌊ε*(S:ℝ)⌋₊
  have ht := Nat.floor_le (mul_nonneg hε.le (Nat.cast_nonneg S))
  change (t:ℝ) ≤ ε*S at ht
  have ht' : t ≤ S := by
    have hh : (t:ℝ) ≤ S := ht.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε₁ (Nat.cast_nonneg S))
    exact_mod_cast hh
  refine ⟨S,t,hs,by omega,dvd_mul_of_dvd_right (dvd_mul_right q _) a,?_,ht',?_⟩
  · have hh := Nat.lt_floor_add_one (ε*(S:ℝ))
    change ε*(S:ℝ) < t+1 at hh
    linarith
  · intro r u
    have low := hlo m (by omega) t ht
    let W := (∏ i, (w i:ℝ)^(2*d i))*(S:ℝ)^D
    have hw' : ∀ i, (0:ℝ) < w i := fun i ↦ by exact_mod_cast hw i
    have hW : 0 < W := mul_pos (Finset.prod_pos fun i _ ↦ pow_pos (hw' i) _) (pow_pos (by exact_mod_cast hs) _)
    have low' : W/(8*(D.factorial:ℝ)) ≤ r := by
      change 1/(8*(D.factorial:ℝ))*(∏ i, (w i:ℝ)^(2*d i))*(S:ℝ)^D ≤ (r:ℝ) at low
      calc _ = _ := by dsimp [W]; ring
           _ ≤ _ := low
    have hu : (u:ℝ) ≤ ((4:ℝ)^D*∏ i, (β i+1))*W := by
      dsimp only [W]; rw [← mul_assoc]
      exact hhi S t (by omega) ht' w hw
    have hr : (0:ℝ) < r := (div_pos hW (by positivity)).trans_le low'
    refine ⟨by exact_mod_cast hr,?_⟩
    have := numerator_rank_le_auxiliary_rank_mul (ν := 1) (u := u) (r := r) (D := D)
      (β := ∏ i, (β i+1)) (W := W) (by simpa only [Nat.cast_one,one_mul] using hu)
      low' (Finset.prod_nonneg (fun i _ ↦ add_nonneg (hβ i) zero_le_one))
    simpa only [Nat.cast_one,one_mul,K] using this

end GonalityDensity

#print axioms GonalityDensity.exists_weighted_section_rank_ratio_ray
