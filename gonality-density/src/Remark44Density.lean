import Theorem11
import TauCeti.AlgebraicGeometry.RationalPoint.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-! # Remark 4.4: counting rational points by taking the identity in Theorem 1.1 -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme SectionFive

namespace SectionFour

noncomputable section

variable (p : ℕ) [Fact p.Prime]
local notation "R" => GoodPrime.DVR p
local notation "κ" => ResidueField R
local notation "Ω" => AlgebraicClosure κ

local instance residue_char : CharP κ p :=
  charP_of_injective_ringHom (f := (GoodPrime.residueFieldIso p).symm.toRingHom)
    (GoodPrime.residueFieldIso p).symm.injective p

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- On a good model over the integers localized at p, every degree occurring infinitely
often is bounded below by the full point count of the special fibre over 𝔽_(p^e)
divided by the Hasse denominator. -/
theorem remark44_density (e : ℕ) {X : Scheme} (f : X ⟶ Spec (.of R))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] (he : 0 < e)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    ((Theorem11.primeResidueStructure p f).pointCount e : ℝ) / (Real.sqrt (p^e : ℕ) + 1)^2 ≤ d := by
  classical
  let K := GaloisField p e
  let : Algebra κ K :=
    ((algebraMap (ZMod p) K).comp (GoodPrime.residueFieldIso p).toRingHom).toAlgebra
  have hK : Nat.card K = p^e := GaloisField.card p e he.ne'
  let : Finite K := Nat.finite_of_card_ne_zero (hK ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Finite κ := Finite.of_injective _ (GoodPrime.residueFieldIso p).injective
  have hdeg : Module.finrank κ K = e := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    have h := Module.natCard_eq_pow_finrank (K := κ) (V := K)
    rw [Theorem11.primeResidue_card p, hK] at h
    exact h.symm
  let c := Theorem11.primeResidueStructure p f
  rw [← hdeg, c.pointCount_eq_numberOfRationalPoints K, hdeg]
  let A := {x : Spec (.of K) ⟶ _ // x ≫ c = Spec.algebraMap κ K}
  change (Nat.card A : ℝ) / _ ≤ _
  let : Finite A := c.finite_points
  let : Algebra.IsAlgebraic κ K := Algebra.IsAlgebraic.of_finite κ K
  let ρ : K →ₐ[κ] Ω := IsAlgClosed.lift
  let b := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  have hcomp : b ≫ Spec.algebraMap κ K = Spec.algebraMap κ Ω := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun u : κ →+* Ω ↦ Spec.map (CommRingCat.ofHom u)) ρ.comp_algebraMap
  let : Epi b := Flat.epi_of_flat_of_surjective b
  let j (x : A) : {y : Spec (.of Ω) ⟶ Theorem11.primeGeometricFibre p f //
      y ≫ Theorem11.primeGeometricStructure p f = 𝟙 _} :=
    ⟨pullback.lift (b ≫ x.val) (𝟙 _) (by rw [Category.assoc, x.property, hcomp, Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply (cancel_epi b).mp
    let pr := pullback.fst (Theorem11.primeResidueStructure p f) (Spec.algebraMap κ Ω)
    have heq := congrArg (fun z ↦ z.val ≫ pr) h
    simpa only [j, pr, pullback.lift_fst] using heq
  let := Fintype.ofFinite A
  let T := Finset.univ.map (⟨j, hj⟩ : A ↪ _)
  have hfixed (x : A) : (j x).val ≫ Theorem11.primeFrobenius p e f = (j x).val := by
    apply pullback.hom_ext
    · simp only [Theorem11.primeFrobenius, Category.assoc, primeGeometricFrobeniusIterate_fst,
        j, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [← iterateFrobenius_naturality (natCast_spec_eq_zero (.of K)) _ x.val e,
        iterateFrobenius_spec_eq_id K e hK, Category.id_comp]
    · simp [Theorem11.primeFrobenius, j]
  have h := Theorem11.theorem11 p e f he T (Iso.refl _) (by simp)
    (by intro x hx; obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx; simpa using (hfixed z).symm) d hinf
  simpa [T, Nat.card_eq_fintype_card] using h

/-- The denominator of the density bound is the Hasse upper bound for an elliptic curve. -/
theorem remark44_hasse (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card W.toAffine.Point : ℝ) ≤ (Real.sqrt (Nat.card F) + 1)^2 := by
  have h := W.hasse_bound
  have h' : ((Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1))^2 ≤ 4 * (Nat.card F : ℝ) := by
    exact_mod_cast h
  have hs := Real.sq_sqrt (Nat.cast_nonneg (Nat.card F) : 0 ≤ (Nat.card F : ℝ))
  have hr := Real.sqrt_nonneg (Nat.card F)
  nlinarith [sq_nonneg ((Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1) - 2*Real.sqrt (Nat.card F))]

#print axioms remark44_density
#print axioms remark44_hasse

end
end SectionFour
