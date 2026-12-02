import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import TauCeti.RingTheory.PowerSeries.Cartier
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Support

/-!
# The Tate coordinate and completed Kummer charts for modular cusps

The base coordinate `1/j` gives an integral formal change of parameter to `q`.
Adjoining a root of `q` gives the single-variable power-series ring in the chosen root.
The rotation invariants in that ring are exactly the series in the appropriate power.
-/

open TauCeti PowerSeries
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

/-- The integral Tate series `1/j(q)` is a formal coordinate over any coefficient ring. -/
def tateReciprocalJCoordinate (R : Type*) [CommRing R] : FormalCoordinate R :=
  FormalCoordinate.map (Int.castRingHom R)
    { toPowerSeries := tateReciprocalJ
      constantCoeff_toPowerSeries := constantCoeff_tateReciprocalJ
      isUnit_coeff_one := by simp }

theorem tateReciprocalJCoordinate_subst_X (R : Type*) [CommRing R] :
    (tateReciprocalJCoordinate R).substAlgEquiv X =
      PowerSeries.map (Int.castRingHom R) tateReciprocalJ :=
  (tateReciprocalJCoordinate R).substAlgEquiv_X

theorem map_tateReciprocalJCoordinate {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : R⟦X⟧) :
    PowerSeries.map f ((tateReciprocalJCoordinate R).substAlgEquiv P) =
      (tateReciprocalJCoordinate S).substAlgEquiv (PowerSeries.map f P) := by
  rw [FormalCoordinate.map_substAlgEquiv]
  have hg : f.comp (Int.castRingHom R) = Int.castRingHom S := by ext; simp
  simp only [tateReciprocalJCoordinate, ← FormalCoordinate.map_comp, hg]

/-- Over a domain the rotation `t ↦ ζ t` for a primitive `e`-th root fixes
exactly the image of `R[[tᵉ]]`. -/
theorem rescale_eq_self_iff_mem_expand_range {R : Type*} [CommRing R] [IsDomain R]
    {e : ℕ} (he : e ≠ 0) {ζ : R} (hζ : IsPrimitiveRoot ζ e) (F : R⟦X⟧) :
    rescale ζ F = F ↔ F ∈ Set.range (expand (R := R) e he) := by
  change rescale ζ F = F ↔ ∃ Q, expand e he Q = F
  rw [← isSupportedOnDvd_iff_exists_expand he F]
  constructor
  · intro h i hi
    have hcoeff : (ζ ^ i - 1) * coeff i F = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      simpa only [coeff_rescale] using congrArg (coeff i) h
    exact (mul_eq_zero.mp hcoeff).resolve_left fun hpow ↦
      hi ((hζ.pow_eq_one_iff_dvd i).mp (sub_eq_zero.mp hpow))
  · intro h
    ext i
    rw [coeff_rescale]
    by_cases hi : e ∣ i
    · rw [(hζ.pow_eq_one_iff_dvd i).mpr hi, one_mul]
    · rw [isSupportedOnDvd_iff.mp h i hi, mul_zero]

section RootChart

variable (R : Type*) [CommRing R] {e : ℕ} (he : e ≠ 0)

private theorem cartier_of_expanded_residue (i j : Fin e) (P : R⟦X⟧) :
    cartier R e j (X ^ (i : ℕ) * expand e he P) = if i = j then P else 0 := by
  classical
  ext n
  rw [coeff_cartier, coeff_X_pow_mul']
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left (by omega), show e * n + (i : ℕ) - i = e * n by omega,
      coeff_expand_mul]
  · rw [ite_eq_right hij, map_zero]
    split_ifs with hle
    · apply coeff_expand_of_not_dvd
      rintro ⟨m, hm⟩
      have hindex : e * n + (j : ℕ) = e * m + (i : ℕ) := by omega
      have hmod := congrArg (fun a : ℕ ↦ a % e) hindex
      have hi₀ : (i : ℕ) % e = i := Nat.mod_eq_of_lt i.isLt
      have hj₀ : (j : ℕ) % e = j := Nat.mod_eq_of_lt j.isLt
      exact hij (Fin.ext (by simpa [Nat.add_mod, hi₀, hj₀] using hmod.symm))
    · rfl

private theorem cartier_of_residue_sum (j : Fin e) (P : Fin e → R⟦X⟧) :
    cartier R e j (∑ i : Fin e, X ^ (i : ℕ) * expand e he (P i)) = P j := by
  classical
  rw [map_sum]
  simp [cartier_of_expanded_residue R he]

private theorem residue_sum_cartier (F : R⟦X⟧) :
    (∑ i : Fin e, X ^ (i : ℕ) * expand e he (cartier R e i F)) = F := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ X ^ i * expand e he (cartier R e i F))]
  exact (sum_X_pow_mul_expand_cartier e he F).symm

private abbrev tameCuspPowerSeriesAlgebra : Algebra R⟦X⟧ (ULift.{0} R⟦X⟧) :=
  (ULift.ringEquiv.symm.toRingHom.comp (expand (R := R) e he).toRingHom).toAlgebra

private theorem tameCuspRoot_pow :
    letI := tameCuspPowerSeriesAlgebra R he
    (ULift.up.{0} (X : R⟦X⟧)) ^ e = algebraMap R⟦X⟧ (ULift.{0} R⟦X⟧) X :=
  congrArg ULift.up (expand_X (R := R) e he).symm

/-- Evaluation at the chosen formal parameter, with base map `q ↦ t^e`. -/
def tameCuspRootCoverHom : standardTameCover R⟦X⟧ (X : R⟦X⟧) e →+* R⟦X⟧ :=
  let := tameCuspPowerSeriesAlgebra R he
  ULift.ringEquiv.toRingHom.comp (standardTameCoverLift (tameCuspRoot_pow R he)).toRingHom

theorem tameCuspRootCoverHom_root :
    tameCuspRootCoverHom R he (AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C (X : R⟦X⟧))) = X := by
  let := tameCuspPowerSeriesAlgebra R he
  change ULift.ringEquiv ((standardTameCoverLift (tameCuspRoot_pow R he)) (AdjoinRoot.root _)) = X
  rw [standardTameCoverLift_root]
  rfl

theorem tameCuspRootCoverHom_algebraMap (a : R⟦X⟧) :
    tameCuspRootCoverHom R he (algebraMap R⟦X⟧ (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) a) =
      expand e he a := by
  let := tameCuspPowerSeriesAlgebra R he
  change ULift.ringEquiv ((standardTameCoverLift (tameCuspRoot_pow R he)) (algebraMap _ _ a)) =
    expand e he a
  rw [AlgHom.commutes]
  rfl

/-- The actual Kummer automorphism on the standard root algebra is rotation of the formal
parameter after the power-series identification. -/
theorem tameCuspRootCoverHom_rotation (ζ : rootsOfUnity e R)
    (a : standardTameCover R⟦X⟧ (X : R⟦X⟧) e) :
    tameCuspRootCoverHom R he
        (standardTameCoverAut (X : R⟦X⟧) (restrictRootsOfUnity (PowerSeries.C (R := R)) e ζ) a) =
      rescale ((ζ : Rˣ) : R) (tameCuspRootCoverHom R he a) := by
  let σ := standardTameCoverAut (X : R⟦X⟧) (restrictRootsOfUnity (PowerSeries.C (R := R)) e ζ)
  let F := tameCuspRootCoverHom R he
  let G := rescale ((ζ : Rˣ) : R)
  have hζ : ((ζ : Rˣ) : R) ^ e = 1 := by
    exact congrArg (fun u : Rˣ ↦ (u : R)) ((mem_rootsOfUnity e _).mp ζ.property)
  have hf : F.comp σ.toRingEquiv.toRingHom = G.comp F := by
    apply AdjoinRoot.ringHom_ext
    · ext1 b
      change F (σ (algebraMap R⟦X⟧ _ b)) = G (F (algebraMap R⟦X⟧ _ b))
      rw [σ.commutes, tameCuspRootCoverHom_algebraMap]
      simp only [G, rescale_expand, hζ, rescale_one, RingHom.id_apply]
    · change F (σ (AdjoinRoot.root _)) = G (F (AdjoinRoot.root _))
      simp only [F, σ, G, standardTameCoverAut_root, map_mul, tameCuspRootCoverHom_algebraMap,
        tameCuspRootCoverHom_root, restrictRootsOfUnity_coe_apply, expand_C,
        rescale_X]
  exact congrArg (fun h : _ →+* R⟦X⟧ ↦ h a) hf

/-- The power-series ring obtained by adjoining the root of `q` is exactly `R[[t]]`. -/
def tameCuspRootCoverEquiv [Nontrivial R] :
    standardTameCover R⟦X⟧ (X : R⟦X⟧) e ≃+* R⟦X⟧ := by
  let P : Polynomial R⟦X⟧ := Polynomial.X ^ e - Polynomial.C X
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C _ he
  let B := AdjoinRoot.powerBasis' hP
  have hdeg : B.dim = e := Polynomial.natDegree_X_pow_sub_C X
  let b := B.basis.reindex (finCongr hdeg)
  have hb (i : Fin e) : b i = AdjoinRoot.root P ^ (i : ℕ) := by
    calc
      b i = B.basis ((finCongr hdeg).symm i) := B.basis.reindex_apply (finCongr hdeg) i
      _ = AdjoinRoot.root P ^ (i : ℕ) := by
        rw [B.basis_eq_pow]
        rfl
  let φ := tameCuspRootCoverHom R he
  have hφ (i : Fin e) (a : R⟦X⟧) : φ (a • b i) = X ^ (i : ℕ) * expand e he a := by
    simp only [φ, Algebra.smul_def, map_mul, tameCuspRootCoverHom_algebraMap, hb, map_pow,
      P, tameCuspRootCoverHom_root, mul_comm]
  refine RingEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    have hx (z : AdjoinRoot P) : φ z = ∑ i : Fin e, X ^ (i : ℕ) * expand e he (b.repr z i) := by
      calc
        φ z = φ (∑ i : Fin e, b.repr z i • b i) := congrArg φ (b.sum_repr z).symm
        _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hφ i _
    rw [hx, hx] at hxy
    apply b.repr.injective
    exact Finsupp.ext fun i ↦ by
      simpa only [cartier_of_residue_sum R he] using congrArg (cartier R e i) hxy
  · intro F
    use ∑ i : Fin e, cartier R e i F • b i
    calc
      _ = ∑ i : Fin e, X ^ (i : ℕ) * expand e he (cartier R e i F) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hφ i _
      _ = F := residue_sum_cartier R he F

end RootChart

#print axioms tateReciprocalJCoordinate_subst_X
#print axioms map_tateReciprocalJCoordinate
#print axioms rescale_eq_self_iff_mem_expand_range
#print axioms tameCuspRootCoverHom_rotation
#print axioms tameCuspRootCoverEquiv

end
end NajmanSupersingular.YOneModel
