import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorAffineSpaceChartAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Affine charts for the Hilbert functor of points

Choosing a basis of a finite polynomial quotient gives the same coordinates as an
algebra map out of the universal chart ring from Stacks Tag 0B99. This comparison
works over arbitrary affine test algebras, including nonreduced ones.

The chart-algebra import is from Stacks-in-Lean commit
`f56a316ddf7a930906d88b78d6f9a2668cffd0cf`. That module recompiles unchanged
against the Tau Ceti toolchain used for this development.
-/

open MvPolynomial
open Stacks.Hilbert.ChartAlgebra
open AlgebraicGeometry CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {σ : Type u} {d : ℕ} (W : Fin d → MvPolynomial σ R)

/-- An ideal is in the Hilbert chart when the prescribed polynomials give a basis of the quotient. -/
abbrev AffineHilbertChartPoint (B : Type u) [CommRing B] [Algebra R B] :=
  {I : Ideal (MvPolynomial σ B) // ∃ b : Module.Basis (Fin d) B (MvPolynomial σ B ⧸ I),
    ∀ l, b l = Ideal.Quotient.mk I (Wbar W B l)}

private def chartPointCoords (I : AffineHilbertChartPoint W B) : MvPolynomial σ B →ₗ[B] (Fin d → B) :=
  I.property.choose.equivFun.toLinearMap.comp (Ideal.Quotient.mkₐ B I.val).toLinearMap

private def chartPointMonomialCoords (I : AffineHilbertChartPoint W B) (m : σ →₀ ℕ) : Fin d → B :=
  chartPointCoords W I (monomial m 1)

private theorem coordMap'_chartPoint (I : AffineHilbertChartPoint W B) (p : MvPolynomial σ B) :
    coordMap' (chartPointMonomialCoords W I) p = chartPointCoords W I p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
      rw [coordMap'_monomial, chartPointMonomialCoords, ← map_smul]
      simp only [smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem chartPointCoords_Wbar (I : AffineHilbertChartPoint W B) (l : Fin d) :
    chartPointCoords W I (Wbar W B l) = Pi.single l 1 := by
  ext j
  change I.property.choose.equivFun (Ideal.Quotient.mk I.val (Wbar W B l)) j = _
  rw [← I.property.choose_spec l, Module.Basis.equivFun_self, Pi.single_apply]
  congr 1
  exact propext eq_comm

private theorem chartPointCoords_mul (I : AffineHilbertChartPoint W B) (p q : MvPolynomial σ B) :
    chartPointCoords W I (p * q) = ∑ l, chartPointCoords W I q l • chartPointCoords W I (p * Wbar W B l) := by
  let a := Ideal.Quotient.mkₐ B I.val
  let b := I.property.choose
  have ha (f : MvPolynomial σ B) : chartPointCoords W I f = b.equivFun (a f) := rfl
  have hq : a q = ∑ l, chartPointCoords W I q l • a (Wbar W B l) := by
    symm
    calc
      _ = ∑ l, b.equivFun (a q) l • b l := by
        simp only [ha, b, I.property.choose_spec, a, Ideal.Quotient.mkₐ_eq_mk]
      _ = a q := b.sum_equivFun (a q)
  have hprod : a (p * q) = ∑ l, chartPointCoords W I q l • a (p * Wbar W B l) := by
    rw [map_mul, hq, Finset.mul_sum]
    simp only [mul_smul_comm, map_mul]
  simp only [ha (p * q), hprod, map_sum, map_smul]
  rfl

private theorem isDatum_chartPoint (I : AffineHilbertChartPoint W B) :
    IsDatum W (chartPointMonomialCoords W I) := by
  constructor
  · intro l
    rw [← coordMap'_map, coordMap'_chartPoint]
    exact chartPointCoords_Wbar W I l
  · intro m m'
    change chartPointCoords W I (monomial (m + m') 1) =
      ∑ l, chartPointCoords W I (monomial m' 1) l •
        coordMap (chartPointMonomialCoords W I) (monomial m 1 * W l)
    have hm : (monomial (m + m') 1 : MvPolynomial σ B) = monomial m 1 * monomial m' 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [hm, chartPointCoords_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← coordMap'_map]
    simp only [map_mul, map_monomial, map_one, coordMap'_chartPoint]

private def datumChartPoint (v : {v : (σ →₀ ℕ) → Fin d → B // IsDatum W v}) :
    AffineHilbertChartPoint W B := ⟨kerIdeal v.property, basis v.property, basis_apply v.property⟩

private theorem datumChartPoint_coords (v : {v : (σ →₀ ℕ) → Fin d → B // IsDatum W v})
    (p : MvPolynomial σ B) : chartPointCoords W (datumChartPoint W v) p = coordMap' v.val p := by
  let I := datumChartPoint W v
  let b := I.property.choose
  change b.equivFun (Ideal.Quotient.mk I.val p) = _
  apply b.equivFun.symm.injective
  calc
    _ = Ideal.Quotient.mk I.val p := b.equivFun.symm_apply_apply _
    _ = ∑ l, coordMap' v.val p l • Ideal.Quotient.mk I.val (Wbar W B l) := mk_eq_sum v.property p
    _ = _ := by
      rw [Module.Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun l _ ↦ congrArg (coordMap' v.val p l • ·) (I.property.choose_spec l).symm

/-- The coordinates of monomials and their defining relations describe every point in the
chosen affine Hilbert chart. -/
def affineHilbertChartEquivDatum :
    AffineHilbertChartPoint W B ≃ {v : (σ →₀ ℕ) → Fin d → B // IsDatum W v} where
  toFun I := ⟨chartPointMonomialCoords W I, isDatum_chartPoint W I⟩
  invFun := datumChartPoint W
  left_inv I := by
    apply Subtype.ext
    ext p
    change coordMap' (chartPointMonomialCoords W I) p = 0 ↔ p ∈ I.val
    rw [coordMap'_chartPoint]
    change I.property.choose.equivFun (Ideal.Quotient.mk I.val p) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  right_inv v := by
    apply Subtype.ext
    funext m
    change chartPointCoords W (datumChartPoint W v) (monomial m 1) = _
    rw [datumChartPoint_coords, coordMap'_monomial, one_smul]

/-- The Stacks chart algebra represents these quotients on affine test algebras. -/
def affineHilbertChartEquivAlgHom : AffineHilbertChartPoint W B ≃ (Univ W →ₐ[R] B) :=
  (affineHilbertChartEquivDatum W).trans
    { toFun v := lift W v.val v.property
      invFun f := ⟨fun m l ↦ f (univVec W m l), (isDatum_univVec W).map f⟩
      left_inv v := Subtype.ext (funext fun m ↦ funext fun l ↦ lift_univVec W v.val v.property m l)
      right_inv _ := algHom_ext W (fun m l ↦ lift_univVec W _ _ m l) }

private def reductionMap (v : (σ →₀ ℕ) → Fin d → B) : MvPolynomial σ B →ₗ[B] MvPolynomial σ B :=
  LinearMap.id - (Fintype.linearCombination B (Wbar W B)).comp (coordMap' v)

private theorem reductionMap_monomial (v : (σ →₀ ℕ) → Fin d → B) (m : σ →₀ ℕ) :
    reductionMap W v (monomial m 1) = monomial m 1 - ∑ l, v m l • Wbar W B l := by
  simp only [reductionMap, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.comp_apply,
    coordMap'_monomial, one_smul, Fintype.linearCombination_apply]

private theorem kerIdeal_eq_span_reduction {v : (σ →₀ ℕ) → Fin d → B} (hv : IsDatum W v) :
    kerIdeal hv = Ideal.span (Set.range (fun m ↦ reductionMap W v (monomial m 1))) := by
  apply le_antisymm
  · intro p hp
    have hred (q : MvPolynomial σ B) : reductionMap W v q ∈
        Ideal.span (Set.range (fun m ↦ reductionMap W v (monomial m 1))) := by
      induction q using MvPolynomial.induction_on' with
      | monomial m b =>
        rw [show (monomial m b : MvPolynomial σ B) = b • (monomial m 1 : MvPolynomial σ B) by
          rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
        rw [smul_eq_C_mul]
        apply Ideal.mul_mem_left
        exact Ideal.subset_span (Set.mem_range_self m)
      | add q q' hq hq' =>
        rw [map_add]
        exact Ideal.add_mem _ hq hq'
    change coordMap' v p = 0 at hp
    have h := hred p
    simpa only [reductionMap, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.comp_apply,
      hp, map_zero, sub_zero] using h
  · apply Ideal.span_le.mpr
    rintro _ ⟨m, rfl⟩
    change reductionMap W v (monomial m 1) ∈ kerIdeal hv
    rw [reductionMap_monomial, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      ← Ideal.Quotient.mkₐ_eq_mk B, map_sum]
    simpa only [map_smul, Ideal.Quotient.mkₐ_eq_mk, coordMap'_monomial, one_smul] using
      mk_eq_sum hv (monomial m 1)

private theorem kerIdeal_map {B' : Type u} [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')
    {v : (σ →₀ ℕ) → Fin d → B} (hv : IsDatum W v) :
    Ideal.map (MvPolynomial.map φ.toRingHom) (kerIdeal hv) = kerIdeal (hv.map φ) := by
  rw [kerIdeal_eq_span_reduction, kerIdeal_eq_span_reduction, Ideal.map_span]
  have hmap (m : σ →₀ ℕ) :
      MvPolynomial.map φ.toRingHom (reductionMap W v (monomial m 1)) =
        reductionMap W (fun m l ↦ φ (v m l)) (monomial m 1) := by
    have hcoeff : φ.toRingHom.comp (algebraMap R B) = algebraMap R B' := by
      ext r
      exact φ.commutes r
    have hW (l : Fin d) : MvPolynomial.map φ.toRingHom (Wbar W B l) = Wbar W B' l := by
      rw [Wbar, Wbar, map_map, hcoeff]
    rw [reductionMap_monomial, reductionMap_monomial]
    simp only [map_sub, map_monomial, map_one, map_sum, smul_eq_C_mul, map_mul, map_C, hW]
    rfl
  congr 1
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hmap)

/-- The affine-points equivalence is compatible with arbitrary coefficient base change.
On the divisor side this is extension of the defining ideal. -/
theorem affineHilbertChartIdeal_map {B' : Type u} [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')
    (ψ : Univ W →ₐ[R] B) :
    Ideal.map (MvPolynomial.map φ.toRingHom) ((affineHilbertChartEquivAlgHom W).symm ψ).val =
      ((affineHilbertChartEquivAlgHom W).symm (φ.comp ψ)).val :=
  kerIdeal_map W φ ((isDatum_univVec W).map ψ)

/-- In the chart for `W`, the chart for `W'` is cut out by invertibility of
this determinant of universal quotient coordinates. -/
def affineHilbertChartOverlapDet (W' : Fin d → MvPolynomial σ R) : Univ W :=
  Matrix.det (Matrix.of fun i j ↦ coordMap (univVec W) (W' j) i)

set_option maxHeartbeats 500000 in
/-- The overlap of two Hilbert charts is the principal open defined by the
change-of-basis determinant, on every affine test algebra. -/
theorem affineHilbertChartOverlap_iff (W' : Fin d → MvPolynomial σ R) (ψ : Univ W →ₐ[R] B) :
    (∃ p : AffineHilbertChartPoint W' B,
      p.val = ((affineHilbertChartEquivAlgHom W).symm ψ).val) ↔
    IsUnit (ψ (affineHilbertChartOverlapDet W W')) := by
  classical
  let v := fun m l ↦ ψ (univVec W m l)
  let hv := (isDatum_univVec W).map ψ
  let I := kerIdeal hv
  let b := basis hv
  let c := fun j : Fin d ↦ Ideal.Quotient.mk I (Wbar W' B j)
  let L := b.constr B c
  have hL (j : Fin d) : L (b j) = c j := b.constr_basis B c j
  have hrank : IsUnit L ↔ IsUnit (ψ (affineHilbertChartOverlapDet W W')) := by
    have : Module.Finite B (MvPolynomial σ B ⧸ I) := Module.Finite.of_basis b
    have : Module.Free B (MvPolynomial σ B ⧸ I) := Module.Free.of_basis b
    rw [LinearMap.isUnit_iff_isUnit_det, ← LinearMap.det_toMatrix b, affineHilbertChartOverlapDet,
      AlgHom.map_det]
    have hmatrix : LinearMap.toMatrix b b L =
        ψ.mapMatrix (Matrix.of fun i j ↦ coordMap (univVec W) (W' j) i) := by
      ext i j
      rw [LinearMap.toMatrix_apply, hL j]
      change b.repr (Ideal.Quotient.mk I (Wbar W' B j)) i = ψ (coordMap (univVec W) (W' j) i)
      have hcoord : b.repr (Ideal.Quotient.mk I (Wbar W' B j)) i =
          coordMap' v (Wbar W' B j) i := by
        change b.equivFun (Ideal.Quotient.mk I (Wbar W' B j)) i = _
        apply congrFun ?_ i
        apply b.equivFun.symm.injective
        rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
        simpa only [b, basis_apply] using mk_eq_sum hv (Wbar W' B j)
      rw [hcoord, Wbar, coordMap'_map, coordMap_map]
    rw [hmatrix]
  rw [← hrank, Module.End.isUnit_iff]
  change (∃ p : AffineHilbertChartPoint W' B, p.val = I) ↔ Function.Bijective L
  constructor
  · rintro ⟨⟨J, ⟨b', hb'⟩⟩, hJI⟩
    change J = I at hJI
    subst J
    have he : (b.equiv b' (Equiv.refl _)).toLinearMap = L := by
      apply b.ext
      intro j
      rw [hL j]
      exact (b.equiv_apply j b' (Equiv.refl _)).trans (hb' j)
    exact he ▸ (b.equiv b' (Equiv.refl _)).bijective
  · intro h
    let e := LinearEquiv.ofBijective L h
    exact ⟨⟨I, b.map e, fun j ↦ hL j⟩, rfl⟩

/-- The affine scheme containing the universal quotient of the chosen monomial chart. -/
def affineHilbertChartScheme : Over (Spec (.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (Univ W)))

/-- Affine scheme points of the Hilbert chart are exactly the polynomial quotients
with the prescribed basis. -/
def affineHilbertChartSchemePoints :
    ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B)) ⟶ affineHilbertChartScheme W) ≃
      AffineHilbertChartPoint W B := by
  let C := CommRingCat.of R
  let A := CommAlgCat.of C (Univ W)
  let T := CommAlgCat.of C B
  have e : ((algSpec C).obj (op T) ⟶ (algSpec C).obj (op A)) ≃ (Univ W →ₐ[R] B) :=
    algSpecHomEquivAlgHom (R := C) A T
  exact e.trans (affineHilbertChartEquivAlgHom W).symm

/-- The closed condition that the universal family lies in the affine subscheme defined by
`J`: all coordinates of every element of `J` vanish. -/
def affineHilbertChartClosedIdeal (J : Ideal (MvPolynomial σ R)) : Ideal (Univ W) :=
  Ideal.span (Set.range (fun v : J × Fin d ↦ coordMap (univVec W) v.1.val v.2))

/-- Factoring a point through this closed chart is precisely containment of its finite
subscheme in the prescribed affine closed subscheme. -/
theorem affineHilbertChartClosedIdeal_le_ker_iff (J : Ideal (MvPolynomial σ R)) (ψ : Univ W →ₐ[R] B) :
    affineHilbertChartClosedIdeal W J ≤ RingHom.ker ψ.toRingHom ↔
      J.map (MvPolynomial.map (algebraMap R B)) ≤ ((affineHilbertChartEquivAlgHom W).symm ψ).val := by
  rw [affineHilbertChartClosedIdeal, Ideal.span_le, Ideal.map_le_iff_le_comap]
  let v := fun m l ↦ ψ (univVec W m l)
  have hcoord (p : MvPolynomial σ R) (l : Fin d) :
      ψ (coordMap (univVec W) p l) = coordMap' v (MvPolynomial.map (algebraMap R B) p) l := by
    rw [coordMap'_map, coordMap_map]
  constructor
  · intro hh p hp
    change coordMap' v (MvPolynomial.map (algebraMap R B) p) = 0
    funext l
    have hmem : coordMap (univVec W) p l ∈ RingHom.ker ψ.toRingHom :=
      hh ⟨((⟨p, hp⟩ : J), l), rfl⟩
    exact (hcoord p l).symm.trans (RingHom.mem_ker.mp hmem)
  · intro hh _ hx
    obtain ⟨⟨p, l⟩, rfl⟩ := hx
    apply RingHom.mem_ker.mpr
    change ψ (coordMap (univVec W) p.val l) = 0
    rw [hcoord]
    have hp : (MvPolynomial.map (algebraMap R B)) p.val ∈
        ((affineHilbertChartEquivAlgHom W).symm ψ).val := hh p.property
    change coordMap' v (MvPolynomial.map (algebraMap R B) p.val) = 0 at hp
    rw [hp]
    rfl

/-- The quotient of the universal chart ring by the ambient equations represents the chart
of finite quotients supported in the specified affine closed subscheme. -/
def affineHilbertClosedChartEquivAlgHom (J : Ideal (MvPolynomial σ R)) :
    {I : AffineHilbertChartPoint W B // J.map (MvPolynomial.map (algebraMap R B)) ≤ I.val} ≃
      ((Univ W ⧸ affineHilbertChartClosedIdeal W J) →ₐ[R] B) where
  toFun I :=
    let φ := affineHilbertChartEquivAlgHom W I.val
    Ideal.Quotient.liftₐ _ φ (by
      apply (affineHilbertChartClosedIdeal_le_ker_iff W J φ).mpr
      simpa only [φ, Equiv.symm_apply_apply] using I.property)
  invFun φ :=
    let ψ := φ.comp (Ideal.Quotient.mkₐ R (affineHilbertChartClosedIdeal W J))
    ⟨(affineHilbertChartEquivAlgHom W).symm ψ, (affineHilbertChartClosedIdeal_le_ker_iff W J ψ).mp
      (fun x hx ↦ by
        change φ (Ideal.Quotient.mk _ x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])⟩
  left_inv I := by
    apply Subtype.ext
    apply (affineHilbertChartEquivAlgHom W).injective
    rw [Equiv.apply_symm_apply]
    exact Ideal.Quotient.liftₐ_comp _ _ _
  right_inv φ := by
    apply Ideal.Quotient.algHom_ext
    simp only [Ideal.Quotient.liftₐ_comp, Equiv.apply_symm_apply]

/-- The closed affine chart representing the quotient families contained in the
closed affine ambient subscheme cut out by `J`. -/
def affineHilbertClosedChartScheme (J : Ideal (MvPolynomial σ R)) : Over (Spec (.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (Univ W ⧸ affineHilbertChartClosedIdeal W J)))

/-- Affine points of the closed chart classify quotients with the prescribed basis
whose ideals contain the defining equations of the ambient affine scheme. -/
def affineHilbertClosedChartSchemePoints (J : Ideal (MvPolynomial σ R)) :
    ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B)) ⟶ affineHilbertClosedChartScheme W J) ≃
      {I : AffineHilbertChartPoint W B // J.map (MvPolynomial.map (algebraMap R B)) ≤ I.val} := by
  let C := CommRingCat.of R
  let A := CommAlgCat.of C (Univ W ⧸ affineHilbertChartClosedIdeal W J)
  let T := CommAlgCat.of C B
  have e : ((algSpec C).obj (op T) ⟶ (algSpec C).obj (op A)) ≃
      ((Univ W ⧸ affineHilbertChartClosedIdeal W J) →ₐ[R] B) :=
    algSpecHomEquivAlgHom (R := C) A T
  exact e.trans (affineHilbertClosedChartEquivAlgHom W J).symm

/-- Every finite quotient of a polynomial ring over a field has a basis of monomials,
so it belongs to one of the affine Hilbert charts. -/
theorem exists_affineHilbertChartPoint_of_field
    (R : Type u) [CommRing R] {K : Type u} [Field K] [Algebra R K]
    {σ : Type u} (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
    {d : ℕ} (hd : Module.finrank K (MvPolynomial σ K ⧸ I) = d) :
    ∃ (m : Fin d → σ →₀ ℕ) (p : AffineHilbertChartPoint (fun l ↦ monomial (m l) (1 : R)) K),
      p.val = I := by
  classical
  let q := Ideal.Quotient.mkₐ K I
  let v : (σ →₀ ℕ) → MvPolynomial σ K ⧸ I := fun n ↦ q (monomial n 1)
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x hx
    clear hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    change q p ∈ Submodule.span K (Set.range v)
    induction p using MvPolynomial.induction_on' with
    | monomial n k =>
        rw [show (monomial n k : MvPolynomial σ K) = k • monomial n 1 by simp [smul_monomial],
          map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
    | add p p' hp hp' =>
        rw [map_add]
        exact Submodule.add_mem _ hp hp'
  let b := Module.Basis.ofSpan hspan
  let inst := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  have e := Fintype.equivOfCardEq (β := Fin d)
    ((Module.finrank_eq_card_basis b).symm.trans (hd.trans (Fintype.card_fin d).symm))
  let b' := b.reindex e
  have hm (l : Fin d) : ∃ m, v m = b' l := by
    rw [show b' l = b (e.symm l) by simp [b']]
    exact Module.Basis.ofSpan_subset hspan (Set.mem_range_self (e.symm l))
  choose m hm using hm
  refine ⟨m, ⟨I, b', fun l ↦ ?_⟩, rfl⟩
  rw [← hm l]
  change q (monomial (m l) 1) = Ideal.Quotient.mk I (Wbar _ K l)
  simp only [q, Ideal.Quotient.mkₐ_eq_mk, Wbar, map_monomial, map_one]

#print axioms affineHilbertChartEquivDatum
#print axioms affineHilbertChartEquivAlgHom
#print axioms affineHilbertChartIdeal_map
#print axioms affineHilbertChartOverlap_iff
#print axioms affineHilbertChartSchemePoints
#print axioms affineHilbertClosedChartEquivAlgHom
#print axioms affineHilbertClosedChartSchemePoints
#print axioms exists_affineHilbertChartPoint_of_field

end

end GonalityDensity
