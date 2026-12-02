import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Charpoly.Lsmul
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.RingTheory.PowerBasis
import Mathlib.RingTheory.AdjoinRoot

/-! # Characteristic polynomials through finite free coordinate extensions -/

namespace GonalityDensity

open Polynomial
open scoped Polynomial

variable {K A B ι : Type*} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Module.Finite K A] [Module.Finite K B]

/-- A finite free algebra extension repeats the multiplication characteristic
polynomial of a base element once for each basis vector. -/
theorem charpoly_lmul_algebraMap_of_basis [Fintype ι] (b : Module.Basis ι A B) (x : A) :
    (Algebra.lmul K B (algebraMap A B x)).charpoly =
      (Algebra.lmul K A x).charpoly ^ Fintype.card ι := by
  classical
  have h := (b.equivFun).charpoly_lsmul_eq (k := K) x
  have he : Algebra.lsmul K K (ι → A) x =
      LinearMap.piMap (fun _ : ι ↦ Algebra.lmul K A x) := by
    ext
    rfl
  have hmap : Algebra.lmul K B (algebraMap A B x) = Algebra.lsmul K K B x := by
    ext y
    exact (Algebra.smul_def x y).symm
  rw [hmap, h, he, LinearMap.charpoly_piMap, Finset.prod_const, Finset.card_univ]

private theorem eval_charpoly_lmul_eq_norm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (z : S) (t : R) :
    (Algebra.lmul R S z).charpoly.eval t = Algebra.norm R (algebraMap R S t - z) := by
  rw [LinearMap.eval_charpoly, Algebra.norm_apply]
  congr 1
  ext y
  simp [Algebra.smul_def]

/-- If multiplication by an adjoined root has characteristic polynomial
`(Y^a - x)^m` over the original algebra, its characteristic polynomial over the ground
field is obtained by substituting `Y^a` into that of `x` and taking the `m`th power. -/
theorem charpoly_lmul_of_relative_root_polynomial [Infinite K]
    [Module.Free A B] [Module.Finite A B] (z : B) (x : A) (a m : ℕ)
    (h : (Algebra.lmul A B z).charpoly = ((X : A[X]) ^ a - C x) ^ m) :
    (Algebra.lmul K B z).charpoly =
      ((Algebra.lmul K A x).charpoly.comp ((X : K[X]) ^ a)) ^ m := by
  apply Polynomial.funext
  intro t
  rw [eval_pow, eval_comp, eval_pow, eval_X, eval_charpoly_lmul_eq_norm,
    eval_charpoly_lmul_eq_norm, ← Algebra.norm_norm (S := A)]
  have ht := congrArg (Polynomial.eval (algebraMap K A t)) h
  rw [eval_charpoly_lmul_eq_norm, eval_pow, eval_sub, eval_pow, eval_X, eval_C,
    ← map_pow, ← IsScalarTower.algebraMap_apply] at ht
  rw [ht, map_pow]

/-- On a basis consisting of independent blocks of powers of the same root,
the relative characteristic polynomial is a power of its monic equation. -/
theorem relative_charpoly_lmul_of_root_blocks [Fintype ι] {a : ℕ} (ha : 0 < a)
    (z : B) (x : A) (hz : z ^ a = algebraMap A B x)
    (b : Module.Basis (ι × Fin a) A B)
    (hb : ∀ j i, b (j,i) = b (j,⟨0,ha⟩) * z ^ i.val) :
    letI := Module.Free.of_basis b
    letI := Module.Finite.of_basis b
    (Algebra.lmul A B z).charpoly = ((X : A[X]) ^ a - C x) ^ Fintype.card ι := by
  classical
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  nontriviality A
  let f := (X : A[X]) ^ a - C x
  have hm : f.Monic := monic_X_pow_sub_C x (ne_of_gt ha)
  have hd : f.natDegree = a := natDegree_X_pow_sub_C x
  let S := AdjoinRoot f
  let u := AdjoinRoot.root f
  let pb := AdjoinRoot.powerBasis' hm
  let : Module.Free A S := hm.free_adjoinRoot
  let : Module.Finite A S := hm.finite_adjoinRoot
  let c : Module.Basis (Fin a) A S := pb.basis.reindex (finCongr hd)
  have hc (i : Fin a) : c i = u ^ i.val := by
    simp only [c, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, pb,
      AdjoinRoot.powerBasis'_gen, u]
    rfl
  have hEval : f.aeval u = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hu : u ^ a = algebraMap A S x := by
    apply sub_eq_zero.mp
    change u ^ a - AdjoinRoot.of f x = 0
    simpa [f] using hEval
  have hχ : (Algebra.lmul A S u).charpoly = f := by
    change (Algebra.lmul A S pb.gen).charpoly = f
    rw [pb.charpoly_lmul_gen]
    apply minpoly.eq_of_linearIndependent A u hm hEval a (degree_X_pow_sub_C ha x)
    rw [← show (⇑c : Fin a → S) = (fun i ↦ u ^ i.val) from funext hc]
    exact c.linearIndependent
  let C₀ := Pi.basis (fun _ : ι ↦ c)
  let E := b.equiv C₀ (Equiv.sigmaEquivProd ι (Fin a)).symm
  have hE (j : ι) (i : Fin a) (l : ι) : E (b (j,i)) l = if l = j then u ^ i.val else 0 := by
    simp [E,C₀,Pi.basis_apply,hc,Pi.single_apply]
  have hConj : E.conj (Algebra.lmul A B z) =
      LinearMap.piMap (fun _ : ι ↦ Algebra.lmul A S u) := by
    suffices hComm : E.toLinearMap ∘ₗ Algebra.lmul A B z =
        LinearMap.piMap (fun _ : ι ↦ Algebra.lmul A S u) ∘ₗ E.toLinearMap by
      apply LinearMap.ext
      intro y
      have h := LinearMap.congr_fun hComm (E.symm y)
      simpa [LinearEquiv.conj_apply] using h
    apply b.ext
    rintro ⟨j,i⟩
    ext l
    change E (z * b (j,i)) l = u * E (b (j,i)) l
    by_cases hlt : i.val + 1 < a
    · let i' : Fin a := ⟨i.val + 1,hlt⟩
      have hzbi : z * b (j,i) = b (j,i') := by
        rw [hb j i, hb j i', show i'.val = i.val + 1 from rfl, pow_succ']
        ac_rfl
      rw [hzbi,hE,hE]
      split <;> simp [i',pow_succ']
    · have hia : i.val + 1 = a := by omega
      have hzbi : z * b (j,i) = x • b (j,⟨0,ha⟩) := by
        rw [hb j i, ← mul_left_comm, ← pow_succ', hia, hz, Algebra.smul_def,mul_comm]
      rw [hzbi,map_smul,Pi.smul_apply,hE,hE]
      by_cases hl : l = j
      · simp [hl, Algebra.smul_def, ← pow_succ', hia, hu]
      · simp [hl]
  rw [← LinearEquiv.charpoly_conj E, hConj, LinearMap.charpoly_piMap]
  change (∏ _ : ι, (Algebra.lmul A S u).charpoly) = _
  simp only [hχ, f, Finset.prod_const, Finset.card_univ]

end GonalityDensity

#print axioms GonalityDensity.charpoly_lmul_algebraMap_of_basis
#print axioms GonalityDensity.charpoly_lmul_of_relative_root_polynomial
#print axioms GonalityDensity.relative_charpoly_lmul_of_root_blocks
