import Theorem13bComponents
import Theorem13bArithmeticComparison

/-! # The geometric fibres of the arithmetic noncuspidal quotient -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaTameAction Theorem12FullLevel IgusaAuxiliaryModuli IgusaTameCuspInertia
open NajmanSupersingular.YOneModel
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)
local notation "R" => DVR p
private abbrev h3 := (by decide : 3 ≤ 4).trans hl
local notation "q" => arithmeticCoarseProjection N G p hg hl
abbrev arithmeticOpenStructure := coarseAffineJ N p G hg hl ≫ Spec.algebraMap R (Polynomial R)
local notation "f₀" => arithmeticOpenStructure N p G hg hl
variable {K : Type} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of (DVR p))) (hn : (N : K) ≠ 0)
variable (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
include hd hn in
/-- Each geometric fibre of the arithmetic open quotient is irreducible as soon
as the fine one-point curve is connected, even in residue characteristics dividing |G|. -/
theorem arithmeticOpenFibre_irreducible [ConnectedSpace (geometricCurve N K)] :
    IrreducibleSpace (pullback f₀ t : Scheme) := by
  classical
  let V := family N (goodPrimeLevel N p hg) (h3 N hl)
  let σ := arithmeticAction N (goodPrimeLevel N p hg) (h3 N hl) G
  let _ : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
  have : IsAffine V.base := goodPrimeFamily_affine N p hg hl
  have : Surjective q := inferInstanceAs (Surjective (affineSchemeQuotientπ σ))
  have hq : q ≫ f₀ = V.structureMap := by
    change q ≫ coarseAffineJ N p G hg hl ≫ _ = _
    rw [← Category.assoc, coarseAffineJ_comp, goodPrimeAffineJ_over]
  let a : Over.mk V.structureMap ⟶ Over.mk f₀ := Over.homMk q hq
  let b := ((Over.pullback t).map a).left
  have : Surjective b := MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left t a).flip
    (inferInstance : Surjective q)
  let e := fieldIso N (goodPrimeLevel N p hg) t hn (h3 N hl)
  let j := e.inv ≫ b
  have : Surjective j := inferInstanceAs (Surjective (e.inv ≫ b))
  have hj (g : G) : (schemeIso hn (h3 N hl) g.val).hom ≫ j = j := by
    apply pullback.hom_ext
    · have he : j ≫ pullback.fst f₀ t = fieldProjection N (goodPrimeLevel N p hg) t hn (h3 N hl) ≫ q := by
        simp [j,b,a,fieldProjection,e,V,Category.assoc]
      change (_ ≫ j) ≫ pullback.fst f₀ t = j ≫ pullback.fst f₀ t
      have h := fieldProjection_action (goodPrimeLevel N p hg) t hn (h3 N hl) G (MulOpposite.op g)
      change (schemeIso hn (h3 N hl) g.val).hom ≫ fieldProjection N _ t hn _ =
        fieldProjection N _ t hn _ ≫ (σ (MulOpposite.op g)).asIso.hom at h
      rw [Category.assoc, he, ← Category.assoc, h, Category.assoc]
      exact congrArg (_ ≫ ·) (affineSchemeQuotientπ_invariant σ (MulOpposite.op g))
    · have he : j ≫ pullback.snd f₀ t = (fullLevelSchemeOver K N hn (h3 N hl)).hom := by
        change e.inv ≫ b ≫ pullback.snd f₀ t = _ 
        rw [show b ≫ pullback.snd f₀ t = pullback.snd V.structureMap t from Over.w _, ← fieldIso_over N (goodPrimeLevel N p hg) t hn (h3 N hl), Iso.inv_hom_id_assoc]
      change (_ ≫ j) ≫ pullback.snd f₀ t = j ≫ pullback.snd f₀ t
      rw [Category.assoc, he, schemeIso_over]
  have : NeZero (N : K) := ⟨hn⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let η := hw.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : Kˣ) : K) N := by
    change IsPrimitiveRoot (((hw.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hw.val_toRootsOfUnity_coe]
  let x := cuspMarkPoint K N η hη hn
  let i := componentInclusion K N hn (h3 N hl) x
  have : IsIntegral (component K N hn (h3 N hl) x) := component_integral K N hn (h3 N hl) x
  have : Surjective (i ≫ j) := component_surjects hn hl G hd j hj x
  exact (i ≫ j).surjective.irreducibleSpace (i ≫ j).continuous

include hd in
/-- All good positive-characteristic geometric fibres of the arithmetic open are irreducible. -/
theorem arithmeticOpenSpecial_irreducible [CharP K p] :
    IrreducibleSpace (pullback f₀ t : Scheme) := by
  have : IsIntegral (geometricCurve N K) := IgusaTameConnected.yOne_integral K p N hl hg
  exact arithmeticOpenFibre_irreducible N p G hg hl t ((CharP.cast_eq_zero_iff K p N).not.mpr hg) hd

#print axioms arithmeticOpenFibre_irreducible
#print axioms arithmeticOpenSpecial_irreducible
end
end Theorem13
