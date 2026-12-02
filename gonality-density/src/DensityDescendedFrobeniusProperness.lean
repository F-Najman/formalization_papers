import DensityAmbientFrobeniusProperness
import DensityGaloisComponents
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Properness of a descended horizontal divisor and its Frobenius pullback

An irreducible horizontal divisor over a finite field has one geometric
component orbit. The actual twisted Frobenius pullback intersects it
properly, even when the curve automorphism is only geometric.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AffineInvariantQuotient
open Scheme Scheme.IdealSheafData

set_option maxHeartbeats 1000000

namespace GonalityDensity

universe u

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {C₀ A₀ : Scheme.{u}} (c₀ : C₀ ⟶ Spec (.of k)) (a₀ : A₀ ⟶ Spec (.of k))

local notation "g" => Spec.algebraMap k K
local notation "C" => (pullback c₀ g : Scheme)
local notation "A" => (pullback a₀ g : Scheme)
local notation "c" => pullback.snd c₀ g
local notation "a" => pullback.snd a₀ g
local notation "X" => (pullback c a : Scheme)
local notation "X₀" => (pullback c₀ a₀ : Scheme)
local notation "x" => (pullback.fst c a ≫ c)
local notation "x₀" => (pullback.fst c₀ a₀ ≫ c₀)
local notation "δ" => productDescent c₀ a₀ g
local notation "σₛ" => specComap K (K ≃ₐ[k] K)

/-- The scalar Galois automorphism on the product of the two geometric factors. -/
def galoisOnProduct (σ : K ≃ₐ[k] K) : X ⟶ X :=
  pullback.map c a c a (galoisOnBaseChange c₀ σ) (galoisOnBaseChange a₀ σ) (σₛ σ)
    (galoisOnBaseChange_snd c₀ σ).symm (galoisOnBaseChange_snd a₀ σ).symm

instance (σ : K ≃ₐ[k] K) : IsIso (galoisOnProduct c₀ a₀ σ) := by
  have : IsIso (σₛ σ) := ⟨⟨σₛ σ⁻¹, by rw [← specComap_mul, mul_inv_cancel, specComap_one],
    by rw [← specComap_mul, inv_mul_cancel, specComap_one]⟩⟩
  unfold galoisOnProduct
  infer_instance

@[reassoc (attr := simp)]
theorem galoisOnProduct_fst (σ : K ≃ₐ[k] K) :
    galoisOnProduct c₀ a₀ σ ≫ pullback.fst c a = pullback.fst c a ≫ galoisOnBaseChange c₀ σ := by
  simp [galoisOnProduct]

@[reassoc (attr := simp)]
theorem galoisOnProduct_snd (σ : K ≃ₐ[k] K) :
    galoisOnProduct c₀ a₀ σ ≫ pullback.snd c a = pullback.snd c a ≫ galoisOnBaseChange a₀ σ := by
  simp [galoisOnProduct]

@[reassoc (attr := simp)]
theorem galoisOnProduct_descent (σ : K ≃ₐ[k] K) :
    galoisOnProduct c₀ a₀ σ ≫ δ = δ := by
  apply pullback.hom_ext <;> simp [productDescent]

set_option backward.isDefEq.respectTransparency false in
/-- The ambient action preserves the support of every descended divisor. -/
theorem galoisOnProduct_mapsTo_support_comap (σ : K ≃ₐ[k] K) (I₀ : (X₀).IdealSheafData) :
    let Z := I₀.comap δ
    Set.MapsTo (galoisOnProduct c₀ a₀ σ) (Z.support : Set X) (Z.support : Set X) := by
  intro Z y hy
  change _ ∈ ((I₀.comap δ).support : Set X) at hy ⊢
  rw [support_comap] at hy ⊢
  change δ y ∈ (I₀.support : Set X₀) at hy
  change (galoisOnProduct c₀ a₀ σ ≫ δ) y ∈ (I₀.support : Set X₀)
  rwa [galoisOnProduct_descent]

set_option backward.isDefEq.respectTransparency false in
/-- The geometric components of an irreducible descended divisor form one
orbit under the ambient scalar automorphisms. -/
theorem exists_galoisOnProduct_image_eq_of_comap [IsGalois k K]
    (I₀ : (X₀).IdealSheafData) [IrreducibleSpace I₀.subscheme]
    [QuasiCompact (I₀.subschemeι ≫ x₀)] [LocallyOfFiniteType (I₀.subschemeι ≫ x₀)]
    {U V : Set X} (hU : U ∈ ambientDivisorComponents (I₀.comap δ))
    (hV : V ∈ ambientDivisorComponents (I₀.comap δ)) :
    ∃ σ : K ≃ₐ[k] K, (galoisOnProduct c₀ a₀ σ : X → X) '' U = V := by
  let Z := I₀.comap δ
  let j := Z.subschemeι
  let p₀ := I₀.subschemeι ≫ x₀
  let r := subschemeMap Z I₀ δ (I₀.le_map_comap δ)
  let H := isPullback_productDescent c₀ a₀ g
  have P : IsPullback r (j ≫ x) p₀ g :=
    (I₀.isPullback_comap_subschemeι δ).flip.paste_vert H.flip
  let E := P.isoPullback
  have hr : E.hom ≫ pullback.fst p₀ g = r := P.isoPullback_hom_fst
  have hb : E.hom ≫ pullback.snd p₀ g = j ≫ x := P.isoPullback_hom_snd
  have hCompat (σ : K ≃ₐ[k] K) :
      E.hom ≫ galoisOnBaseChange p₀ σ ≫ E.inv ≫ j = j ≫ galoisOnProduct c₀ a₀ σ := by
    have ht (f : pullback p₀ g ⟶ X₀) (h : E.hom ≫ f = j ≫ δ) : E.inv ≫ j ≫ δ = f := by
      rw [← h, Iso.inv_hom_id_assoc]
    have ht₀ : E.inv ≫ j ≫ δ = pullback.fst p₀ g ≫ I₀.subschemeι :=
      ht _ (by rw [← Category.assoc, hr]; exact (I₀.isPullback_comap_subschemeι δ).w.symm)
    have ht₁ : E.inv ≫ j ≫ x = pullback.snd p₀ g := by rw [← hb, Iso.inv_hom_id_assoc]
    apply H.hom_ext
    · simp only [Category.assoc, ht₁, galoisOnBaseChange_snd, galoisOnProduct_fst_assoc]
      simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ σₛ σ) hb
    · simp only [Category.assoc, ht₀, galoisOnBaseChange_fst_assoc, galoisOnProduct_descent]
      rw [← Category.assoc E.hom, hr]
      exact (I₀.isPullback_comap_subschemeι δ).w.symm
  obtain ⟨U', hU', rfl⟩ := hU
  obtain ⟨V', hV', rfl⟩ := hV
  let e := E.schemeIsoToHomeo
  have hU'' : e '' U' ∈ irreducibleComponents ↥(pullback p₀ g) :=
    (e.irreducibleComponentsEquiv ⟨U', hU'⟩).property
  have hV'' : e '' V' ∈ irreducibleComponents ↥(pullback p₀ g) :=
    (e.irreducibleComponentsEquiv ⟨V', hV'⟩).property
  obtain ⟨σ, hσ⟩ := exists_geometric_component_conjugacy p₀ hU'' hV''
  refine ⟨σ, ?_⟩
  have he (z : Z.subscheme) :
      j (e.symm (galoisOnBaseChange p₀ σ (e z))) = galoisOnProduct c₀ a₀ σ (j z) := by
    change j (E.inv (galoisOnBaseChange p₀ σ (E.hom z))) = _
    exact congrArg (fun f : Z.subscheme ⟶ X ↦ f z) (hCompat σ)
  change (galoisOnProduct c₀ a₀ σ : X → X) '' (j '' U') = j '' V'
  calc
    _ = (fun z ↦ galoisOnProduct c₀ a₀ σ (j z)) '' U' := Set.image_image _ _ _
    _ = (fun z ↦ j (e.symm (galoisOnBaseChange p₀ σ (e z)))) '' U' := by
      rw [show (fun z ↦ galoisOnProduct c₀ a₀ σ (j z)) =
        (fun z ↦ j (e.symm (galoisOnBaseChange p₀ σ (e z)))) from funext fun z ↦ (he z).symm]
    _ = j '' (e.symm '' (galoisOnBaseChange p₀ σ '' (e '' U'))) := by simp only [Set.image_image]
    _ = j '' V' := by
      rw [hσ]
      have heV : e.symm '' (e '' V') = V' := by
        rw [Set.image_image]
        ext y
        simp only [Set.mem_image, Homeomorph.symm_apply_apply, exists_eq_right]
      rw [heV]

section Frobenius

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

theorem baseChangedFrobenius_eq_geometricQPowerFrobenius {D : Scheme.{u}}
    (d : D ⟶ Spec (.of k)) :
    baseChangedFrobenius g e he d = geometricQPowerFrobenius d g e he := by
  apply pullback.hom_ext <;> simp [geometricQPowerFrobenius, baseChangedFrobenius]

local notation "FC" => baseChangedFrobenius g e he c₀
local notation "FA" => baseChangedFrobenius g e he a₀
local notation "simultaneous" => productEndomorphism c a FC FA
  (baseChangedFrobenius_snd g e he c₀) (baseChangedFrobenius_snd g e he a₀)

/-- The simultaneous geometric Frobenius preserves the support of a Cartier divisor
defined over the finite field. -/
theorem mem_support_comap_iff_simultaneous_frobenius
    {I₀ : (X₀).IdealSheafData} (hI : I₀.IsEffectiveCartier) (z : X) :
    z ∈ ((I₀.comap δ).support : Set X) ↔ simultaneous z ∈ ((I₀.comap δ).support : Set X) := by
  let Z := I₀.comap δ
  have hpow : Z.comap simultaneous = Z ^ (p ^ e) := by
    rw [show Z = I₀.comap δ from rfl, ← comap_comp, productDescent_frobenius,
      comap_comp, comap_iterateFrobenius_eq_pow hI, comap_pow]
  have hsupport : (Z.comap simultaneous).support = Z.support := by
    rw [hpow, support_pow _ _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  change z ∈ (Z.support : Set X) ↔ simultaneous z ∈ (Z.support : Set X)
  conv_lhs => rw [← hsupport]
  rw [support_comap, Closeds.coe_preimage, Set.mem_preimage]

private theorem isUniversalHomeomorphism_simultaneous :
    IsUniversalHomeomorphism simultaneous := by
  let H := isPullback_productDescent c₀ a₀ g
  let E := H.flip.isoPullback
  have hEfst : E.hom ≫ pullback.fst x₀ g = δ := H.flip.isoPullback_hom_fst
  have hEsnd : E.hom ≫ pullback.snd x₀ g = x := H.flip.isoPullback_hom_snd
  have hF : IsUniversalHomeomorphism (baseChangedFrobenius g e he x₀) := by
    rw [baseChangedFrobenius_eq_geometricQPowerFrobenius]
    exact geometricQPowerFrobenius_isUniversalHomeomorphism x₀ g e he
  have h : simultaneous ≫ E.hom = E.hom ≫ baseChangedFrobenius g e he x₀ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChangedFrobenius_fst, hEfst, reassoc_of% hEfst,
        productDescent_frobenius, qPowerFrobenius_eq_iterated]
    · simp [hEsnd, productEndomorphism]
  apply (MorphismProperty.cancel_right_of_respectsIso @IsUniversalHomeomorphism _ E.hom).mp
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ inferInstance hF

set_option backward.isDefEq.respectTransparency false in
/-- The actual mixed Frobenius intersection on a descended horizontal Cartier divisor
is Cartier. The argument uses its finite fibres and the Galois action on components. -/
theorem isEffectiveCartier_mixed_on_descended_horizontal
    [IsGalois k K] [Finite k] [IsProper c₀] [IsProper a₀]
    [SmoothOfRelativeDimension 1 c₀] (r : ℕ) [SmoothOfRelativeDimension r a₀]
    [IsIntegral (pullback c₀ g : Scheme)] {I₀ : (X₀).IdealSheafData}
    [IrreducibleSpace I₀.subscheme] (hI : I₀.IsEffectiveCartier)
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c) :
    let Z := I₀.comap δ
    let u := twistedProductEndomorphism c a τ (geometricQPowerFrobenius a₀ g e he)
      hτ (geometricQPowerFrobenius_snd a₀ g e he)
    ∀ [IsFinite (Z.subschemeι ≫ pullback.snd c a)] [Z.subscheme.IsCohenMacaulay],
      (∃ z : Z.subscheme, pullback.fst c a (Z.subschemeι z) = genericPoint C) →
      ((Z.comap u).comap Z.subschemeι).IsEffectiveCartier := by
  dsimp only
  let Z := I₀.comap δ
  let u := productEndomorphism c a τ FA hτ (baseChangedFrobenius_snd g e he a₀)
  have hu : u = twistedProductEndomorphism c a τ (geometricQPowerFrobenius a₀ g e he)
      hτ (geometricQPowerFrobenius_snd a₀ g e he) := by
    apply pullback.hom_ext <;> simp [u, productEndomorphism, twistedProductEndomorphism,
      baseChangedFrobenius_eq_geometricQPowerFrobenius]
  have huU : IsUniversalHomeomorphism u := hu ▸
    twistedProduct_qPowerFrobenius_isUniversalHomeomorphism c a₀ g e he τ hτ
  have hF := geometricQPowerFrobenius_finite_flat_rank a₀ g p r e he
  have huF : Flat u := hu ▸ MorphismProperty.of_isPullback
    (isPullback_twistedProductEndomorphism c a τ (geometricQPowerFrobenius a₀ g e he)
      hτ (geometricQPowerFrobenius_snd a₀ g e he)).flip hF.2.1
  intro hfin hCM hx
  change ((Z.comap _).comap Z.subschemeι).IsEffectiveCartier
  rw [← hu]
  have hBaseFlat : Flat g := by
    rw [show g = Spec.map (CommRingCat.ofHom (algebraMap k K)) from rfl,
      Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have : Flat δ := MorphismProperty.of_isPullback (isPullback_productDescent c₀ a₀ g) hBaseFlat
  have hZ : Z.IsEffectiveCartier := hI.comap δ
  have hτ' : inv τ ≫ c = c := by
    calc
      inv τ ≫ c = inv τ ≫ τ ≫ c := congrArg (inv τ ≫ ·) hτ.symm
      _ = c := IsIso.inv_hom_id_assoc _ _
  let w := FC ≫ inv τ
  have hwOver : w ≫ c = c := by simp [w, hτ']
  let v := productEndomorphism c a w (𝟙 _) hwOver (Category.id_comp _)
  have hcomp : v ≫ u = simultaneous := by
    apply pullback.hom_ext <;> simp [v, u, w, productEndomorphism]
  have hsU : IsUniversalHomeomorphism simultaneous := isUniversalHomeomorphism_simultaneous c₀ a₀ e he
  have hFC : IsUniversalHomeomorphism FC := by
    rw [baseChangedFrobenius_eq_geometricQPowerFrobenius]
    exact geometricQPowerFrobenius_isUniversalHomeomorphism c₀ g e he
  have hcRank := geometricQPowerFrobenius_finite_flat_rank c₀ g p 1 e he
  have hcFin : IsFinite FC := by
    rw [baseChangedFrobenius_eq_geometricQPowerFrobenius]
    exact hcRank.1
  have hcFlat : Flat FC := by
    rw [baseChangedFrobenius_eq_geometricQPowerFrobenius]
    exact hcRank.2.1
  have hwDom : IsDominant w := by dsimp [w]; infer_instance
  have hw : 1 < w.toRationalMap.topologicalDegree := by
    have hτdeg : (inv τ).toRationalMap.topologicalDegree = 1 := by
      rw [Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank _ (genericPoint C),
        Scheme.Hom.finrank_eq_one_of_isIso]
      rfl
    change 1 < (FC ≫ inv τ).toRationalMap.topologicalDegree
    rw [Scheme.Hom.topologicalDegree_comp, hτdeg, Nat.mul_one,
      Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank _ (genericPoint C)]
    have h := hcRank.2.2 (genericPoint C)
    rw [pow_one, ← baseChangedFrobenius_eq_geometricQPowerFrobenius] at h
    let := Fintype.ofFinite k
    rw [h, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hconj {U V : Set X} (hU : U ∈ ambientDivisorComponents Z)
      (hV : V ∈ ambientDivisorComponents Z) :
      ∃ σ : K ≃ₐ[k] K, (galoisOnProduct c₀ a₀ σ : X → X) '' U = V :=
    exists_galoisOnProduct_image_eq_of_comap c₀ a₀ I₀ hU hV
  have hFiniteDim := topologicalKrullDim_ne_top_of_locallyOfFiniteType x
  obtain ⟨z, hz⟩ := hx
  have : Nonempty Z.subscheme := ⟨z⟩
  obtain ⟨n, hDim⟩ := exists_ambientDivisorComponents_dim_eq_of_conjugacy Z hFiniteDim (by
    intro U hU V hV
    obtain ⟨σ, hσ⟩ := hconj hU hV
    exact ⟨(galoisOnProduct c₀ a₀ σ).homeomorph, hσ⟩)
  have hDisj := disjoint_ambientDivisorComponents_of_horizontal_frobenius
    (pullback.fst c a) (pullback.snd c a) c Z ⟨z, hz⟩ u simultaneous v
    (mem_support_comap_iff_simultaneous_frobenius c₀ a₀ e he hI) hcomp w hw
    (by simp [v, productEndomorphism]) (by simp [v, productEndomorphism]) hwOver (by
      intro U hU V hV
      obtain ⟨σ, hσ⟩ := hconj hU hV
      exact ⟨galoisOnProduct c₀ a₀ σ, galoisOnBaseChange c₀ σ, galoisOnBaseChange a₀ σ,
        σₛ σ, inferInstance, inferInstance, inferInstance, galoisOnProduct_fst _ _ _,
        galoisOnProduct_snd _ _ _, galoisOnBaseChange_snd _ _, hσ,
        galoisOnProduct_mapsTo_support_comap _ _ _ _⟩)
  have hDim' (W : Set X) (hW : W ∈ ambientDivisorComponents (Z.comap u)) :
      topologicalKrullDim W = n := by
    rw [ambientDivisorComponents_comap_universalHomeomorphism] at hW
    obtain ⟨U, hU, rfl⟩ := hW
    let eu := IsUniversalHomeomorphism.homeomorph u
    have heq : eu.symm '' U = u ⁻¹' U := congrFun eu.image_symm U
    change topologicalKrullDim (u ⁻¹' U) = n
    rw [← heq]
    exact (eu.symm.image U).isHomeomorph.topologicalKrullDim_eq.symm.trans (hDim U hU)
  exact isEffectiveCartier_comap_of_disjoint_equidimensional_components (hZ.comap u) n hDim hDim' hDisj

#print axioms exists_galoisOnProduct_image_eq_of_comap
#print axioms mem_support_comap_iff_simultaneous_frobenius
#print axioms isEffectiveCartier_mixed_on_descended_horizontal

end Frobenius

end
end GonalityDensity

