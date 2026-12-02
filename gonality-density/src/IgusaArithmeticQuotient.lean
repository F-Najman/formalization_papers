import IgusaPoonenBound
import IgusaFiniteJInteriorHesse
import Mathlib.FieldTheory.Galois.Infinite

/-! # Descent of a Galois orbit on a finite Igusa level to the quotient field -/

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open scoped WeierstrassCurve
open IgusaAllTame IgusaAuxiliaryCurve IgusaAuxiliaryModuli IgusaMarkedTower IgusaGonality
open IgusaFiniteJInterior

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Descent

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L]
    [Algebra k L] [IsScalarTower k F L]

private abbrev specAlgMap (A B : Type) [Field A] [Field B] [Algebra A B] :
    Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable {Y : Scheme} [IsIntegral Y] [Y.Over (Spec (.of k))]
    (a : Spec (.of L) ⟶ Y)
    (ha : a (closedPoint L) = genericPoint Y)

private def genericPointRingHom : Y.functionField ⟶ CommRingCat.of L :=
  eqToHom (congrArg (fun y : Y ↦ Y.presheaf.stalk y) ha.symm) ≫
    Scheme.stalkClosedPointTo a

private theorem genericPointRingHom_spec :
    Spec.map (genericPointRingHom a ha) ≫ Y.fromSpecStalk (genericPoint Y) = a := by
  unfold genericPointRingHom
  change Spec.map (eqToHom (congrArg (fun y : Y ↦ Y.presheaf.stalk y) ha.symm) ≫
    Scheme.stalkClosedPointTo a) ≫ Y.fromSpecStalk (genericPoint Y) = a
  rw [Spec.map_comp, Category.assoc]
  have h : Spec.map (eqToHom (congrArg (fun y : Y ↦ Y.presheaf.stalk y) ha.symm)) ≫
      Y.fromSpecStalk (genericPoint Y) = Y.fromSpecStalk (a (closedPoint L)) := by
    generalize genericPoint Y = x at ha ⊢
    subst x
    simp
  rw [h, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

/-- A field-valued point with transcendental value on a finite coordinate is generic. -/
theorem genericPoint_eq_of_transcendental_section
    (hk : a ≫ (Y ↘ Spec (.of k)) = specAlgMap k L) (s : Γ(Y, ⊤))
    [IsFinite (IgusaFiniteJInterior.sectionMap (K := k) Y s)]
    (hs : Transcendental k ((Scheme.ΓSpecIso (.of L)).hom (a.appTop s))) :
    a (closedPoint L) = genericPoint Y := by
  let : (Spec (.of L)).Over (Spec (.of k)) := ⟨specAlgMap k L⟩
  let : a.IsOver (Spec (.of k)) := ⟨hk⟩
  let j := IgusaFiniteJInterior.sectionMap (K := k) Y s
  have hj : IsFinite j := inferInstance
  have he : a ≫ j = Spec.map (CommRingCat.ofHom
      ((Polynomial.aeval (R := k) ((Scheme.ΓSpecIso (.of L)).hom (a.appTop s))).toRingHom)) := by
    change a ≫ IgusaFiniteJInterior.sectionMap (K := k) Y s = _
    rw [IgusaFiniteJInterior.sectionMap_comp]
    exact IgusaFiniteJInterior.sectionMap_spec (a.appTop s)
  have hc : IsDominant (a ≫ j) := by
    rw [he]
    exact ⟨RingHom.denseRange_comap_of_injective _ (transcendental_iff_injective.mp hs)⟩
  have hjd : IsDominant j := IsDominant.of_comp a j
  have hclosed : closedPoint L = genericPoint (Spec (.of L)) := Subsingleton.elim _ _
  have hx : j (a (closedPoint L)) = genericPoint (Spec (.of (Polynomial k))) := by
    rw [hclosed]
    exact (a ≫ j).genericPoint_eq_of_isDominant
  have hη : j (genericPoint Y) = genericPoint (Spec (.of (Polynomial k))) :=
    j.genericPoint_eq_of_isDominant
  exact ((j.isDiscrete_preimage_singleton _).eq_of_specializes
    (genericPoint_specializes (a (closedPoint L))) hη hx).symm

private def genericPointAlgHom
    (hk : a ≫ (Y ↘ Spec (.of k)) = specAlgMap k L) :
    Y.functionField →ₐ[k] L where
  __ := (genericPointRingHom a ha).hom
  commutes' c := by
    have hc : Spec.map (genericPointRingHom a ha) ≫
        (Y.fromSpecStalk (genericPoint Y) ≫ (Y ↘ Spec (.of k))) = specAlgMap k L := by
      rwa [← Category.assoc, genericPointRingHom_spec]
    rw [Y.fromSpecStalk_genericPoint_comp_over (k := k), ← Spec.map_comp, Spec.map_inj] at hc
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) c

/-- A generic point of a scheme over k, defined over a Galois extension of F and
fixed by every automorphism over F, induces an embedding into F. -/
def functionFieldDescend [IsGalois F L]
    (hk : a ≫ (Y ↘ Spec (.of k)) = specAlgMap k L)
    (hfix : ∀ σ : L ≃ₐ[F] L, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a) :
    Y.functionField →ₐ[k] F := by
  let φ := genericPointAlgHom a ha hk
  let φ' : Y.functionField →ₐ[k] (⊥ : IntermediateField F L) :=
    φ.codRestrict ((⊥ : IntermediateField F L).toSubalgebra.restrictScalars k) (fun x ↦ by
      apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
      intro σ
      have h := hfix σ
      rw [← genericPointRingHom_spec a ha, ← Category.assoc, ← Spec.map_comp, cancel_mono,
        Spec.map_inj] at h
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x)
  exact ((IntermediateField.botEquiv F L).restrictScalars k).toAlgHom.comp φ'

end Descent

section ModularQuotient

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [IsGalois F L]
variable {p N : ℕ} [Fact p.Prime] [CharP k p] (hN : 0 < N) (ht : ¬ p ∣ N)

private local instance presentationNeZero : NeZero (presentationLevel p N) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

variable (hNM : N ∣ presentationLevel p N)

local notation "T" => presentationMark k p N hN ht

variable (e : ℕ) (ρ : (L ≃ₐ[F] L) →* LevelGroup p e N)
local notation "r" => tameReduction p e hNM
local notation "H" => IgusaPoonen.signEnlargement ρ.range

/-- If the Galois conjugates of a generic fine marking are obtained by changing
the marking in the finite image, the sign-enlarged proper modular quotient has
function field embedded in F. The comparison uses the actual affine quotient. -/
def modularQuotientFieldDescend
    (a : Spec (.of L) ⟶ affineChart T e)
    (ha : a (closedPoint L) = genericPoint (affineChart T e))
    (hk : a ≫ (affineChart T e ↘ Spec (.of k)) = specAlgMap k L)
    (horbit : ∀ σ : L ≃ₐ[F] L, ∃ g : LevelGroup p e (presentationLevel p N),
      r g ∈ ρ.range ∧
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a ≫ (chartAction T e g).asIso.hom) :
    (modularQuotient k p N hN ht e H).toScheme.functionField →ₐ[k] F := by
  let q := affineProjection T hNM e H
  let Y := modularAffineQuotient k p N hN ht e H
  have ha' : (a ≫ q) (closedPoint L) = genericPoint Y := by
    change q (a (closedPoint L)) = genericPoint Y
    rw [ha]
    exact q.genericPoint_eq_of_isDominant
  have hk' : (a ≫ q) ≫ (Y ↘ Spec (.of k)) = specAlgMap k L := by
    rw [Category.assoc, (projectionOver T hNM e H).1]
    exact hk
  have hfix (σ : L ≃ₐ[F] L) : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (a ≫ q) = a ≫ q := by
    obtain ⟨g, hg, heg⟩ := horbit σ
    have hg' : g ∈ Subgroup.comap r H := by
      exact (show ρ.range ≤ H from le_sup_left) hg
    let g' : Subgroup.comap r H := ⟨g, hg'⟩
    rw [← Category.assoc, heg, Category.assoc]
    exact congrArg (a ≫ ·) (affineSchemeQuotientπ_invariant (presentationAction T hNM e H) g')
  exact (functionFieldDescend (a ≫ q) ha' hk' hfix).comp
    (modularQuotientAffineFieldEquiv k p N hN ht e H).toAlgHom

/-- The projection of the fine chart to the component carrying the universal
tame elliptic curve. -/
def chartTameProjection (e : ℕ) : affineChart T e ⟶ (T).base :=
  match e with
  | 0 => 𝟙 _
  | n+1 => (T).projection n

/-- The j-invariant on the fine chart, pulled back along the Igusa projection
at positive exponent. -/
def chartJSection (e : ℕ) : Γ(affineChart T e, ⊤) :=
  match e with
  | 0 => (IgusaAuxiliaryOrdinary.markedFamily T).curve.j
  | n+1 => ((T).projection n).appTop (IgusaAuxiliaryOrdinary.markedFamily T).curve.j

instance finite_chartJSection (e : ℕ) :
    IsFinite (sectionMap (K := k) (affineChart T e) (chartJSection hN ht e)) := by
  cases e with
  | zero => exact isFinite_affineJ T
  | succ n =>
    change IsFinite (sectionMap (K := k) ((T).positive n)
      (((T).projection n).appTop (IgusaAuxiliaryOrdinary.markedFamily T).curve.j))
    rw [← sectionMap_comp ((T).positive n) (T).base ((T).projection n)]
    exact isFinite_positive_affineJ T n

omit [Algebra k F] [IsScalarTower k F L] [IsGalois F L] in
/-- A pointed family map realizing the underlying elliptic fibre of a fine point
evaluates the modular j-coordinate at the original curve's j-invariant. -/
theorem chartJ_eval_of_elliptic_family
    (a : Spec (.of L) ⟶ affineChart T e)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (f : EllObj.mk (Spec (.of L)) (specAlgMap k L) (W⁄L).toEllipticCurveGeom ⟶
      IgusaAuxiliaryOrdinary.markedFamily T)
    (hf : f.base = a ≫ chartTameProjection hN ht e) :
    (Scheme.ΓSpecIso (.of L)).hom (a.appTop (chartJSection hN ht e)) =
      algebraMap F L W.j := by
  have hj : a.appTop (chartJSection hN ht e) = (W⁄L).toEllipticCurveGeom.j := by
    have h := EllipticCurveGeom.appTop_j_of_isPullback f.isPullback f.zero_total
    rw [hf] at h
    cases e with
    | zero =>
      change (a ≫ 𝟙 _).appTop (IgusaAuxiliaryOrdinary.markedFamily T).curve.j = _ at h
      rw [Category.comp_id] at h
      exact h
    | succ n =>
      change (a ≫ (T).projection n).appTop (IgusaAuxiliaryOrdinary.markedFamily T).curve.j = _ at h
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      exact h
  rw [hj, WeierstrassCurve.j_toEllipticCurveGeom, Iso.inv_hom_id_apply]
  exact W.map_j (algebraMap F L)

/-- A fine marked point with transcendental j-value gives the proper quotient
field embedding as soon as its Galois orbit is accounted for by the level action. -/
def modularQuotientFieldDescendOfNonconstantJ
    (a : Spec (.of L) ⟶ affineChart T e)
    (hk : a ≫ (affineChart T e ↘ Spec (.of k)) = specAlgMap k L)
    (hJ : Transcendental k ((Scheme.ΓSpecIso (.of L)).hom (a.appTop (chartJSection hN ht e))))
    (horbit : ∀ σ : L ≃ₐ[F] L, ∃ g : LevelGroup p e (presentationLevel p N),
      r g ∈ ρ.range ∧
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a ≫ (chartAction T e g).asIso.hom) :
    (modularQuotient k p N hN ht e H).toScheme.functionField →ₐ[k] F :=
  modularQuotientFieldDescend hN ht hNM e ρ a
    (genericPoint_eq_of_transcendental_section a hk _ hJ) hk horbit

end ModularQuotient

#print axioms genericPoint_eq_of_transcendental_section
#print axioms functionFieldDescend
#print axioms modularQuotientFieldDescend
#print axioms modularQuotientFieldDescendOfNonconstantJ
#print axioms chartJ_eval_of_elliptic_family

end
end IgusaArithmetic
