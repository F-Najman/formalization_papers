import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Galois descent in the sporadic isogeny construction

The Vélu quotient isogeny descends over a field whose Galois group preserves the kernel.
A Galois-fixed point on the quotient descends over the same field.

This file accompanies Section 6 of Filip Najman's paper
<https://hexagonmath.org/2611.01082v1>. Check with `lake env lean` from a built
Tau Ceti checkout at `0f7badd622bda95ada899548faae284fd15f0cde`.
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve

namespace SporadicIsogenyDescent

section Isogeny

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]
variable [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic]
variable (C : AddSubgroup ((W⁄K)⁄K).toAffine.Point) [Finite C]

/-- Stability of a Vélu kernel under coefficient automorphisms. -/
def StableKernel : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (P : (W⁄K).toAffine.Point), Point.equivBaseChangeSelf _ P ∈ C →
    Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) P) ∈ C

omit [DecidableEq K] in
private theorem castTarget_genericCoordinates (A B B' : WeierstrassCurve K) (h : B = B')
    (φ : Isogeny A.toAffine B.toAffine) :
    let ψ := cast (congrArg (fun T : WeierstrassCurve K ↦ Isogeny A.toAffine T.toAffine) h) φ
    ψ.fieldPullback B'.toAffine.genericX = φ.fieldPullback B.toAffine.genericX ∧
      ψ.fieldPullback B'.toAffine.genericY = φ.fieldPullback B.toAffine.genericY := by
  subst B'
  exact ⟨rfl, rfl⟩

omit [IsGalois F K] [DecidableEq K] [W.IsElliptic] in
private theorem galoisEquivariant_of_coordinates (V : WeierstrassCurve F)
    (φ : Isogeny (W⁄K).toAffine (V⁄K).toAffine) (σ : K ≃ₐ[F] K)
    (hX : W.functionFieldGaloisAction σ (φ.fieldPullback (V⁄K).toAffine.genericX) =
      φ.fieldPullback (V⁄K).toAffine.genericX)
    (hY : W.functionFieldGaloisAction σ (φ.fieldPullback (V⁄K).toAffine.genericY) =
      φ.fieldPullback (V⁄K).toAffine.genericY) :
    ∀ z, W.functionFieldGaloisAction σ (φ.fieldPullback z) =
      φ.fieldPullback (V.functionFieldGaloisAction σ z) := by
  have h : (W.functionFieldGaloisAction σ).toRingHom.comp φ.fieldPullback.toRingHom =
      φ.fieldPullback.toRingHom.comp (V.functionFieldGaloisAction σ).toRingHom := by
    apply Affine.FunctionField.ringHom_ext
    · intro a
      simp
    · change W.functionFieldGaloisAction σ (φ.fieldPullback (V⁄K).toAffine.genericX) =
        φ.fieldPullback (V.functionFieldGaloisAction σ (V⁄K).toAffine.genericX)
      exact hX.trans (congrArg φ.fieldPullback (V.functionFieldGaloisAction_genericX σ).symm)
    · change W.functionFieldGaloisAction σ (φ.fieldPullback (V⁄K).toAffine.genericY) =
        φ.fieldPullback (V.functionFieldGaloisAction σ (V⁄K).toAffine.genericY)
      exact hY.trans (congrArg φ.fieldPullback (V.functionFieldGaloisAction_genericY σ).symm)
  exact RingHom.congr_fun h

/-- A Vélu quotient by a finite stable kernel and the quotient morphism descend together. -/
theorem exists_velu_quotient_descent (hC : StableKernel W C) :
    ∃ (V : WeierstrassCurve F) (_ : V.IsElliptic), V⁄K = veluCurve (W⁄K).toAffine C ∧
      ∃! ψ : Isogeny W.toAffine V.toAffine,
        HEq (ψ.map (algebraMap F K)) (veluIsogeny (W⁄K).toAffine C) := by
  obtain ⟨V, hV⟩ := W.exists_baseChange_eq_veluCurve C hC
  have hVK : (V⁄K).IsElliptic := Eq.mpr
    (congrArg (fun A : WeierstrassCurve K ↦ A.IsElliptic) hV)
    (inferInstance : (veluCurve (W⁄K).toAffine C).IsElliptic)
  have hE : V.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero] at hVK ⊢
    intro h
    apply hVK
    change (V.map (algebraMap F K)).Δ = 0
    rw [map_Δ, h, map_zero]
  let φ := veluIsogeny (W⁄K).toAffine C
  let f : Isogeny (W⁄K).toAffine (V⁄K).toAffine :=
    cast (congrArg (fun T : WeierstrassCurve K ↦ Isogeny (W⁄K).toAffine T.toAffine) hV.symm) φ
  have hf : HEq f φ := cast_heq _ _
  obtain ⟨hX, hY⟩ := castTarget_genericCoordinates (W⁄K) (veluCurve (W⁄K).toAffine C)
    (V⁄K) hV.symm φ
  change f.fieldPullback (V⁄K).toAffine.genericX = _ at hX
  change f.fieldPullback (V⁄K).toAffine.genericY = _ at hY
  rw [fieldPullback_veluIsogeny_genericX] at hX
  rw [fieldPullback_veluIsogeny_genericY] at hY
  have heq : ∀ σ z, W.functionFieldGaloisAction σ (f.fieldPullback z) =
      f.fieldPullback (V.functionFieldGaloisAction σ z) := by
    intro σ
    apply galoisEquivariant_of_coordinates W V f σ
    · rw [hX]
      exact W.functionFieldGaloisAction_veluX C (hC σ)
    · rw [hY]
      exact W.functionFieldGaloisAction_veluY C (hC σ)
  obtain ⟨ψ, hψ, huniq⟩ := (existsUnique_map_eq_iff_galoisEquivariant W V f).mpr heq
  exact ⟨V, hE, hV, ψ, (heq_of_eq hψ).trans hf,
    fun χ hχ ↦ huniq χ (eq_of_heq (hχ.trans hf.symm))⟩

end Isogeny

section KernelFixedField

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]
variable [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic]

private def pointIso {A B : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic] (h : A = B) :
    A.toAffine.Point ≃+ B.toAffine.Point := by
  subst B
  exact AddEquiv.refl _

private theorem pointIso_some {A B : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic]
    (h : A = B) {a b : K} (hP : A.toAffine.Nonsingular a b) :
    pointIso h (.some a b hP) = .some a b (h ▸ hP) := by
  subst B
  rfl

private theorem pointIso_equivBaseChangeSelf {A B : WeierstrassCurve K}
    [A.IsElliptic] [B.IsElliptic] (h : A = B) (P : A.toAffine.Point) :
    pointIso (congrArg (fun T : WeierstrassCurve K ↦ T⁄K) h) (Point.equivBaseChangeSelf _ P) =
      Point.equivBaseChangeSelf _ (pointIso h P) := by
  subst B
  rfl

omit [IsGalois F K] in
private theorem pointIso_galoisAction_restrict {L : Type*} [Field L] [Algebra F L] [Algebra L K]
    [IsScalarTower F L K] (σ : K ≃ₐ[L] K) (P : ((W⁄L)⁄K).toAffine.Point) :
    let e := pointIso (W.baseChange_baseChange (A := L) K)
    e (Multiplicative.toAdd ((W⁄L).pointGaloisAction σ) P) =
      Multiplicative.toAdd (W.pointGaloisAction (σ.restrictScalars F)) (e P) := by
  dsimp only
  rw [pointGaloisAction_apply, pointGaloisAction_apply]
  rcases P with _ | ⟨a, b, h⟩
  · simp only [← Point.zero_def, map_zero]
  · rw [Point.map_some (W' := W⁄L)]
    rw [pointIso_some, pointIso_some]
    rw [Point.map_some (W' := W)]
    rfl

private theorem velu_congr_subgroup (A : WeierstrassCurve K) [A.IsElliptic]
    {C D : AddSubgroup (A⁄K).toAffine.Point} [Finite C] [Finite D] (h : C = D) :
    veluCurve A.toAffine C = veluCurve A.toAffine D ∧
      HEq (veluIsogeny A.toAffine C) (veluIsogeny A.toAffine D) := by
  subst D
  exact ⟨rfl, HEq.rfl⟩

private theorem velu_transport (A B : WeierstrassCurve K) [A.IsElliptic] [B.IsElliptic] (h : A = B)
    (C : AddSubgroup (B⁄K).toAffine.Point) [Finite C]
    [Finite (C.comap (pointIso (congrArg (fun T : WeierstrassCurve K ↦ T⁄K) h)).toAddMonoidHom)] :
    let C' := C.comap (pointIso (congrArg (fun T : WeierstrassCurve K ↦ T⁄K) h)).toAddMonoidHom
    veluCurve A.toAffine C' = veluCurve B.toAffine C ∧
      HEq (veluIsogeny A.toAffine C') (veluIsogeny B.toAffine C) := by
  subst B
  apply velu_congr_subgroup
  ext x
  rfl

/-- Over the fixed field of the open stabilizer of a finite kernel, the quotient has an
elliptic model and an isogeny that becomes the actual Vélu isogeny over the splitting field. -/
theorem exists_velu_quotient_over_fixedField
    (C : AddSubgroup ((W⁄K)⁄K).toAffine.Point) [Finite C]
    (H : Subgroup (K ≃ₐ[F] K)) (hH : IsOpen (H : Set (K ≃ₐ[F] K)))
    (hC : ∀ (σ : K ≃ₐ[F] K) (_ : σ ∈ H) (P : (W⁄K).toAffine.Point),
      Point.equivBaseChangeSelf _ P ∈ C →
      Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) P) ∈ C) :
    let L := IntermediateField.fixedField H
    ∃ (V : WeierstrassCurve L) (_ : V.IsElliptic), V⁄K = veluCurve (W⁄K).toAffine C ∧
      ∃ ψ : Isogeny (W⁄L).toAffine V.toAffine,
        HEq (ψ.map (algebraMap L K)) (veluIsogeny (W⁄K).toAffine C) := by
  let L := IntermediateField.fixedField H
  let e := W.baseChange_baseChange (A := L) K
  let e' := pointIso (congrArg (fun T : WeierstrassCurve K ↦ T⁄K) e)
  let C' := C.comap e'.toAddMonoidHom
  have : Finite C' := Finite.of_injective (fun x : C' ↦ (⟨e' x.val, x.property⟩ : C))
    (fun x y h ↦ Subtype.ext (e'.injective (congrArg Subtype.val h)))
  have hs : StableKernel (W⁄L) C' := by
    intro σ P hP
    have hσ : σ.restrictScalars F ∈ L.fixingSubgroup :=
      (L.fixingSubgroupEquiv.symm σ).property
    have hh := IntermediateField.fixingSubgroup_fixedField_of_isOpen hH
    change L.fixingSubgroup = H at hh
    rw [hh] at hσ
    change e' (Point.equivBaseChangeSelf _ P) ∈ C at hP
    change e' (Point.equivBaseChangeSelf _
      (Multiplicative.toAdd ((W⁄L).pointGaloisAction σ) P)) ∈ C
    rw [pointIso_equivBaseChangeSelf e] at hP ⊢
    rw [pointIso_galoisAction_restrict]
    exact hC _ hσ _ hP
  obtain ⟨V, hVell, hV, ψ, hψ, -⟩ := exists_velu_quotient_descent (W⁄L) C' hs
  obtain ⟨hW, hW'⟩ := velu_transport ((W⁄L)⁄K) (W⁄K) e C
  exact ⟨V, hVell, hV.trans hW, ψ, hψ.trans hW'⟩

omit [DecidableEq K] in
private theorem isogeny_degree_eq_of_heq {A B A' B' : WeierstrassCurve K}
    (hA : A = A') (hB : B = B') {φ : Isogeny A.toAffine B.toAffine}
    {φ' : Isogeny A'.toAffine B'.toAffine} (hφ : HEq φ φ') : φ.degree = φ'.degree := by
  subst A' B'
  rw [eq_of_heq hφ]

omit [IsGalois F K] in
/-- A descended Vélu isogeny has degree equal to the cardinality of the geometric kernel. -/
theorem degree_eq_card_of_velu_baseChange (L : IntermediateField F K)
    (C : AddSubgroup ((W⁄K)⁄K).toAffine.Point) [Finite C]
    (V : WeierstrassCurve L) (hV : V⁄K = veluCurve (W⁄K).toAffine C)
    (ψ : Isogeny (W⁄L).toAffine V.toAffine)
    (hψ : HEq (ψ.map (algebraMap L K)) (veluIsogeny (W⁄K).toAffine C)) :
    ψ.degree = Nat.card C := by
  calc
    ψ.degree = (ψ.map (algebraMap L K)).degree := (degree_map ψ _).symm
    _ = (veluIsogeny (W⁄K).toAffine C).degree :=
      isogeny_degree_eq_of_heq (W.baseChange_baseChange (A := L) K) hV hψ
    _ = Nat.card C := degree_veluIsogeny _ _

end KernelFixedField

section Points

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]
variable [DecidableEq K]

/-- A geometric point on a Weierstrass curve over a possibly infinite Galois extension descends
if every coefficient automorphism fixes it. -/
theorem exists_point_mapAlong_eq_of_galoisFixed (V : WeierstrassCurve F) [V.IsElliptic]
    (Q : (V⁄K).toAffine.Point)
    (hQ : ∀ σ : K ≃ₐ[F] K, Point.map σ.toAlgHom Q = Q) :
    ∃ q : V.toAffine.Point, q.mapAlong (algebraMap F K) (algebraMap F K).injective = Q := by
  rcases Q with _ | ⟨a, b, hab⟩
  · exact ⟨0, Point.mapAlong_zero _ _⟩
  have ha : ∀ σ : K ≃ₐ[F] K, σ a = a := fun σ ↦ by
    have he := hQ σ
    rw [Point.map_some, Point.some.injEq] at he
    exact he.1
  have hb : ∀ σ : K ≃ₐ[F] K, σ b = b := fun σ ↦ by
    have he := hQ σ
    rw [Point.map_some, Point.some.injEq] at he
    exact he.2
  obtain ⟨a₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr ha
  obtain ⟨b₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed b).mpr hb
  have h₀ : V.toAffine.Nonsingular a₀ b₀ :=
    (Affine.baseChange_nonsingular V (f := Algebra.ofId F K)
      (Algebra.ofId F K).injective a₀ b₀).mp hab
  exact ⟨.some a₀ b₀ h₀, Point.mapAlong_some _ _ _⟩

/-- A fixed geometric generator of the dual kernel descends, retains its order, and gives a
rational marked point after addition of the image of a ground-field point. -/
theorem exists_markedPoint_descent [DecidableEq F] [CharZero F] [CharZero K]
    (W V : WeierstrassCurve F) [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (P : W.toAffine.Point) (Q : (V⁄K).toAffine.Point)
    (hQ : ∀ σ : K ≃ₐ[F] K, Point.map σ.toAlgHom Q = Q)
    (hQker : (Hom.ofIsogeny (ψ.map (algebraMap F K)).dual).pointMap Q = 0) :
    ∃ q : V.toAffine.Point,
      q.mapAlong (algebraMap F K) (algebraMap F K).injective = Q ∧
      (Hom.ofIsogeny ψ.dual).pointMap q = 0 ∧ addOrderOf q = addOrderOf Q ∧
      ((Hom.ofIsogeny ψ).pointMap P + q).mapAlong (algebraMap F K) (algebraMap F K).injective =
        (show (V⁄K).toAffine.Point from (Hom.ofIsogeny (ψ.map (algebraMap F K))).pointMap
          (P.mapAlong (algebraMap F K) (algebraMap F K).injective)) + Q := by
  obtain ⟨q, hq⟩ := exists_point_mapAlong_eq_of_galoisFixed V Q hQ
  let b := algebraMap F K
  let g : V.toAffine.Point →+ (V⁄K).toAffine.Point :=
    { toFun := fun x ↦ x.mapAlong b b.injective
      map_zero' := Point.mapAlong_zero b b.injective
      map_add' := Point.mapAlong_add b b.injective }
  have hg : Function.Injective g := Point.mapAlong_injective b b.injective
  have hqker : (Hom.ofIsogeny ψ.dual).pointMap q = 0 := by
    apply (Point.mapAlong_injective (W := W.toAffine) b b.injective)
    rw [Point.mapAlong_zero, ← Hom.pointMap_map, Hom.ofIsogeny_map, dual_map]
    exact hq ▸ hQker
  have ho : addOrderOf q = addOrderOf Q :=
    (addOrderOf_injective g hg q).symm.trans (congrArg addOrderOf hq)
  refine ⟨q, hq, hqker, ho, ?_⟩
  rw [Point.mapAlong_add, hq, ← Hom.pointMap_map, Hom.ofIsogeny_map]
  rfl

omit [IsGalois F K] in
/-- A point fixed by a subgroup has coordinates in its fixed field. -/
theorem exists_point_over_fixedField (V : WeierstrassCurve F) [V.IsElliptic]
    (H : Subgroup (K ≃ₐ[F] K)) (Q : (V⁄K).toAffine.Point)
    (hQ : ∀ σ ∈ H, Point.map σ.toAlgHom Q = Q) :
    let L := IntermediateField.fixedField H
    ∃ q : (V⁄L).toAffine.Point,
      Point.map (IsScalarTower.toAlgHom F L K) q = Q := by
  let L := IntermediateField.fixedField H
  classical
  rcases Q with _ | ⟨a, b, hab⟩
  · exact ⟨0, map_zero _⟩
  have hcoords (σ : K ≃ₐ[F] K) (hσ : σ ∈ H) : σ a = a ∧ σ b = b := by
    have he := hQ σ hσ
    rw [Point.map_some, Point.some.injEq] at he
    exact he
  let a₀ : L := ⟨a, fun σ ↦ (hcoords σ.val σ.property).1⟩
  let b₀ : L := ⟨b, fun σ ↦ (hcoords σ.val σ.property).2⟩
  have hab₀ : (V⁄L).toAffine.Nonsingular a₀ b₀ :=
    (Affine.baseChange_nonsingular V (f := IsScalarTower.toAlgHom F L K)
      (IsScalarTower.toAlgHom F L K).injective a₀ b₀).mp hab
  exact ⟨.some a₀ b₀ hab₀, rfl⟩

omit [IsGalois F K] in
/-- The marked point has a model over the fixed field of any subgroup fixing the chosen point
of the quotient. This applies to the stabilizer of a generator of the dual kernel. -/
theorem exists_markedPoint_over_fixedField [DecidableEq F]
    (W V : WeierstrassCurve F) [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (P : W.toAffine.Point) (Q : (V⁄K).toAffine.Point)
    (H : Subgroup (K ≃ₐ[F] K)) (hQ : ∀ σ ∈ H, Point.map σ.toAlgHom Q = Q) :
    let L := IntermediateField.fixedField H
    let P' : (W⁄K).toAffine.Point := P.mapAlong (algebraMap F K) (algebraMap F K).injective
    let U : (V⁄K).toAffine.Point := (Hom.ofIsogeny (ψ.map (algebraMap F K))).pointMap P'
    ∃ r : (V⁄L).toAffine.Point, Point.map (IsScalarTower.toAlgHom F L K) r = U + Q ∧
      addOrderOf r = addOrderOf (U + Q) := by
  let L := IntermediateField.fixedField H
  let P' : (W⁄K).toAffine.Point := P.mapAlong (algebraMap F K) (algebraMap F K).injective
  let U : (V⁄K).toAffine.Point := (Hom.ofIsogeny (ψ.map (algebraMap F K))).pointMap P'
  have hfixed (σ : K ≃ₐ[F] K) (hσ : σ ∈ H) : Point.map σ.toAlgHom (U + Q) = U + Q := by
    have hp : Point.map σ.toAlgHom P' = P' := by
      have hs : σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K :=
        AlgHom.ext σ.commutes
      have hPm : P' = Point.map (W' := W) (Algebra.ofId F K) P := Point.mapAlong_eq_map P
      have hc := Point.map_map (W' := W) (Algebra.ofId F K) σ.toAlgHom (show (W⁄F).Point from P)
      exact (congrArg (Point.map (W' := W) σ.toAlgHom) hPm).trans (hc.trans
        ((congrArg (fun g : F →ₐ[F] K ↦ Point.map (W' := W) g P) hs).trans hPm.symm))
    have hu : Point.map σ.toAlgHom U = U := by
      have h := Hom.pointMap_map_algebraMap_map (Hom.ofIsogeny ψ) σ.toAlgHom P'
      rw [hp, Hom.ofIsogeny_map] at h
      exact h.symm
    rw [map_add, hQ σ hσ, hu]
  obtain ⟨r, hr⟩ := exists_point_over_fixedField V H (U + Q) hfixed
  let i := Point.map (W' := V) (IsScalarTower.toAlgHom F L K)
  have hi : Function.Injective i := Point.map_injective _
  exact ⟨r, hr, (addOrderOf_injective i hi r).symm.trans (congrArg addOrderOf hr)⟩

end Points

section ModularPoint

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry

/-- The rational fiber of the fine open modular curve of level `Γ₁(N)`. -/
noncomputable abbrev rationalYOne (N : ℕ) : Scheme.{0} := Spec (.of ℚ) ⨯ UniversalTate.yOne.{0} N

/-- The `j`-coordinate on rational `Y₁(N)`, pulled back from the universal Tate curve. -/
noncomputable def rationalYOneJ (N : ℕ) : Γ(rationalYOne N, ⊤) :=
  ((prod.snd : rationalYOne N ⟶ UniversalTate.yOne N) ≫ UniversalTate.yOneι N).appTop
    UniversalTate.curveGeom.j

/-- The value of the modular `j`-coordinate at a field-valued point. -/
noncomputable def rationalYOneJValue {M : Type} [Field M] {N : ℕ}
    (f : Spec (.of M) ⟶ rationalYOne N) : M :=
  (Scheme.ΓSpecIso (.of M)).hom (f.appTop (rationalYOneJ N))

/-- The specialization of the modular `j`-coordinate in the residue field of a point. -/
noncomputable def rationalYOneJAt {N : ℕ} (x : rationalYOne N) :
    (rationalYOne N).residueField x :=
  (rationalYOne N).Γevaluation x (rationalYOneJ N)

/-- The field-valued modular `j` is the residue-field `j` sent along the embedding induced by
the chosen field-valued point. -/
theorem rationalYOneJValue_eq_residueField {M : Type} [Field M] {N : ℕ}
    (f : Spec (.of M) ⟶ rationalYOne N) (x : Spec (.of M)) :
    (f.residueFieldMap x ≫ (Scheme.Spec.residueFieldIsoOfField x).hom)
      (rationalYOneJAt (f x)) = rationalYOneJValue f := by
  rw [rationalYOneJAt, CommRingCat.comp_apply, Scheme.Γevaluation_naturality_apply,
    rationalYOneJValue]
  let e := asIso ((Spec (.of M)).Γevaluation x)
  change (e.hom ≫ e.inv ≫ (Scheme.ΓSpecIso (.of M)).hom) (f.appTop (rationalYOneJ N)) = _
  rw [Iso.hom_inv_id_assoc]

/-- A classifying morphism to rational `Y₁(N)` has the `j`-invariant of the elliptic curve it
classifies. Only the cartesian comparison and compatibility with the zero section are used. -/
theorem rationalYOneJValue_eq_of_classifying {M : Type} [Field M] (W : WeierstrassCurve M)
    [W.IsElliptic] {N : ℕ} (f : Spec (.of M) ⟶ rationalYOne N)
    (g : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{0}.carrier)
    (hg : IsPullback g W.toEllipticCurveGeom.structureMap UniversalTate.curveGeom.structureMap
      (f ≫ prod.snd ≫ UniversalTate.yOneι N))
    (h0 : W.toEllipticCurveGeom.zero ≫ g =
      (f ≫ prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.zero) :
    rationalYOneJValue f = W.j := by
  have hj : f.appTop (rationalYOneJ N) = W.toEllipticCurveGeom.j := by
    unfold rationalYOneJ
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    exact EllipticCurveGeom.appTop_j_of_isPullback hg h0
  rw [rationalYOneJValue, hj, W.j_toEllipticCurveGeom, ← CommRingCat.comp_apply,
    Iso.inv_hom_id, CommRingCat.id_apply]

/-- Extending the field of a modular point maps its `j`-value along the field embedding. -/
theorem rationalYOneJValue_comp_specMap {M Ω : Type} [Field M] [Field Ω] (φ : M →+* Ω)
    {N : ℕ} (f : Spec (.of M) ⟶ rationalYOne N) :
    rationalYOneJValue (Spec.map (CommRingCat.ofHom φ) ≫ f) = φ (rationalYOneJValue f) := by
  simp only [rationalYOneJValue, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg (fun h : Γ(Spec (.of M), ⊤) ⟶ CommRingCat.of Ω ↦ h (f.appTop (rationalYOneJ N)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))

/-- After any field extension, the geometric `j`-value of a classifying modular point is the
`j`-invariant of the scalar extension of its marked Weierstrass curve. -/
theorem rationalYOneJValue_eq_of_classifying_after_baseChange {M Ω : Type} [Field M] [Field Ω]
    (φ : M →+* Ω) (W : WeierstrassCurve M) [W.IsElliptic] {N : ℕ}
    (f : Spec (.of M) ⟶ rationalYOne N)
    (g : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{0}.carrier)
    (hg : IsPullback g W.toEllipticCurveGeom.structureMap UniversalTate.curveGeom.structureMap
      (f ≫ prod.snd ≫ UniversalTate.yOneι N))
    (h0 : W.toEllipticCurveGeom.zero ≫ g =
      (f ≫ prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.zero) :
    rationalYOneJValue (Spec.map (CommRingCat.ofHom φ) ≫ f) = (W.map φ).j := by
  rw [rationalYOneJValue_comp_specMap, rationalYOneJValue_eq_of_classifying W f g hg h0, map_j]

private theorem residueDegree_algebraMap (M : Type) [Field M] [Algebra ℚ M]
    (x : Spec (.of M)) :
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ M))).residueDegree x = Module.finrank ℚ M := by
  let S := Spec (.of M)
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℚ M))
  let : Algebra ℚ (S.residueField x) :=
    Algebra.compHom (S.residueField x)
      ((S.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ g.appTop).hom)
  let e := (Scheme.Spec.residueFieldIsoOfField x).commRingCatIsoToRingEquiv
  change g.residueDegree x = Module.finrank ℚ M
  rw [g.residueDegree_eq_finrank x]
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl ℚ) e (Subsingleton.elim _ _)

/-- An exact-order point over a number field gives an actual morphism to rational `Y₁(N)`.
The classified elliptic curve is the pullback of the universal model, and the closed image
has residue degree at most the degree of the field of the marked pair. -/
theorem exists_rationalYOne_of_exactOrder {M : Type} [Field M] [Algebra ℚ M]
    [FiniteDimensional ℚ M] [DecidableEq M]
    (W : WeierstrassCurve M) [W.IsElliptic] (P : W.toAffine.Point)
    {N : ℕ} (hN : 4 ≤ N) (hP : addOrderOf P = N) :
    let E := W.toEllipticCurveGeom
    let P' := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)
    ∃ (f : Spec (.of M) ⟶ rationalYOne N) (g : E.carrier ⟶ UniversalTate.curveGeom.{0}.carrier),
      f ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap ℚ M)) ∧
      IsPullback g E.structureMap UniversalTate.curveGeom.structureMap
        (f ≫ prod.snd ≫ UniversalTate.yOneι N) ∧
      E.zero ≫ g = (f ≫ prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.zero ∧
      P'.left ≫ g = (f ≫ prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.pointHom.left ∧
      IsClosed ({f (IsLocalRing.closedPoint M)} : Set (rationalYOne N)) ∧
      (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)).residueDegree
        (f (IsLocalRing.closedPoint M)) ≤ Module.finrank ℚ M := by
  let E := W.toEllipticCurveGeom
  let P' := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)
  have : NeZero N := ⟨by omega⟩
  have horder : orderOf P' = N := (W.toEllipticCurveGeomPointsMulEquiv.symm.orderOf_eq _).trans hP
  have hnaive := (EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq (E := E) (P := P')).mpr horder
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hnaive
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff] at hnaive
  obtain ⟨⟨t, g⟩, ⟨hg, h0, hpoint⟩, _⟩ :=
    EllipticCurveGeom.existsUnique_yOne (E := E) (P := P') hN hnaive.1 hnaive.2
  let a := Spec.map (CommRingCat.ofHom (algebraMap ℚ M))
  let f : Spec (.of M) ⟶ rationalYOne N := prod.lift a t
  let z : Spec (.of M) := IsLocalRing.closedPoint M
  have hf : f ≫ (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)) = a := prod.lift_fst _ _
  have ht : f ≫ (prod.snd : rationalYOne N ⟶ UniversalTate.yOne.{0} N) = t := prod.lift_snd _ _
  refine ⟨f, g, hf, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← Category.assoc, ht] using hg
  · simpa only [← Category.assoc, ht] using h0
  · simpa only [← Category.assoc, ht] using hpoint
  · have : IsFinite (f ≫ (prod.fst : rationalYOne N ⟶ Spec (.of ℚ))) := by
      rw [hf, IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.mpr inferInstance
    have hsep : IsSeparated (terminal.from (UniversalTate.yOne.{0} N)) := by
      rw [← terminal.comp_from (UniversalTate.yOneι N)]
      infer_instance
    have : IsSeparated (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasBinaryProduct' (Spec (.of ℚ)) (UniversalTate.yOne.{0} N)).flip hsep
    have : IsFinite f := IsFinite.of_comp f (prod.fst : rationalYOne N ⟶ Spec (.of ℚ))
    have hr : Set.range f = {f z} := Set.range_eq_singleton fun y ↦ congrArg f (Subsingleton.elim y z)
    exact hr ▸ f.isClosedMap.isClosed_range
  · have he := Scheme.Hom.residueDegree_comp f (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)) z
    rw [hf, residueDegree_algebraMap M z] at he
    exact Nat.le_of_dvd Module.finrank_pos ⟨_, he⟩

/-- The fixed field of the generator stabilizer gives a closed modular point of the required
level as soon as the geometric marked sum has that exact order. Its residue degree is bounded
by the fixed-field degree. The model and marked point used for classification are explicit. -/
theorem exists_marked_rationalYOne_over_fixedField {F K : Type} [Field F] [Field K]
    [CharZero F] [CharZero K] [Algebra F K] [DecidableEq F] [DecidableEq K]
    [FiniteDimensional ℚ F]
    (W V : WeierstrassCurve F) [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (P : W.toAffine.Point) (Q : (V⁄K).toAffine.Point)
    (H : Subgroup (K ≃ₐ[F] K)) [FiniteDimensional F (IntermediateField.fixedField H)]
    (hQ : ∀ σ ∈ H, Point.map σ.toAlgHom Q = Q) {N : ℕ} (hN : 4 ≤ N)
    (horder :
      let P' : (W⁄K).toAffine.Point := P.mapAlong (algebraMap F K) (algebraMap F K).injective
      let U : (V⁄K).toAffine.Point := (Hom.ofIsogeny (ψ.map (algebraMap F K))).pointMap P'
      addOrderOf (U + Q) = N) :
    let L := IntermediateField.fixedField H
    let E := (V⁄L).toEllipticCurveGeom
    let P' : (W⁄K).toAffine.Point := P.mapAlong (algebraMap F K) (algebraMap F K).injective
    let U : (V⁄K).toAffine.Point := (Hom.ofIsogeny (ψ.map (algebraMap F K))).pointMap P'
    ∃ (r : (V⁄L).toAffine.Point) (f : Spec (.of L) ⟶ rationalYOne N)
      (g : E.carrier ⟶ UniversalTate.curveGeom.{0}.carrier),
      Point.map (IsScalarTower.toAlgHom F L K) r = U + Q ∧ addOrderOf r = N ∧
      f ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) ∧
      IsPullback g E.structureMap UniversalTate.curveGeom.structureMap
        (f ≫ prod.snd ≫ UniversalTate.yOneι N) ∧
      E.zero ≫ g = (f ≫ prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.zero ∧
      ((V⁄L).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd r)).left ≫ g =
        (f ≫ prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.pointHom.left ∧
      IsClosed ({f (IsLocalRing.closedPoint L)} : Set (rationalYOne N)) ∧
      (prod.fst : rationalYOne N ⟶ Spec (.of ℚ)).residueDegree
        (f (IsLocalRing.closedPoint L)) ≤ Module.finrank ℚ L := by
  classical
  let L := IntermediateField.fixedField H
  have : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ F L
  obtain ⟨r, hr, hord⟩ := exists_markedPoint_over_fixedField W V ψ P Q H hQ
  have hord' : addOrderOf r = N := hord.trans horder
  obtain ⟨f, g, hf, hg, hzero, hmark, hc, hd⟩ :=
    exists_rationalYOne_of_exactOrder (V⁄L) r hN hord'
  exact ⟨r, f, g, hr, hord', hf, hg, hzero, hmark, hc, hd⟩

end ModularPoint

#print axioms exists_velu_quotient_descent
#print axioms exists_velu_quotient_over_fixedField
#print axioms degree_eq_card_of_velu_baseChange
#print axioms exists_point_mapAlong_eq_of_galoisFixed
#print axioms exists_markedPoint_descent
#print axioms exists_point_over_fixedField
#print axioms exists_markedPoint_over_fixedField
#print axioms exists_rationalYOne_of_exactOrder
#print axioms exists_marked_rationalYOne_over_fixedField
#print axioms rationalYOneJValue_eq_of_classifying_after_baseChange
#print axioms rationalYOneJValue_eq_residueField

end SporadicIsogenyDescent
