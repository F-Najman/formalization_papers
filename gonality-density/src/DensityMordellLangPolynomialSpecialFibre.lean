import DensityMordellLangFiniteFibreRegular
import DensityMordellLangFiniteFreeDeformation
import DensityMordellLangDiagonalDeformation

/-! # The finite special fibre of polynomial cut equations -/

namespace GonalityDensity

open Ideal
open scoped Polynomial

/-- After imposing equations in a one-parameter family, reducing the cut
algebra modulo the parameter gives the algebra of the reduced equations. -/
theorem quotient_specialFibre_equiv
    {k R A : Type*} [CommRing k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]
    (π : R →ₐ[k] A) (hπ : Function.Surjective π) (t : R)
    (ht : RingHom.ker π.toRingHom = Ideal.span {t}) (I : Ideal R) :
    ∃ e : ((R ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I t}) ≃ₐ[k] (A ⧸ I.map π),
      ∀ z : R, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I z)) =
        Ideal.Quotient.mk _ (π z) := by
  let F := (Ideal.Quotient.mkₐ k (I.map π)).comp π
  have hF : RingHom.ker F.toRingHom = I ⊔ Ideal.span {t} := by
    change RingHom.ker ((Ideal.Quotient.mk (I.map π)).comp π.toRingHom) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    change (I.map π.toRingHom).comap π.toRingHom = _
    rw [Ideal.comap_map_of_surjective π.toRingHom hπ, ← RingHom.ker_eq_comap_bot, ht]
  have hi : I ≤ RingHom.ker F.toRingHom := hF ▸ le_sup_left
  let G := Ideal.Quotient.liftₐ I F hi
  have hG : RingHom.ker G.toRingHom = Ideal.span {Ideal.Quotient.mk I t} := by
    change RingHom.ker (Ideal.Quotient.lift I F.toRingHom hi) = _
    rw [Ideal.ker_quotient_lift, hF, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
      Ideal.map_span, Set.image_singleton]
  have hGsurj : Function.Surjective G := by
    intro a
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := hπ z
    exact ⟨Ideal.Quotient.mk I b,rfl⟩
  let e := (Ideal.quotientEquivAlgOfEq k hG.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hGsurj)
  exact ⟨e, fun z ↦ rfl⟩

variable {k σ : Type*} [Field k]

local notation "CutRing" => MvPolynomial σ k[X]
local notation "P" => MvPolynomial σ k

/-- The special fibre of multivariate polynomial cuts over `k[t]` is the
quotient by the original equations, with compatibility on all polynomial coordinates. -/
theorem polynomial_cut_specialFibre_equiv {ι : Type*} (g : ι → CutRing) :
    let I := Ideal.span (Set.range g)
    let I₀ := Ideal.span (Set.range (fun i ↦ MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i)))
    ∃ e : ((CutRing ⧸ I) ⧸ deformationFibreIdeal k (CutRing ⧸ I)) ≃ₐ[k] (P ⧸ I₀),
      ∀ z : CutRing, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I z)) =
        Ideal.Quotient.mk _ (MvPolynomial.map (Polynomial.evalRingHom 0) z) := by
  intro I I₀
  let π := (MvPolynomial.mapAlgHom (σ := σ) (Polynomial.aeval (R := k) (0 : k)))
  have heval : (Polynomial.aeval (R := k) (0 : k)).toRingHom = Polynomial.evalRingHom 0 := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  have hπ (z : CutRing) : π z = MvPolynomial.map (Polynomial.evalRingHom 0) z := by
    change MvPolynomial.map (Polynomial.aeval (R := k) (0 : k)).toRingHom z = _
    rw [heval]
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨z,hz⟩ := MvPolynomial.map_surjective (σ := σ) (Polynomial.evalRingHom (0 : k))
      (fun a ↦ ⟨Polynomial.C a, Polynomial.eval_C⟩) y
    exact ⟨z, (hπ z).trans hz⟩
  have hker : RingHom.ker π.toRingHom = Ideal.span {MvPolynomial.C Polynomial.X} := by
    change RingHom.ker (MvPolynomial.map (Polynomial.aeval (R := k) (0 : k)).toRingHom : CutRing →+* P) = _
    rw [heval, MvPolynomial.ker_map, Polynomial.ker_evalRingHom, Ideal.map_span, Set.image_singleton]
    simp
  have hI : I.map π = I₀ := by
    change (Ideal.span (Set.range g)).map π = _
    rw [Ideal.map_span]
    apply congrArg Ideal.span
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i ↦ hπ (g i))
  have hJ : deformationFibreIdeal k (CutRing ⧸ I) =
      Ideal.span {Ideal.Quotient.mk I (MvPolynomial.C Polynomial.X)} := by
    rw [deformationFibreIdeal, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨e,he⟩ := quotient_specialFibre_equiv π hsurj _ hker I
  have : (Ideal.span {Ideal.Quotient.mk I (MvPolynomial.C (σ := σ) (Polynomial.X : k[X]))}).IsTwoSided :=
    ⟨fun b hb ↦ mul_comm b _ ▸ Ideal.mul_mem_left _ b hb⟩
  refine ⟨((Ideal.quotientEquivAlgOfEq (A := CutRing ⧸ I) k hJ).trans e).trans
      (Ideal.quotientEquivAlgOfEq k hI), fun z ↦ ?_⟩
  simp only [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, he, hπ]

set_option backward.isDefEq.respectTransparency false in
/-- A square family of multivariate cuts with finite special fibre has
injective multiplication by the parameter throughout the affine cut algebra. -/
theorem polynomial_cut_parameter_injective [Fintype σ] (g : σ → MvPolynomial σ k[X])
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range (fun i ↦
      MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i))))] :
    let I := Ideal.span (Set.range g)
    Function.Injective fun z : MvPolynomial σ k[X] ⧸ I ↦ (Polynomial.X : k[X]) • z := by
  classical
  intro I
  let T := MvPolynomial σ k[X]
  let t : T := MvPolynomial.C Polynomial.X
  let u := (Fintype.equivFin σ).symm
  let rs := List.ofFn (g ∘ u)
  have hrs : Ideal.ofList rs = I := by
    change Ideal.ofList (List.ofFn (g ∘ u)) = I
    rw [Ideal.ofList_ofFn, Set.range_comp, u.surjective.range_eq, Set.image_univ]
  let J := Ideal.ofList (rs ++ [t])
  obtain ⟨e,-⟩ := polynomial_cut_specialFibre_equiv g
  have hJ : J = I ⊔ Ideal.span {t} := by
    change Ideal.ofList (rs ++ [t]) = _
    rw [Ideal.ofList_append, Ideal.ofList_singleton, hrs]
  have hI : deformationFibreIdeal k (T ⧸ I) = (Ideal.span {t}).map (Ideal.Quotient.mkₐ k I) := by
    simp only [deformationFibreIdeal, Ideal.map_span, Set.image_singleton]
    rfl
  have : ((Ideal.span {t}).map (Ideal.Quotient.mkₐ k I)).IsTwoSided :=
    ⟨fun b hb ↦ mul_comm b _ ▸ Ideal.mul_mem_left _ b hb⟩
  let d : ((T ⧸ I) ⧸ deformationFibreIdeal k (T ⧸ I)) ≃ₐ[k] (T ⧸ J) :=
    ((Ideal.quotientEquivAlgOfEq (A := T ⧸ I) k hI).trans
    (DoubleQuot.quotQuotEquivQuotSupₐ k I (Ideal.span {t}))).trans (Ideal.quotientEquivAlgOfEq k hJ.symm)
  have := Module.Finite.equiv (e.symm.trans d).toLinearEquiv
  have : Ring.KrullDimLE 0 (T ⧸ J) := (Module.finite_iff_krullDimLE_zero k (T ⧸ J)).mp this
  have hd (p : Ideal T) [p.IsMaximal] : p.height = (rs.length + 1 : ℕ) := by
    let eqv := (MvPolynomial.optionEquivRight k σ).toRingEquiv
    have := Ideal.comap_isMaximal_of_surjective eqv eqv.surjective (K := p)
    rw [← eqv.height_comap p, MvPolynomial.height_eq_natCard_of_isMaximal]
    simp [rs, Nat.card_eq_fintype_card]
  have h := last_cut_regular_of_zero_dimensional rs t hd
  rw [hrs] at h
  intro a b hab
  apply h
  change (Polynomial.X : k[X]) • a = (Polynomial.X : k[X]) • b at hab
  exact ((Algebra.smul_def (Polynomial.X : k[X]) a).symm.trans hab).trans (Algebra.smul_def (Polynomial.X : k[X]) b)

/-- The diagonal deformation of any finite square intersection satisfies
both hypotheses of the specialization theorem, on every retained coordinate. -/
theorem diagonalCut_specialFibre_and_regularity [Fintype σ] (f : σ → P) (d : σ → ℕ)
    [Module.Finite k (P ⧸ Ideal.span (Set.range f))] :
    let g := diagonalDeformation f d
    let I := Ideal.span (Set.range g)
    let B := CutRing ⧸ I
    let J := deformationFibreIdeal k B
    (Function.Injective fun b : B ↦ (Polynomial.X : k[X]) • b) ∧
      ∃ e : (B ⧸ J) ≃ₐ[k] (P ⧸ Ideal.span (Set.range f)),
        ∀ v : σ, e (Ideal.Quotient.mk J (Ideal.Quotient.mk I (MvPolynomial.X v))) =
          Ideal.Quotient.mk _ (MvPolynomial.X v) := by
  intro g I B J
  have hs : (fun i ↦ MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i)) = f :=
    funext (diagonalDeformation_eval_zero f d)
  have : Module.Finite k (P ⧸ Ideal.span (Set.range (fun i ↦
      MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i)))) := by rw [hs]; infer_instance
  refine ⟨polynomial_cut_parameter_injective g, ?_⟩
  have h := polynomial_cut_specialFibre_equiv g
  dsimp only at h
  rw [hs] at h
  obtain ⟨e,he⟩ := h
  exact ⟨e, fun v ↦ by simpa only [MvPolynomial.map_X] using he (MvPolynomial.X v)⟩

end GonalityDensity

#print axioms GonalityDensity.quotient_specialFibre_equiv
#print axioms GonalityDensity.polynomial_cut_specialFibre_equiv
#print axioms GonalityDensity.polynomial_cut_parameter_injective

#print axioms GonalityDensity.diagonalCut_specialFibre_and_regularity
