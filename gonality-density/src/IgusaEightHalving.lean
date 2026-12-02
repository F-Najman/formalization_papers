import IgusaGammaOneGonality
import IgusaAllTameJMap
import IgusaFourParameterRecovery
import IgusaFourDivision
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent

/-! # The rational quadratic subfield detected by halving at full level eight -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj Limits
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine Polynomial
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass IgusaModularDegree IgusaGonality
open IgusaAuxiliaryOrdinary IgusaAuxiliaryCurve
open scoped IntermediateField
attribute [local instance] Classical.decEq

namespace IgusaEightHalving

noncomputable section

variable {F : Type*} [Field F]

private theorem basis_on_affine_points {W : WeierstrassCurve F} [W.IsElliptic] (h2 : (2 : F) ≠ 0)
    {S : Scheme} (f : Spec (.of F) ⟶ S)
    (m : (ModuliProblem.gamma S 8).obj (op (EllObj.mk (Spec (.of F)) f W.toEllipticCurveGeom))) :
    ∃ φ : ZMod 8 × ZMod 8 →+ W.toAffine.Point, Function.Injective φ ∧
      ∀ P : W.toAffine.Point, 8 • P = 0 → ∃ x, φ x = P := by
  let E := EllObj.mk (Spec (.of F)) f W.toEllipticCurveGeom
  let marking := ModuliProblem.gammaEquiv E m
  let e := W.toEllipticCurveGeomPointsMulEquiv
  let φ : (ZMod 8 × ZMod 8) →+ W.toAffine.Point :=
    (e.toMonoidHom.comp marking.val).toAdditive
  have h8 : (8 : F) ≠ 0 := by simpa only [show (2 : F)^3 = 8 by norm_num] using pow_ne_zero 3 h2
  refine ⟨φ, e.injective.comp (marking.property.injective h8), fun P hP ↦ ?_⟩
  have he : e.symm (Multiplicative.ofAdd P) ∈ marking.val.range := by
    rw [marking.property.range_eq_ker, MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
    apply (W.comp_mulBy_eq_one_iff _ (8 : ℤ)).mpr
    rw [e.apply_symm_apply]
    change (↑(8 : ℕ) : ℤ) • P = 0
    simpa only [natCast_zsmul] using hP
  obtain ⟨x, hx⟩ := he
  exact ⟨x.toAdd, (congrArg (fun y ↦ (e y).toAdd) hx).trans (by rw [e.apply_symm_apply]; rfl)⟩

private theorem card_two_torsion {W : WeierstrassCurve F}
    (φ : ZMod 8 × ZMod 8 →+ W.toAffine.Point) (hi : Function.Injective φ)
    (hs : ∀ P, 8 • P = 0 → ∃ x, φ x = P) :
    Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker = 4 := by
  have hker (x : ZMod 8 × ZMod 8) : 2 • φ x = 0 ↔ 2 • x = 0 := by
    rw [← map_nsmul, ← map_zero φ, hi.eq_iff]
  let g (x : {x : ZMod 8 × ZMod 8 // 2 • x = 0}) :
      {P : W.toAffine.Point // 2 • P = 0} := ⟨φ x, (hker x).mpr x.property⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
    rintro ⟨P, hP⟩
    obtain ⟨x, hx⟩ := hs P (by rw [show (8 : ℕ) = 4 * 2 by decide, ← smul_smul, hP, nsmul_zero])
    exact ⟨⟨x, (hker x).mp (hx ▸ hP)⟩, Subtype.ext hx⟩
  change Nat.card {P : W.toAffine.Point // 2 • P = 0} = 4
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card]
  decide

private theorem halves_of_four_torsion {W : WeierstrassCurve F}
    (φ : ZMod 8 × ZMod 8 →+ W.toAffine.Point) (hi : Function.Injective φ)
    (hs : ∀ P, 8 • P = 0 → ∃ x, φ x = P) (P : W.toAffine.Point) (hP : 4 • P = 0) :
    ∃ Q : W.toAffine.Point, 2 • Q = P := by
  obtain ⟨x, hx⟩ := hs P (by rw [show (8 : ℕ) = 2 * 4 by decide, ← smul_smul, hP, nsmul_zero])
  have h4x : (4 : ℕ) • x = 0 := hi (by rw [map_nsmul, hx, hP, map_zero])
  have scalar (a : ZMod 8) : (4 : ℕ) • a = 0 → ∃ b : ZMod 8, 2 • b = a := by revert a; decide
  obtain ⟨x₀,h₀⟩ := scalar x.1 (congrArg Prod.fst h4x)
  obtain ⟨x₁,h₁⟩ := scalar x.2 (congrArg Prod.snd h4x)
  exact ⟨φ (x₀,x₁), by rw [← map_nsmul, show (2 : ℕ) • (x₀,x₁) = x from Prod.ext h₀ h₁, hx]⟩

private theorem root_nonsingular {d l : F} [(scaledLegendre d l).IsElliptic]
    (a : F) (ha : a = 0 ∨ a = d) : (scaledLegendre d l).toAffine.Nonsingular a 0 := by
  apply equation_iff_nonsingular.mp
  rw [equation_scaledLegendre_iff]
  rcases ha with rfl | rfl <;> simp

private theorem root_two_smul {d l : F} [(scaledLegendre d l).IsElliptic]
    (a : F) (ha : a = 0 ∨ a = d) :
    (2 : ℕ) • Point.some a 0 (root_nonsingular (l := l) a ha) = 0 := by
  rw [two_nsmul]
  apply Point.add_self_of_Y_eq
  simp [negY, scaledLegendre]

private theorem half_abscissa_sq {d l : F} [(scaledLegendre d l).IsElliptic] {x y : F}
    (hx : (scaledLegendre d l).toAffine.Nonsingular x y)
    (h : (2 : ℕ) • Point.some x y hx = Point.some 0 0 (root_nonsingular (l := l) 0 (Or.inl rfl))) :
    x^2 = d^2 * l := by
  let W := scaledLegendre d l
  have h' : (2 : ℤ) • Point.some x y hx = Point.some 0 0 (root_nonsingular (l := l) 0 (Or.inl rfl)) := h
  have hx0 := W.mul_eval_ΨSq_eq_eval_Φ_of_zsmul hx _ h'
  have evalΦ : (W.Φ 2).eval x = (x^2-d^2*l)^2 := by
    rw [Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃]
    simp only [W, Ψ₂Sq, Ψ₃, b₂, b₄, b₆, b₈, scaledLegendre,
      eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_ofNat]
    ring
  rw [zero_mul,evalΦ] at hx0
  apply sub_eq_zero.mp
  by_contra hn
  exact (pow_ne_zero _ hn) hx0.symm

private theorem square_parameter {s v l : F} (h2 : (2 : F) ≠ 0)
    (h2sq : IsSquare (2 : F)) (hl₀ : l ≠ 0) (hl : l ≠ 1) (hs : s^2 = l) (hv : v^2 = 1-l)
    (hsl : IsSquare (s-l)) :
    ∃ z : F, 1 + (z^2)^2 ≠ 0 ∧ (2*z^2/(1+(z^2)^2))^2 = l := by
  have hsum : s^2 + v^2 = 1 := by rw [hs,hv]; ring
  have hvs : 1+v ≠ 0 := by
    intro H
    have H' : v = -1 := by linear_combination H
    rw [H'] at hv
    have H₀ : l = 0 := by linear_combination hv
    exact hl₀ H₀
  let t := s/(1+v)
  have ht : 1+t^2 = 2/(1+v) := by
    dsimp [t]
    field_simp [hvs]
    linear_combination hsum
  have hn : 1+t^2 ≠ 0 := ht ▸ div_ne_zero h2 hvs
  have hs' : s = 2*t/(1+t^2) := by
    rw [ht]
    dsimp [t]
    field_simp [hvs,h2]
  have ht1 : t - 1 ≠ 0 := by
    intro he
    have h := sub_eq_zero.mp he
    have H : s = 1 := by
      rw [hs',h]
      simpa only [one_pow, _root_.mul_one, show (1 : F) + 1 = 2 by norm_num] using div_self h2
    exact hl (hs.symm.trans (by rw [H,one_pow]))
  have H : s-l = (2*t) * ((t-1)/(1+t^2))^2 := by
    rw [← hs,hs']
    field_simp [hn]
    ring
  rw [H] at hsl
  have hq : ((t-1)/(1+t^2))^2 ≠ 0 := pow_ne_zero _ (div_ne_zero ht1 hn)
  have h2t := hsl.div (IsSquare.sq ((t-1)/(1+t^2)))
  rw [mul_div_cancel_right₀ _ hq] at h2t
  have hsqt := h2t.div h2sq
  rw [mul_div_cancel_left₀ _ h2] at hsqt
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq t).mp hsqt
  refine ⟨z,hz ▸ hn,?_⟩
  rw [←hz,←hs',hs]

private theorem square_conic_parameter_legendre {d l : F} [(scaledLegendre d l).IsElliptic]
    (h2 : (2 : F) ≠ 0) (h2sq : IsSquare (2 : F)) (hd : d ≠ 0) (hl₀ : l ≠ 0) (hl₁ : l ≠ 1)
    (halves : ∀ P : (scaledLegendre d l).toAffine.Point, 4 • P = 0 → ∃ Q, 2 • Q = P) :
    ∃ z : F, 1 + (z^2)^2 ≠ 0 ∧ (2*z^2/(1+(z^2)^2))^2 = l := by
  have halves₂ (P : (scaledLegendre d l).toAffine.Point) (hP : 2 • P = 0) :=
    halves P (by rw [show (4 : ℕ) = 2 * 2 by decide, ← smul_smul, hP, nsmul_zero])
  have hd_sq := ((scaledLegendre_halving_iff_squares (root_nonsingular (l := l) d (Or.inr rfl))).mp
    (halves₂ _ (root_two_smul (l := l) d (Or.inr rfl)))).1
  have hl_sq := (IgusaFourDivision.parameter_squares_of_halves hd halves₂).2
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq (1-l)).mp hl_sq
  obtain ⟨P,hP⟩ := halves₂ _ (root_two_smul (l := l) 0 (Or.inl rfl))
  have hP₄ : (4 : ℕ) • P = 0 := by
    rw [show (4 : ℕ) = 2*2 by decide, ← smul_smul, hP]
    exact root_two_smul 0 (Or.inl rfl)
  cases P with
  | zero =>
    have he : (0 : (scaledLegendre d l).toAffine.Point) =
        Point.some 0 0 (root_nonsingular (l := l) 0 (Or.inl rfl)) := by
      change (2 : ℕ) • (0 : (scaledLegendre d l).toAffine.Point) = _ at hP
      simpa only [nsmul_zero] using hP
    exact (Point.some_ne_zero _ he.symm).elim
  | some x y hxy =>
    have hx := half_abscissa_sq hxy hP
    let s := x / d
    have hs : s^2 = l := by dsimp [s]; rw [div_pow,hx,mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]
    have hsl := ((scaledLegendre_halving_iff_squares hxy).mp (halves _ hP₄)).2.2.div hd_sq
    have hsL : (x-d*l)/d = s-l := by simp only [s,sub_div,mul_comm d l,mul_div_cancel_right₀ _ hd]
    rw [hsL] at hsl
    exact square_parameter h2 h2sq hl₀ hl₁ hs hv.symm hsl

/-- On a field-valued full level-eight point the Legendre parameter can be chosen from a
square conic parameter. The three square conditions come from rational halves of four-torsion. -/
theorem exists_square_parameter_of_fullLevel {W : WeierstrassCurve F} [W.IsElliptic]
    (h2 : (2 : F) ≠ 0) (h2sq : IsSquare (2 : F)) {S : Scheme} (f : Spec (.of F) ⟶ S)
    (m : (ModuliProblem.gamma S 8).obj (op (EllObj.mk (Spec (.of F)) f W.toEllipticCurveGeom))) :
    ∃ z : F, 1 + (z^2)^2 ≠ 0 ∧ W.j = IgusaLevelFour.legendreJValue ((2*z^2/(1+(z^2)^2))^2) := by
  obtain ⟨φ,hi,hs⟩ := basis_on_affine_points h2 f m
  obtain ⟨C,d,l,hd,hl₀,hl₁,hC⟩ := W.exists_scaledLegendre_of_full_two_torsion (card_two_torsion φ hi hs)
  let : (scaledLegendre d l).IsElliptic := (isElliptic_scaledLegendre_iff_ne_zero d l h2).mpr ⟨hd,hl₀,hl₁⟩
  have carry (V : WeierstrassCurve F) [V.IsElliptic] (e' : V = C • W) :
      V.j = W.j ∧ ∀ P : V.toAffine.Point, 4 • P = 0 → ∃ Q, 2 • Q = P := by
    subst V
    let e := Point.addEquivVariableChange W C
    refine ⟨variableChange_j W C, fun P hP ↦ ?_⟩
    obtain ⟨Q,hQ⟩ := halves_of_four_torsion φ hi hs (e P) (by rw [←map_nsmul,hP,map_zero])
    exact ⟨e.symm Q,e.injective (by rw [map_nsmul,e.apply_symm_apply,hQ])⟩
  obtain ⟨hj,hhalf⟩ := carry (scaledLegendre d l) hC.symm
  obtain ⟨z,hz,hl⟩ := square_conic_parameter_legendre h2 h2sq hd hl₀ hl₁ hhalf
  refine ⟨z,hz,?_⟩
  exact hj.symm.trans ((scaledLegendre_j _ _).trans (congrArg IgusaLevelFour.legendreJValue hl.symm))

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem degree_eight : principalIndex 8 = 192 := by
  have h := two_mul_principalIndex_eq_card_SL (N := 8) (by decide)
  rw [show (8 : ℕ) = 2^3 by decide, Matrix.natCard_SL_zmod_pow (by decide),
    natCard_SL_fin_two_zmod, Fintype.card_fin] at h
  norm_num at h
  omega

private def conicJ {L : Type*} [Field L] (w : L) : L :=
  IgusaLevelFour.legendreJValue ((2*w/(1+w^2))^2)

private theorem map_conicJ {L L' : Type*} [Field L] [Field L'] (f : L →+* L') (w : L) :
    f (conicJ w) = conicJ (f w) := by
  simp only [conicJ, IgusaLevelFour.legendreJValue, map_div₀, map_mul, map_add, map_sub,
    map_one, map_ofNat, map_pow]

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem two_ne (T : Mark K p 8) : (2 : K) ≠ 0 := by
  intro h
  exact T.tame (by change (8 : K) = 0; rw [← show (2 : K)^3 = 8 by norm_num,h]; norm_num)

omit [Fact p.Prime] [CharP K p] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The square-root parameter on the generic fibre of the actual marked component. -/
theorem exists_square_parameter (T : Mark K p 8) :
    ∃ z : T.base.functionField, tameJ T = conicJ (z^2) := by
  let L := T.base.functionField
  let q : Spec (.of L) ⟶ T.base := T.base.fromSpecStalk (genericPoint T.base)
  let U := universalFamily K 8 T.tame T.fine
  let u := q ≫ T.inclusion
  let E := U.baseChangeFunctor.obj (Over.mk u)
  let g := U.baseChangeFunctorHom (Over.mk u)
  obtain ⟨W,hW,e,he,hz⟩ := E.curve.exists_iso_toEllipticCurveGeom
  let V := EllObj.mk (Spec (.of L)) E.structureMap W.toEllipticCurveGeom
  have hp : IsPullback e.hom W.toEllipticCurveGeom.structureMap E.curve.structureMap (𝟙 (Spec (.of L))) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  let a : V ⟶ E := {
    base := 𝟙 _, base_structureMap := Category.id_comp _
    total := e.hom, isPullback := hp
    zero_total := hz.trans (Category.id_comp _).symm }
  let b := a ≫ g
  let β := (ModuliProblem.gamma (Spec (.of K)) 8).map b.op (universalMark K 8 T.tame T.fine)
  have h2 : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K L)).mpr (two_ne T)
  have h2sq : IsSquare (2 : L) := by
    simpa only [map_ofNat] using (IsAlgClosed.isSquare (2 : K)).map (algebraMap K L)
  obtain ⟨z,_,hj⟩ := exists_square_parameter_of_fullLevel h2 h2sq E.structureMap β
  refine ⟨z, ?_⟩
  let i := U.baseChangeFunctorHom (Over.mk T.inclusion)
  have hVi : T.inclusion.appTop U.curve.j = (markedFamily T).curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback i.isPullback i.zero_total
  have hb : b.base = u := Category.id_comp u
  have hbJ : (b.base).appTop U.curve.j = W.toEllipticCurveGeom.j :=
    EllipticCurveGeom.appTop_j_of_isPullback b.isPullback b.zero_total
  rw [hb, WeierstrassCurve.j_toEllipticCurveGeom] at hbJ
  have hx : q.appTop ((markedFamily T).curve.j) = (Scheme.ΓSpecIso (.of L)).inv W.j := by
    change q.appTop (T.inclusion.appTop U.curve.j) = _ at hbJ
    rwa [hVi] at hbJ
  have heval : (Scheme.ΓSpecIso (.of L)).hom (q.appTop ((markedFamily T).curve.j)) = tameJ T := by
    change (Scheme.ΓSpecIso (.of L)).hom
      ((T.base.fromSpecStalk (genericPoint T.base)).appTop ((markedFamily T).curve.j)) = _
    unfold tameJ
    rw [Scheme.fromSpecStalk_appTop]
    simp only [CommRingCat.comp_apply]
    let r : op (⊤ : (Spec L).Opens) ⟶ op (⊤ : (Spec L).Opens) := (homOfLE le_top).op
    have hr : r = 𝟙 _ := Subsingleton.elim _ _
    let j := T.base.germToFunctionField ⊤ (markedFamily T).curve.j
    change (Scheme.ΓSpecIso L).hom (((Spec L).presheaf.map r) ((Scheme.ΓSpecIso L).inv j)) = j
    rw [hr, (Spec L).presheaf.map_id, CommRingCat.id_apply, Iso.inv_hom_id_apply]
  rw [← heval,hx,Iso.inv_hom_id_apply]
  exact hj

omit [IsAlgClosed K] in
private theorem transcendental_of_finrank_pos {L : Type*} [Field L] [Algebra K L]
    (hL : IsFunctionField K L) (z : L) (hz : 0 < Module.finrank K⟮z⟯ L) : Transcendental K z := by
  intro h
  let : FiniteDimensional K⟮z⟯ L := Module.finite_of_finrank_pos hz
  let : Algebra.IsAlgebraic K K⟮z⟯ := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.trans K K⟮z⟯ L
  obtain ⟨w, hw⟩ := hL.exists_transcendental
  exact hw (Algebra.IsAlgebraic.isAlgebraic w)

private theorem tameJ_transcendental (T : Mark K p 8) : Transcendental K (tameJ T) := by
  apply transcendental_of_finrank_pos T.base_oneVariable
  rw [IgusaModularDegree.tameJ_degree T, degree_eight]
  decide

private theorem conic_parameter_transcendental (T : Mark K p 8) {w : T.base.functionField}
    (h : tameJ T = conicJ w) : Transcendental K w := by
  intro halg
  obtain ⟨c,hc⟩ := (T.base_oneVariable.isAlgebraic_iff_mem_range_algebraMap
    T.base_oneVariable isIntegrallyClosedIn_of_isAlgClosed).mp halg
  apply tameJ_transcendental T
  rw [← hc, ← map_conicJ (algebraMap K T.base.functionField)] at h
  exact h ▸ isAlgebraic_algebraMap (conicJ c)

private theorem conic_parameter_degree (T : Mark K p 8) {w : T.base.functionField}
    (h : tameJ T = conicJ w) : Module.finrank K⟮w⟯ T.base.functionField = 8 := by
  let : NeZero (2 : K) := ⟨two_ne T⟩
  let e := RatFunc.algEquivOfTranscendental w (conic_parameter_transcendental T h)
  let f := K⟮w⟯.val.comp e.toAlgHom
  have hf : f RatFunc.X = w := RatFunc.algEquivOfTranscendental_X w _
  have hfield : f.fieldRange = K⟮w⟯ := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact (e a).property
    · intro hv
      obtain ⟨a,ha⟩ := e.surjective (⟨v,hv⟩ : K⟮w⟯)
      exact ⟨a, congrArg Subtype.val ha⟩
  have hform : IgusaLevelFour.genericJ K = conicJ (RatFunc.X : RatFunc K) := by
    rw [IgusaLevelFour.genericJ, scaledLegendre_j]
    rfl
  have hfJ : f (IgusaLevelFour.genericJ K) = tameJ T := by
    rw [hform]
    calc
      _ = conicJ (f RatFunc.X) := map_conicJ f.toRingHom _
      _ = _ := by rw [hf, h]
  have hdeg := IgusaModularDegree.degree_pullback f (IgusaLevelFour.genericJ K)
  rw [hfJ, hfield, IgusaLevelFour.conic_j_degree, IgusaModularDegree.tameJ_degree T, degree_eight] at hdeg
  omega

/-- A full level-eight component admits a function of degree four. -/
theorem exists_quartic_function (T : Mark K p 8) :
    ∃ z : T.base.functionField, Transcendental K z ∧ Module.finrank K⟮z⟯ T.base.functionField = 4 := by
  obtain ⟨z,hj⟩ := exists_square_parameter T
  have hz2 := conic_parameter_transcendental T hj
  have hz : Transcendental K z := fun H => hz2 (H.pow 2)
  have hsub : K⟮z^2⟯ ≤ K⟮z⟯ := IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self K z) 2)
  have hdeg := IntermediateField.relfinrank_mul_finrank_top hsub
  rw [hz.relfinrank_adjoin_pow_adjoin 2, conic_parameter_degree T hj] at hdeg
  exact ⟨z,hz,by omega⟩

/-- Full level eight has gonality at most four in every good prime characteristic. -/
theorem gonality_le_four (T : Mark K p 8) : gonality K T.base.functionField ≤ 4 := by
  obtain ⟨z,hz,hd⟩ := exists_quartic_function T
  exact (gonality_le_finrank_adjoin hz).trans_eq hd

/-- The tame gonality bound is strict at every good multiple of eight. -/
theorem tame_strict_of_eight_dvd {M : ℕ} [NeZero M] (T : Mark K p M) (h : 8 ∣ M) :
    24 * gonality K T.base.functionField < principalIndex M := by
  apply IgusaAuxiliaryDescent.tame_strict_upper_of_refinement T h
    (IgusaAuxiliaryDescent.tame_of_dvd T h) (by decide)
  rw [degree_eight]
  have hb := gonality_le_four (IgusaAuxiliaryModuli.reduceMark T h (IgusaAuxiliaryDescent.tame_of_dvd T h) (by decide))
  omega

/-- Every gonality minimizer at a positive Igusa level descends when eight divides the tame level. -/
theorem igusa_minimizer_descends_of_eight_dvd {M : ℕ} [NeZero M] (T : Mark K p M)
    (h : 8 ∣ M) (n : ℕ) {z : (T.positive n).functionField}
    (hz : Module.finrank K⟮z⟯ (T.positive n).functionField = gonality K (T.positive n).functionField) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom :=
  IgusaAllTame.marked_minimizer_descends_of_tame_strict T (tame_strict_of_eight_dvd T h) n hz

/-- The full Igusa cover scales gonality exactly at every good tame multiple of eight. -/
theorem igusa_gonality_of_eight_dvd {M : ℕ} [NeZero M] (T : Mark K p M) (h : 8 ∣ M) (n : ℕ) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField :=
  IgusaAllTame.marked_gonality_eq_of_tame_bound T (tame_strict_of_eight_dvd T h).le n

/-- The normalized quotient bound at every good auxiliary level divisible by eight. -/
theorem normalized_quotient_of_eight_dvd {M : ℕ} [NeZero M] (T : Mark K p M) (h : 8 ∣ M)
    {N : ℕ} (hNM : N ∣ M) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) :
    gonality K T.base.functionField * H.index ≤
      principalIndex M * gonality K (quotientCurve T hNM e H).toScheme.functionField :=
  (IgusaAllTame.presentation_quotient_bounds T hNM e H (tame_strict_of_eight_dvd T h).le).2 hH

#print axioms exists_square_parameter_of_fullLevel
#print axioms exists_quartic_function
#print axioms gonality_le_four
#print axioms tame_strict_of_eight_dvd
#print axioms igusa_minimizer_descends_of_eight_dvd
#print axioms igusa_gonality_of_eight_dvd
#print axioms normalized_quotient_of_eight_dvd

end
end IgusaEightHalving
