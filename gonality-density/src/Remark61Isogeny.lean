import Theorem15Degree

/-!
# A degree-`p` isogeny raising the marked level by `p`

The geometric step of Remark 6.1 uses the complement of the marked line in
`E[p]`, then a lift of the marked point through the dual isogeny. Each choice
lies in a Galois set of cardinality `p`. When `p` is odd, both choices can be
made in orbits of odd cardinality.
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open GonalityTwoPowerOrbit
open scoped WeierstrassCurve Classical

namespace Remark61Isogeny

private theorem eq_prime_of_ne_zero_of_nsmul_eq_zero
    {G : Type*} [AddGroup G] {p : ℕ} (hp : p.Prime) {x : G}
    (hx : x ≠ 0) (hpx : p • x = 0) : addOrderOf x = p := by
  rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hpx) with h | h
  · exact (hx (AddMonoid.addOrderOf_eq_one_iff.mp h)).elim
  · exact h

private theorem natCard_cyclicSubgroups_prime_of_addEquiv {G : Type*} [AddGroup G] {p : ℕ}
    (hp : p.Prime) (e : G ≃+ ZMod p × ZMod p) :
    Nat.card (CyclicSubgroupsOfOrder G p) = p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Finite.of_injective e e.injective
  let pair := ZMod p × ZMod p
  have he : ElementsOfOrder G p ≃ {x : pair // x ≠ 0} :=
    Equiv.subtypeEquiv e.toEquiv fun x ↦ by
      change addOrderOf x = p ↔ e x ≠ 0
      rw [← e.addOrderOf_eq]
      constructor
      · intro h hzero
        rw [hzero, addOrderOf_zero] at h
        exact hp.ne_one h.symm
      · intro hn
        apply eq_prime_of_ne_zero_of_nsmul_eq_zero hp hn
        exact Prod.ext (by simp [nsmul_eq_mul]) (by simp [nsmul_eq_mul])
  have hc : Nat.card (ElementsOfOrder G p) = p * p - 1 := by
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp [pair, ZMod.card]
  rw [natCard_elementsOfOrder_eq_mul p, Nat.totient_prime hp] at hc
  apply Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.one_lt)
  calc
    _ = p * p - 1 := hc
    _ = _ := by
      rw [Nat.mul_sub_left_distrib, mul_one, add_mul, one_mul]
      omega

private theorem addOrderOf_nsmul_div_of_dvd {G : Type*} [AddGroup G] {N p : ℕ}
    {P : G} (hP : addOrderOf P = N) (hpN : p ∣ N) (hN : N ≠ 0) :
    addOrderOf ((N / p) • P) = p := by
  have hdiv : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hn : N / p ≠ 0 := by
    intro hz
    have := Nat.div_mul_cancel hpN
    rw [hz, zero_mul] at this
    exact hN this.symm
  rw [addOrderOf_nsmul_of_dvd hn (hP.symm ▸ hdiv), hP]
  exact Nat.div_div_self hpN hN

private theorem order_eq_mul_of_order_nsmul {G : Type*} [AddGroup G] {p N : ℕ}
    (hp : p.Prime) (hpN : p ∣ N) {Q : G} (hQ : addOrderOf (p • Q) = N) :
    addOrderOf Q = p * N := by
  rw [addOrderOf_nsmul' _ hp.ne_zero] at hQ
  let n := addOrderOf Q
  change n / n.gcd p = N at hQ
  have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left n p)
  rw [hQ] at hmul
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right n p) with hl | hr
  · rw [hl, mul_one] at hmul
    rw [← hmul, Nat.gcd_eq_right hpN] at hl
    exact (hp.ne_one hl).elim
  · rw [hr] at hmul
    exact hmul.symm.trans (mul_comm N p)

private theorem addOrderOf_map_of_avoids_marked_line {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) {p N : ℕ} (hp : p.Prime) {P : G}
    (hP : addOrderOf P = N) (hker : ∀ x, f x = 0 → p • x = 0)
    (havoid : f ((N / p) • P) ≠ 0) : addOrderOf (f P) = N := by
  let d := addOrderOf (f P)
  have hd : d ∣ N := hP ▸ addOrderOf_map_dvd f P
  have hd0 : d • f P = 0 := addOrderOf_nsmul_eq_zero _
  have hNd : N ∣ p * d := by
    rw [← hP, addOrderOf_dvd_iff_nsmul_eq_zero, ← smul_smul]
    exact hker _ (by rw [map_nsmul, hd0])
  obtain ⟨k, hk⟩ := hd
  have hdpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd
    apply havoid
    rw [map_nsmul, hk, hd, zero_mul, Nat.zero_div, zero_nsmul]
  have hkp : k ∣ p := by
    rw [hk, mul_comm p d] at hNd
    exact (Nat.mul_dvd_mul_iff_left hdpos).mp hNd
  rcases (Nat.dvd_prime hp).mp hkp with h | h
  · simpa only [h, mul_one] using hk.symm
  · apply (havoid ?_).elim
    rw [hk, h, Nat.mul_div_cancel _ hp.pos, map_nsmul]
    exact hd0

private theorem exists_orbit_le_and_odd {Γ X : Type*} [Group Γ] [MulAction Γ X] (S : Set X)
    (hS : S.Finite) (hn : S.ncard ≠ 0)
    (hstable : ∀ (γ : Γ) (x : X), x ∈ S → γ • x ∈ S) :
    ∃ x ∈ S, (MulAction.orbit Γ x).ncard ≤ S.ncard ∧
      (Odd S.ncard → Odd (MulAction.orbit Γ x).ncard) := by
  let : Finite S := hS
  let : MulAction Γ S :=
    { smul := fun γ x ↦ ⟨γ • x.val, hstable γ x.val x.property⟩
      one_smul := fun x ↦ Subtype.ext (one_smul Γ x.val)
      mul_smul := fun γ δ x ↦ Subtype.ext (mul_smul γ δ x.val) }
  have ho (x : S) : (MulAction.orbit Γ x).ncard = (MulAction.orbit Γ x.val).ncard := by
    rw [← MulAction.index_stabilizer, ← MulAction.index_stabilizer]
    congr 1
    ext γ
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have hle (x : S) : (MulAction.orbit Γ x.val).ncard ≤ S.ncard :=
    Set.ncard_le_ncard (by
      rintro _ ⟨γ, rfl⟩
      exact hstable γ _ x.property) hS
  by_cases hodd : Odd S.ncard
  · have hex : ∃ x : S, Odd (MulAction.orbit Γ x).ncard := by
      by_contra! h
      let : Fintype (Quotient (MulAction.orbitRel Γ S)) := Fintype.ofFinite _
      have hsum : S.ncard =
          ∑ c : Quotient (MulAction.orbitRel Γ S), (MulAction.orbit Γ c.out).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_congr (MulAction.selfEquivSigmaOrbits Γ S),
          Nat.card_sigma]
        simp only [Nat.card_coe_set_eq]
      apply (Nat.not_even_iff_odd.mpr hodd)
      rw [hsum]
      exact Finset.even_sum _ (fun c _ ↦ h c.out)
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, x.property, hle x, fun _ ↦ ho x ▸ hx⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hn
    exact ⟨x, hx, hle ⟨x, hx⟩, fun h ↦ (hodd h).elim⟩

section FirstField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [DecidableEq K] [DecidableEq Ω] [CharZero Ω] [IsSepClosed Ω]

omit [CharZero Ω] [IsSepClosed Ω] in
private theorem cast_pointMap_eq_of_isogeny_heq
    {A B A' B' : WeierstrassCurve Ω} [A.IsElliptic] [B.IsElliptic]
    [A'.IsElliptic] [B'.IsElliptic] (hA : A = A') (hB : B = B')
    {φ : Isogeny A.toAffine B.toAffine} {φ' : Isogeny A'.toAffine B'.toAffine}
    (hφ : HEq φ φ') (P : A.toAffine.Point) :
    (Hom.ofIsogeny φ').pointMap (cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hA) P) =
      cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hB) ((Hom.ofIsogeny φ).pointMap P) := by
  subst A' B'
  cases eq_of_heq hφ
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first extension has degree at most `p). Its quotient isogeny preserves the
order of the marked point. -/
theorem exists_prime_quotient (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) {p N : ℕ} (hp : p.Prime)
    (hN : N ≠ 0) (hpN : p ∣ N) (hP : addOrderOf P = N) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (V : WeierstrassCurve L) (_ : V.IsElliptic) (φ : Isogeny (W⁄L).toAffine V.toAffine),
      Module.finrank K L ≤ p ∧ φ.degree = p ∧
        addOrderOf ((Hom.ofIsogeny φ).pointMap
          (P.mapAlong (algebraMap K L) (algebraMap K L).injective)) = N ∧
        (Odd p → Odd (Module.finrank K L)) := by
  let T := (N / p) • P
  let T' : (W⁄Ω).toAffine.Point := T.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective
  have hT : addOrderOf T = p := addOrderOf_nsmul_div_of_dvd hP hpN hN
  have hT' : addOrderOf T' = p :=
    (GonalityIsogenyClass.addOrderOf_mapAlong_field T _).trans hT
  let G := AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)
  let t : G := ⟨T', by
    change (p : ℤ) • T' = 0
    rw [natCast_zsmul, ← hT', addOrderOf_nsmul_eq_zero]⟩
  have ho : addOrderOf t = p := (AddSubgroup.addOrderOf_coe t).symm.trans hT'
  obtain ⟨e⟩ : Nonempty (G ≃+ ZMod p × ZMod p) :=
    by convert (W⁄Ω).torsion_addEquiv_prod p (Nat.cast_ne_zero.mpr hp.ne_zero)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite G := Finite.of_injective e e.injective
  let X := CyclicSubgroupsOfOrder G p
  let C₀ : X := ⟨AddSubgroup.zmultiples t, inferInstance, (Nat.card_zmultiples t).trans ho⟩
  let : MulAction (Ω ≃ₐ[K] Ω) X := affineTorsionCyclicSubgroupAction W p
  have hf (σ : Ω ≃ₐ[K] Ω) : σ • C₀ = C₀ := by
    apply Subtype.ext
    let γ := Multiplicative.toAdd (W.torsionGaloisAction (p : ℤ) σ)
    change (AddSubgroup.zmultiples t).map γ.toAddMonoidHom = AddSubgroup.zmultiples t
    rw [AddMonoidHom.map_zmultiples]
    congr 1
    apply Subtype.ext
    exact (W.torsionGaloisAction_apply_coe _ _ _).trans
      (pointGaloisAction_mapAlong_algebraMap σ T)
  let S : Set X := {C₀}ᶜ
  have hS : S.ncard = p := by
    rw [show S = {C₀}ᶜ from rfl, Set.ncard_compl, natCard_cyclicSubgroups_prime_of_addEquiv hp e,
      Set.ncard_singleton, Nat.add_sub_cancel]
  have hStable (σ : Ω ≃ₐ[K] Ω) (C : X) (hC : C ∈ S) : σ • C ∈ S := by
    change C ∉ ({C₀} : Set X) at hC
    change σ • C ∉ ({C₀} : Set X)
    rw [Set.mem_singleton_iff] at hC ⊢
    rw [← hf σ]
    exact fun h ↦ hC (smul_left_cancel σ h)
  obtain ⟨C, hC, hOrbit, hOdd⟩ :=
    exists_orbit_le_and_odd (Γ := Ω ≃ₐ[K] Ω) S (Set.toFinite _) (hS ▸ hp.ne_zero) hStable
  have hne : C ≠ C₀ := by simpa [S] using hC
  let H := affineTorsionCyclicStabilizer W p C
  have hH : IsOpen (H : Set (Ω ≃ₐ[K] Ω)) :=
    isOpen_affineTorsionCyclicStabilizer W p hp.pos C
  let L := IntermediateField.fixedField H
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_fixedField_of_isOpen hH
  have hLrank : Module.finrank K L = (MulAction.orbit (Ω ≃ₐ[K] Ω) C).ncard :=
    (IntermediateField.finrank_fixedField_of_isOpen hH).trans (MulAction.index_stabilizer _ _)
  have hL : Module.finrank K L ≤ p := hLrank.trans_le (hOrbit.trans_eq hS)
  have hLodd : Odd p → Odd (Module.finrank K L) := by
    rw [hLrank]
    exact fun hpOdd ↦ hOdd (hS.symm ▸ hpOdd)
  let i := (Point.equivBaseChangeSelf (W⁄Ω).toAffine).toAddMonoidHom.comp G.subtype
  let D := C.val.map i
  have hi : Function.Injective i :=
    (Point.equivBaseChangeSelf (W⁄Ω).toAffine).injective.comp Subtype.val_injective
  have hDcard : Nat.card D = p :=
    (Nat.card_congr (C.val.equivMapOfInjective i hi).toEquiv).symm.trans C.property.2
  have : Finite D := Nat.finite_of_card_ne_zero (hDcard ▸ hp.ne_zero)
  have hstab (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ H) (R : (W⁄Ω).toAffine.Point)
      (hR : Point.equivBaseChangeSelf _ R ∈ D) :
      Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) R) ∈ D := by
    let γ := Multiplicative.toAdd (W.torsionGaloisAction (p : ℤ) σ)
    have hpres : C.val.map γ.toAddMonoidHom = C.val := congrArg Subtype.val hσ
    obtain ⟨x, hx, he⟩ := hR
    have hxR : x.val = R := (Point.equivBaseChangeSelf (W⁄Ω).toAffine).injective he
    have hγx : γ x ∈ C.val := by
      rw [← hpres]
      exact ⟨x, hx, rfl⟩
    refine ⟨γ x, hγx, ?_⟩
    change Point.equivBaseChangeSelf _ (γ x).val =
      Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) R)
    rw [W.torsionGaloisAction_apply_coe, hxR]
  obtain ⟨V, hVell, hV, φ, hφ⟩ :=
    SporadicIsogenyDescent.exists_velu_quotient_over_fixedField W D H hH hstab
  have hφdeg : φ.degree = p :=
    (SporadicIsogenyDescent.degree_eq_card_of_velu_baseChange W L D V hV φ hφ).trans hDcard
  have htD : Point.equivBaseChangeSelf _ T' ∉ D := by
    rintro ⟨x, hx, hxt⟩
    have hxt' : x = t := hi hxt
    have htc : t ∈ C.val := hxt' ▸ hx
    apply hne
    apply Subtype.ext
    exact (zmultiples_eq_of_addOrderOf_eq_card C.val ⟨t, htc⟩
      ((AddSubgroup.addOrderOf_coe (⟨t, htc⟩ : C.val)).symm.trans
        (ho.trans C.property.2.symm))).symm
  have htVelu : (Hom.ofIsogeny (veluIsogeny (W⁄Ω).toAffine D)).pointMap T' ≠ 0 := by
    intro hz
    apply htD
    rw [← ker_veluIsogeny (W⁄Ω).toAffine D]
    exact ((veluIsogeny (W⁄Ω).toAffine D).mem_ker_iff_toPointHom_eq_zero T').mpr
      ((Hom.pointMap_ofIsogeny_eq_toPointHom _ _).symm.trans hz)
  let f := Hom.ofIsogeny φ
  let P_L : (W⁄L).toAffine.Point := P.mapAlong (algebraMap K L) (algebraMap K L).injective
  have hPL : addOrderOf P_L = N :=
    (GonalityIsogenyClass.addOrderOf_mapAlong_field P _).trans hP
  have hsurvive : f.pointMap ((N / p) • P_L) ≠ 0 := by
    intro hz
    apply htVelu
    let T_L : (W⁄L).toAffine.Point := Point.map (W' := W) (Algebra.ofId K L) T
    let T_LL : ((W⁄L)⁄Ω).toAffine.Point :=
      T_L.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective
    have htL : T_L = (N / p) • P_L := by
      change Point.map (W' := W) (Algebra.ofId K L) ((N / p) • P) = _
      rw [map_nsmul]
      exact congrArg ((N / p) • ·) (Point.mapAlong_eq_map P).symm
    have htmap : (Hom.ofIsogeny (φ.map (algebraMap L Ω))).pointMap T_LL = 0 := by
      rw [← Hom.ofIsogeny_map]
      calc
        _ = (f.pointMap T_L).mapAlong (algebraMap L Ω) (algebraMap L Ω).injective :=
          Hom.pointMap_map f (algebraMap L Ω) T_L
        _ = 0 := by rw [htL, hz, Point.mapAlong_zero]
    have hcast : cast (congrArg (fun A : WeierstrassCurve Ω ↦ A.toAffine.Point)
        (W.baseChange_baseChange (A := L) Ω)) T_LL = T' := by
      calc
        _ = Point.map (W' := W) L.val T_L := (Point.map_eq_cast_mapAlong L.val T_L).symm
        _ = T' := by
          dsimp only [T_L]
          rw [Point.map_map]
          exact (Point.mapAlong_eq_map T).symm
    have hc := cast_pointMap_eq_of_isogeny_heq (W.baseChange_baseChange (A := L) Ω) hV hφ T_LL
    rw [hcast] at hc
    exact hc.trans ((congrArg (cast (congrArg (fun A : WeierstrassCurve Ω ↦ A.toAffine.Point) hV))
      htmap).trans (Point.cast_zero hV))
  refine ⟨L, inferInstance, V, hVell, φ, hL, hφdeg, ?_, hLodd⟩
  exact addOrderOf_map_of_avoids_marked_line f.pointMapHom hp hPL
    (fun x hx ↦ hφdeg ▸ φ.nsmul_eq_zero_of_mem_ker_pointMapHom hx) hsurvive

end FirstField

section DualLift

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [DecidableEq K] [DecidableEq Ω] [CharZero Ω] [IsSepClosed Ω]

set_option backward.isDefEq.respectTransparency false in
/-- A point lifts through a degree-`p` dual over an extension of degree at most `p`.
If the forward isogeny preserves the marked order `N` divisible by `p`,
the lift has exact order `pN`. -/
theorem exists_dual_lift {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (P : W.toAffine.Point)
    {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hφ : φ.degree = p)
    (hPN : addOrderOf ((Hom.ofIsogeny φ).pointMap P) = N) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (Q : (V⁄L).toAffine.Point),
      Module.finrank K L ≤ p ∧ addOrderOf Q = p * N ∧
        (Hom.ofIsogeny (φ.dual.map (algebraMap K L))).pointMap Q =
          P.mapAlong (algebraMap K L) (algebraMap K L).injective ∧
        (Odd p → Odd (Module.finrank K L)) := by
  let ψ := Hom.ofIsogeny φ.dual
  let φbar : Isogeny (V⁄Ω).toAffine (W⁄Ω).toAffine := φ.dual.map (algebraMap K Ω)
  let Pbar : (W⁄Ω).toAffine.Point := P.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective
  let ρ := V.pointGaloisAction (K := Ω)
  let : MulAction (Ω ≃ₐ[K] Ω) (V⁄Ω).toAffine.Point :=
    { smul := fun σ Q ↦ Multiplicative.toAdd (ρ σ) Q
      one_smul := fun Q ↦ by
        change Multiplicative.toAdd (ρ 1) Q = Q
        rw [map_one, toAdd_one, AddAut.zero_apply]
      mul_smul := fun σ τ Q ↦ by
        change Multiplicative.toAdd (ρ (σ * τ)) Q =
          Multiplicative.toAdd (ρ σ) (Multiplicative.toAdd (ρ τ) Q)
        rw [map_mul, toAdd_mul, AddAut.add_apply] }
  let fiber : Set (V⁄Ω).toAffine.Point := {Q | φbar.toPointHom Q = Pbar}
  have hCard : fiber.ncard = p :=
    (φbar.ncard_fiber_toPointHom_eq_degree Pbar).trans
      ((Isogeny.degree_map φ.dual _).trans (φ.degree_dual.trans hφ))
  have hs (σ : Ω ≃ₐ[K] Ω) (R : (V⁄Ω).toAffine.Point) (hR : R ∈ fiber) : σ • R ∈ fiber := by
    have hψR : (ψ.map (algebraMap K Ω)).pointMap R = Pbar := by
      rw [Hom.ofIsogeny_map]
      exact (Hom.pointMap_ofIsogeny_eq_toPointHom _ _).trans hR
    change φbar.toPointHom (Multiplicative.toAdd (V.pointGaloisAction σ) R) = Pbar
    rw [V.pointGaloisAction_apply, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← Hom.ofIsogeny_map, Hom.pointMap_map_algebraMap_map, hψR]
    rw [← W.pointGaloisAction_apply]
    exact pointGaloisAction_mapAlong_algebraMap σ P
  obtain ⟨R, hR, hOrbit, hOdd⟩ := exists_orbit_le_and_odd (Γ := Ω ≃ₐ[K] Ω) fiber
    (φbar.finite_setOf_toPointHom_eq Pbar) (hCard ▸ hp.ne_zero) hs
  have hψR : (ψ.map (algebraMap K Ω)).pointMap R = Pbar := by
    rw [Hom.ofIsogeny_map]
    exact (Hom.pointMap_ofIsogeny_eq_toPointHom _ _).trans hR
  let H := MulAction.stabilizer (Ω ≃ₐ[K] Ω) R
  let L := IntermediateField.fixedField H
  have hH : IsOpen (H : Set (Ω ≃ₐ[K] Ω)) := by
    obtain ⟨S, hS⟩ := V.exists_finset_pointGaloisAction_eq_self R
    let E := IntermediateField.adjoin K (↑S : Set Ω)
    have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
      (S := (↑S : Set Ω)) fun x _ ↦ Algebra.IsIntegral.isIntegral x
    refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) ?_ E.fixingSubgroup_isOpen
    intro σ hσ
    change Multiplicative.toAdd (V.pointGaloisAction σ) R = R
    exact hS σ fun x hx ↦ (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ x
      (IntermediateField.subset_adjoin K _ hx)
  have hLrank : Module.finrank K L = (MulAction.orbit (Ω ≃ₐ[K] Ω) R).ncard :=
    (IntermediateField.finrank_fixedField_of_isOpen hH).trans (MulAction.index_stabilizer _ _)
  have hdeg : Module.finrank K L ≤ p := hLrank.trans_le (hOrbit.trans_eq hCard)
  have hLodd : Odd p → Odd (Module.finrank K L) := by
    rw [hLrank]
    exact fun hpOdd ↦ hOdd (hCard.symm ▸ hpOdd)
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_fixedField_of_isOpen hH
  obtain ⟨Q, hQ⟩ := SporadicIsogenyDescent.exists_point_over_fixedField V H R (fun σ hσ ↦ by
    rw [← V.pointGaloisAction_apply]
    exact hσ)
  have hQ' : (Hom.ofIsogeny (φ.dual.map (algebraMap K L))).pointMap Q =
      P.mapAlong (algebraMap K L) (algebraMap K L).injective := by
    apply Point.map_injective (W' := W) (IsScalarTower.toAlgHom K L Ω)
    rw [← Hom.ofIsogeny_map, ← Hom.pointMap_map_algebraMap_map, hQ, hψR,
      Point.mapAlong_eq_map, Point.map_map]
    exact Point.mapAlong_eq_map P
  refine ⟨L, inferInstance, Q, hdeg, order_eq_mul_of_order_nsmul hp hpN ?_, hQ', hLodd⟩
  have hdual := (φ.map (algebraMap K L)).pointMap_pointMap_dual Q
  rw [← Isogeny.dual_map, Isogeny.degree_map, hφ, hQ', ← Hom.ofIsogeny_map, Hom.pointMap_map] at hdual
  rw [← hdual, GonalityIsogenyClass.addOrderOf_mapAlong_field, hPN]

end DualLift

section PrimeStep

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [DecidableEq K] [DecidableEq Ω] [CharZero Ω] [IsSepClosed Ω]

private theorem cast_source_degree_dualPointMap {F : Type*} [Field F] [DecidableEq F]
    {A A' B : WeierstrassCurve F} [A.IsElliptic] [A'.IsElliptic] [B.IsElliptic]
    (h : A = A') (φ : Isogeny A.toAffine B.toAffine) (Q : B.toAffine.Point) :
    let ψ := cast (congrArg (fun U : WeierstrassCurve F ↦ Isogeny U.toAffine B.toAffine) h) φ
    ψ.degree = φ.degree ∧
      (Hom.ofIsogeny ψ.dual).pointMap Q =
        cast (congrArg (fun U : WeierstrassCurve F ↦ U.toAffine.Point) h)
          ((Hom.ofIsogeny φ.dual).pointMap Q) := by
  subst A'
  exact ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two Galois-orbit bounds give a degree at most `p²` extension over which
a degree-`p` isogenous curve has a point of exact order `pN`. The point maps
under the dual to the original marked point. When `p` is odd, the extension
has odd degree. -/
theorem exists_prime_step (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) {p N : ℕ} (hp : p.Prime)
    (hN : N ≠ 0) (hpN : p ∣ N) (hP : addOrderOf P = N) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (V : WeierstrassCurve L) (_ : V.IsElliptic)
      (φ : Isogeny (W⁄L).toAffine V.toAffine) (Q : V.toAffine.Point),
      Module.finrank K L ≤ p ^ 2 ∧ φ.degree = p ∧ addOrderOf Q = p * N ∧
        (Hom.ofIsogeny φ.dual).pointMap Q =
          P.mapAlong (algebraMap K L) (algebraMap K L).injective ∧
        (Odd p → Odd (Module.finrank K L)) := by
  obtain ⟨L, hLfin, V, hVell, φ, hL, hφ, hφP, hLodd⟩ := exists_prime_quotient (Ω := Ω) W P hp hN hpN hP
  have : V.IsElliptic := hVell
  have : FiniteDimensional K L := hLfin
  let P_L : (W⁄L).toAffine.Point := P.mapAlong (algebraMap K L) (algebraMap K L).injective
  obtain ⟨M, hMfin, Q, hM, hQ, hφQ, hModd⟩ := exists_dual_lift (Ω := Ω) φ P_L hp hpN hφ hφP
  have : FiniteDimensional L M := hMfin
  have : FiniteDimensional K M := FiniteDimensional.trans K L M
  let E := M.restrictScalars K
  let V' : WeierstrassCurve E := V⁄M
  have hV' : V'.IsElliptic := by
    change (V.map (algebraMap L M)).IsElliptic
    infer_instance
  have : V'.IsElliptic := hV'
  have hfinrank : Module.finrank K E = Module.finrank K M := rfl
  have hEfin : FiniteDimensional K E := Module.finite_of_finrank_pos
    (hfinrank.symm ▸ Module.finrank_pos (R := K) (M := M))
  have hE : Module.finrank K E ≤ p ^ 2 := by
    rw [hfinrank, ← Module.finrank_mul_finrank K L M, pow_two]
    exact Nat.mul_le_mul hL hM
  have hW : (W⁄L)⁄M = W⁄E := W.baseChange_baseChange (A := L) M
  let φ_M : Isogeny ((W⁄L)⁄M).toAffine V'.toAffine := φ.map (algebraMap L M)
  let φ_E : Isogeny (W⁄E).toAffine V'.toAffine :=
    cast (congrArg (fun U : WeierstrassCurve E ↦ Isogeny U.toAffine V'.toAffine) hW) φ_M
  have : (W⁄E).IsElliptic := by
    change (W.map (algebraMap K E)).IsElliptic
    infer_instance
  have : ((W⁄L)⁄M).IsElliptic := by
    rw [hW]
    infer_instance
  obtain ⟨hφ_E, hφdual⟩ := cast_source_degree_dualPointMap hW φ_M Q
  have hEodd (hpOdd : Odd p) : Odd (Module.finrank K E) := by
    rw [hfinrank, ← Module.finrank_mul_finrank K L M]
    exact (hLodd hpOdd).mul (hModd hpOdd)
  refine ⟨E, hEfin, V', hV', φ_E, Q, hE,
    hφ_E.trans ((Isogeny.degree_map φ _).trans hφ), hQ, ?_, hEodd⟩
  change (Hom.ofIsogeny φ_E.dual).pointMap Q = _
  calc
    _ = cast (congrArg (fun U : WeierstrassCurve E ↦ U.toAffine.Point) hW)
        ((Hom.ofIsogeny φ_M.dual).pointMap Q) := hφdual
    _ = cast (congrArg (fun U : WeierstrassCurve E ↦ U.toAffine.Point) hW)
        (P_L.mapAlong (algebraMap L M) (algebraMap L M).injective) := by
      apply congrArg
      change (Hom.ofIsogeny (φ.map (algebraMap L M)).dual).pointMap Q = _
      rw [← Isogeny.dual_map]
      exact hφQ
    _ = Point.map (W' := W) (IsScalarTower.toAlgHom K L M) P_L :=
      (Point.map_eq_cast_mapAlong (IsScalarTower.toAlgHom K L M) P_L).symm
    _ = _ := by
      dsimp only [P_L]
      rw [Point.mapAlong_eq_map, Point.map_map]
      exact (Point.mapAlong_eq_map (K := M) P).symm

end PrimeStep

section GeometricIsogeny

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {L : IntermediateField K Ω} {W : WeierstrassCurve K} {V : WeierstrassCurve L}

/-- Base change of an isogeny from a curve itself obtained by scalar extension. -/
noncomputable def geometricIsogeny (φ : Isogeny (W⁄L).toAffine V.toAffine) :
    Isogeny (W⁄Ω).toAffine (V⁄Ω).toAffine :=
  cast (congrArg (fun U : WeierstrassCurve Ω ↦ Isogeny U.toAffine (V⁄Ω).toAffine)
    (W.baseChange_baseChange (A := L) Ω)) (φ.map (algebraMap L Ω))

variable [W.IsElliptic] [V.IsElliptic] [DecidableEq K] [DecidableEq Ω]

omit [DecidableEq K] in
set_option backward.isDefEq.respectTransparency false in
/-- Moving from the field of definition to the geometric field preserves the isogeny degree. -/
theorem geometricIsogeny_degree (φ : Isogeny (W⁄L).toAffine V.toAffine) :
    (geometricIsogeny φ).degree = φ.degree := by
  let ψ := φ.map (algebraMap L Ω)
  exact (cast_source_degree_dualPointMap (W.baseChange_baseChange (A := L) Ω) ψ 0).1.trans
    (Isogeny.degree_map φ _)

set_option backward.isDefEq.respectTransparency false in
/-- Extension to geometric points preserves the equation sending the new mark
through the dual isogeny to the old mark. -/
theorem geometricIsogeny_dual_pointMap (φ : Isogeny (W⁄L).toAffine V.toAffine)
    (P : W.toAffine.Point) (Q : V.toAffine.Point)
    (h : (Hom.ofIsogeny φ.dual).pointMap Q =
      P.mapAlong (algebraMap K L) (algebraMap K L).injective) :
    (Hom.ofIsogeny (geometricIsogeny φ).dual).pointMap
      (Q.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective) =
        P.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective := by
  let P_L : (W⁄L).toAffine.Point := P.mapAlong (algebraMap K L) (algebraMap K L).injective
  let Q_Ω : (V⁄Ω).toAffine.Point := Q.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective
  let ψ := φ.map (algebraMap L Ω)
  let eqW := W.baseChange_baseChange (A := L) Ω
  change (Hom.ofIsogeny (geometricIsogeny φ).dual).pointMap Q_Ω = _
  calc
    _ = cast (congrArg (fun U : WeierstrassCurve Ω ↦ U.toAffine.Point) eqW)
        ((Hom.ofIsogeny ψ.dual).pointMap Q_Ω) :=
      (cast_source_degree_dualPointMap eqW ψ Q_Ω).2
    _ = cast (congrArg (fun U : WeierstrassCurve Ω ↦ U.toAffine.Point) eqW)
          (P_L.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective) := by
      apply congrArg
      change (Hom.ofIsogeny (φ.map (algebraMap L Ω)).dual).pointMap Q_Ω = _
      rw [← Isogeny.dual_map, ← Hom.ofIsogeny_map]
      exact (Hom.pointMap_map (Hom.ofIsogeny φ.dual) (algebraMap L Ω) Q).trans
        (congrArg (Point.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective) h)
    _ = Point.map (W' := W) L.val P_L := (Point.map_eq_cast_mapAlong L.val P_L).symm
    _ = _ := by
      dsimp only [P_L]
      rw [Point.mapAlong_eq_map, Point.map_map]
      exact (Point.mapAlong_eq_map P).symm

end GeometricIsogeny

#print axioms exists_prime_quotient
#print axioms exists_dual_lift
#print axioms exists_prime_step
#print axioms geometricIsogeny_degree
#print axioms geometricIsogeny_dual_pointMap

end Remark61Isogeny
