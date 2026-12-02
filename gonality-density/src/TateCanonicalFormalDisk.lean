import TatePuncturedJFlat

/-!
# The canonical modular normalization over the arithmetic formal Tate disk
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

/-- The actual arithmetic canonical model base changed to the unpunctured formal Tate disk. -/
abbrev tateCanonicalFormalModel :=
  pullback (modularNormalizationToJLine N) (tateFormalJMap N R)

/-- The structural map of the canonical model over the unpunctured formal disk. -/
abbrev tateCanonicalFormalStructure :
    tateCanonicalFormalModel N R ⟶ Spec (.of R⟦X⟧) := pullback.snd _ _

/-- Invert the formal parameter on the Tate disk. -/
abbrev tateFormalDiskPuncture : Spec (.of (PuncturedTateDisk R)) ⟶ Spec (.of R⟦X⟧) :=
  Spec.map (CommRingCat.ofHom (algebraMap R⟦X⟧ (PuncturedTateDisk R)))

/-- The unpunctured model is finite over the base formal disk. -/
theorem tateCanonicalFormalStructure_finite (hN : 4 ≤ N) :
    IsFinite (tateCanonicalFormalStructure N R) := by
  have := modularNormalizationToJLine_isFinite N hN
  infer_instance

private theorem puncturedTateModularToCanonical_comp_snd :
    puncturedTateModularToCanonical N R ≫ pullback.snd _ _ = puncturedTateModularStructure N R := by
  unfold puncturedTateModularToCanonical
  exact Over.w _

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the formal base's puncture in the canonical model is the actual
fine modular Tate pullback, compatibly with its structure over the punctured base. -/
theorem tateCanonicalFormalPuncture_modularIso_of_signComparison [IsNoetherianRing R] [Module.Flat (PrimeToLevelRing N) R]
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) :
    ∃ e : puncturedTateModularScheme N R ≅
        pullback (tateCanonicalFormalStructure N R) (tateFormalDiskPuncture R),
      e.hom ≫ pullback.snd _ _ = puncturedTateModularStructure N R := by
  let f := modularNormalizationToJLine N
  let g := tateFormalJMap N R
  let r : (puncturedTateFamily N R).base ⟶ Spec (.of R⟦X⟧) := tateFormalDiskPuncture R
  let p := tateCanonicalFormalStructure N R
  have h := (IsPullback.of_hasPullback p r).paste_horiz (IsPullback.of_hasPullback f g)
  have hg : ellipticFamilyJMap N (puncturedTateFamily N R) = r ≫ g :=
    puncturedTateFamily_jMap_eq_formal N R
  rw [← hg] at h
  have : IsIso (puncturedTateModularToCanonical N R) :=
    puncturedTateModularToCanonical_isIso_of_signComparison N R hN hSign
  refine ⟨asIso (puncturedTateModularToCanonical N R) ≪≫ h.isoPullback.symm, ?_⟩
  change (puncturedTateModularToCanonical N R ≫ h.isoPullback.inv) ≫ pullback.snd p r = _
  rw [Category.assoc, h.isoPullback_inv_snd]
  exact puncturedTateModularToCanonical_comp_snd N R

/-- The even-level form of the punctured sign comparison result. -/
theorem tateCanonicalFormalPuncture_modularIso [IsNoetherianRing R] [Module.Flat (PrimeToLevelRing N) R]
    (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    ∃ e : puncturedTateModularScheme N R ≅
        pullback (tateCanonicalFormalStructure N R) (tateFormalDiskPuncture R),
      e.hom ≫ pullback.snd _ _ = puncturedTateModularStructure N R :=
  tateCanonicalFormalPuncture_modularIso_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

/-- The actual affine coordinate ring of the canonical model over the Tate disk. -/
abbrev TateCanonicalFormalRing := Γ(tateCanonicalFormalModel N R, ⊤)

/-- The parameter q as a global section of the unpunctured canonical model. -/
def tateCanonicalFormalParameter : TateCanonicalFormalRing N R :=
  (tateCanonicalFormalStructure N R).appTop ((Scheme.ΓSpecIso (.of R⟦X⟧)).inv PowerSeries.X)

set_option backward.isDefEq.respectTransparency false in
/-- Inverting the parameter in the canonical formal ring gives the actual punctured
modular algebra. -/
theorem tateCanonicalFormalRing_localization_eq_modularRing_of_signComparison [IsNoetherianRing R]
    [Module.Flat (PrimeToLevelRing N) R] (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) :
    Nonempty (Localization.Away (tateCanonicalFormalParameter N R) ≃+*
      PuncturedTateModularRing N R) := by
  obtain ⟨e, _⟩ := tateCanonicalFormalPuncture_modularIso_of_signComparison N R hN hSign
  let C := tateCanonicalFormalModel N R
  let p := tateCanonicalFormalStructure N R
  let r := tateFormalDiskPuncture R
  let s := tateCanonicalFormalParameter N R
  let i : puncturedTateModularScheme N R ⟶ C := e.hom ≫ pullback.fst p r
  have : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion (Spec.map
    (CommRingCat.ofHom (algebraMap R⟦X⟧ (PuncturedTateDisk R)))))
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (e.hom ≫ pullback.fst p r))
  have : IsFinite p := tateCanonicalFormalStructure_finite N R hN
  have : IsAffine C := isAffine_of_isAffineHom p
  have hU : i.opensRange = C.basicOpen s := by
    have hi : i.opensRange = (pullback.fst p r).opensRange := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨e.hom x, rfl⟩
      · rintro ⟨x, rfl⟩
        refine ⟨e.inv x, ?_⟩
        change (e.inv ≫ i) x = _
        rw [show e.inv ≫ i = pullback.fst p r by simp [i]]
    have hr : r.opensRange = PrimeSpectrum.basicOpen (PowerSeries.X : R⟦X⟧) :=
      Scheme.Hom.opensRange_localizationAway (R := (CommRingCat.of R⟦X⟧)) _
    have ha : (Spec (.of R⟦X⟧)).basicOpen ((Scheme.ΓSpecIso (.of R⟦X⟧)).inv PowerSeries.X) =
        r.opensRange :=
      (basicOpen_eq_of_affine (R := CommRingCat.of R⟦X⟧) PowerSeries.X).trans hr.symm
    rw [hi, Scheme.Hom.opensRange_pullbackFst, ← ha, Scheme.preimage_basicOpen_top]
    rfl
  let a := i.isoOpensRange ≪≫ C.isoOfEq hU
  let b : Γ(C.basicOpen s, ⊤) ≅ Γ(puncturedTateModularScheme N R, ⊤) := Scheme.Γ.mapIso a.op
  let c := (C.basicOpen s).topIso
  let k : Localization.Away s ≃ₐ[TateCanonicalFormalRing N R] Γ(C, C.basicOpen s) :=
    IsLocalization.algEquiv (Submonoid.powers s) _ _
  exact ⟨k.toRingEquiv.trans (c.symm ≪≫ b).commRingCatIsoToRingEquiv⟩

/-- The even-level form of the punctured sign comparison result. -/
theorem tateCanonicalFormalRing_localization_eq_modularRing [IsNoetherianRing R]
    [Module.Flat (PrimeToLevelRing N) R] (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    Nonempty (Localization.Away (tateCanonicalFormalParameter N R) ≃+*
      PuncturedTateModularRing N R) :=
  tateCanonicalFormalRing_localization_eq_modularRing_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

private instance formalAtThreeLevel_neZero (k : ℕ) : NeZero (primeThreeLevel k) :=
  ⟨Nat.ne_of_gt ((by decide : 0 < 4).trans_le (four_le_primeThreeLevel k))⟩

/-- At the levels used in the paper, the actual arithmetic formal canonical chart
recovers the actual punctured modular algebra on inverting q. -/
theorem tateCanonicalFormalRing_localization_eq_modularRing_atThree (k : ℕ) (S : Type)
    [CommRing S] [IsDomain S] [CharZero S] [IsNoetherianRing S]
    [Algebra (PrimeToLevelRing (primeThreeLevel k)) S] :
    Nonempty (Localization.Away (tateCanonicalFormalParameter (primeThreeLevel k) S) ≃+*
      PuncturedTateModularRing (primeThreeLevel k) S) := by
  have := primeToLevel_coeff_flat_of_charZero (primeThreeLevel k) S
  refine tateCanonicalFormalRing_localization_eq_modularRing _ _ (four_le_primeThreeLevel k) ?_
  exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 37

#print axioms tateCanonicalFormalRing_localization_eq_modularRing_atThree
#print axioms tateCanonicalFormalRing_localization_eq_modularRing
#print axioms tateCanonicalFormalRing_localization_eq_modularRing_of_signComparison
#print axioms tateCanonicalFormalStructure_finite
#print axioms tateCanonicalFormalPuncture_modularIso
#print axioms tateCanonicalFormalPuncture_modularIso_of_signComparison

end
end NajmanSupersingular.YOneModel
