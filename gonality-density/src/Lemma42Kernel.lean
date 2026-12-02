import Lemma42KernelMultiplication
import Lemma42KernelTorsion
import DensityMordellLangSubgroup
import DensityCubeAbelianProjectivityAlgClosed
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint

/-! # Finite special kernel of an abelian homomorphism -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

private abbrev underlyingGroupHom {S : Scheme.{u}} {G H : CommGrp (Over S)}
    (f : G ⟶ H) : Grp.mk G.X ⟶ Grp.mk H.X :=
  Grp.ofHom f.hom.hom.hom

set_option backward.isDefEq.respectTransparency false in
private theorem isProper_kernel_hom_of_proper {S : Scheme.{u}} {G H : Grp (Over S)}
    (f : G ⟶ H) [IsProper G.X.hom] [IsSeparated H.X.hom] : IsProper (kernel f).X.hom := by
  have hη : IsClosedImmersion η[H.X].left :=
    η[H.X].left.isClosedImmersion_of_comp_eq_id (Over.w η[H.X])
  have hj : IsClosedImmersion (kernel.ι f).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (GroupScheme.isPullback_kernel_left f).flip hη
  rw [← Over.w (kernel.ι f).hom.hom]
  infer_instance

section AlgebraicallyClosed

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "S" => Spec (CommRingCat.of k)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
private theorem dim_eq_zero_of_mono_torsionMap {G H : CommGrp (Over S)} (f : G ⟶ H)
    (n : ℕ) (hn : IsUnit (n : k)) (hn' : 1 < n)
    [Mono (GroupScheme.torsionMap f (n : ℤ)).left]
    (B : AbelianVariety k) (v : B.toOver ⟶ G.X) [IsMonHom v] [Mono v.left]
    (hKill : v ≫ f.hom.hom.hom = 1) : B.dim = 0 := by
  let CB := CommGrp.mk B.toOver
  let j : CB ⟶ G := CommGrp.homMk v
  let b := GroupScheme.torsionMap j (n : ℤ)
  let c := GroupScheme.torsionMap f (n : ℤ)
  have hc : Mono c := (Over.forget S).mono_of_mono_map
    (inferInstanceAs (Mono (GroupScheme.torsionMap f (n : ℤ)).left))
  have hk : b ≫ c = 1 := by
    apply GroupScheme.torsion_hom_ext H
    change GroupScheme.torsionMap j (n : ℤ) ≫ GroupScheme.torsionMap f (n : ℤ) ≫
      GroupScheme.torsionι H (n : ℤ) = 1 ≫ GroupScheme.torsionι H (n : ℤ)
    rw [GroupScheme.torsionMap_ι, GroupScheme.torsionMap_ι_assoc]
    change GroupScheme.torsionι CB (n : ℤ) ≫ v ≫ f.hom.hom.hom = _
    rw [hKill, MonObj.comp_one, MonObj.one_comp]
  have hb : b = 1 := (cancel_mono c).mp (hk.trans (MonObj.one_comp c).symm)
  let a := GroupScheme.torsionι CB (n : ℤ)
  have haV : a ≫ v = 1 := by
    have hh := GroupScheme.torsionMap_ι j (n : ℤ)
    change b ≫ GroupScheme.torsionι G (n : ℤ) = a ≫ v at hh
    rwa [hb, MonObj.one_comp, eq_comm] at hh
  have hv : Mono v := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono v.left))
  have ha : a = 1 := (cancel_mono v).mp (haV.trans (MonObj.one_comp v).symm)
  have haMono : Mono a.left := Over.mono_left_of_mono a
  let p : Grp.mk B.toOver ⟶ Grp.mk B.toOver :=
    underlyingGroupHom ((n : End CB).asHom)
  have hap : a.left = (kernel p).X.hom ≫ η[B.toOver].left :=
    congrArg Over.Hom.left ha
  have haComp : Mono ((kernel p).X.hom ≫ η[B.toOver].left) := hap ▸ haMono
  have hK : Mono (kernel p).X.hom := mono_of_mono (kernel p).X.hom η[B.toOver].left
  have hp := mono_left_of_mono_kernel_hom p
  have hpow : p.hom.hom.left = ((𝟙 B.toOver) ^ n).left := by
    change ((n : End CB).asHom.hom.hom.hom).left = _
    rw [CommGrp.natCast_hom_hom_hom]
  let m := ((𝟙 B.toOver) ^ n).left
  have hm : Mono m := by
    change Mono ((𝟙 B.toOver) ^ n).left
    rw [← hpow]
    exact hp
  have hFinite : IsFinite m := finite_npow_abelianVariety B n hn
  have hSurj : Surjective m := surjective_npow_abelianVariety B n hn
  have hClosed : IsClosedImmersion m :=
    (IsClosedImmersion.iff_isProper_and_mono m).mpr ⟨inferInstance, hm⟩
  have hIso : IsIso m := isIso_of_isClosedImmersion_of_surjective m
  have hProj : B.toScheme.IsProjectiveOver k := isProjectiveOver_abelianVariety_of_isAlgClosed B
  let x := B.zeroPoint
  have : Nonempty (IrreducibleCloseds B.toScheme) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact le_antisymm (not_lt.mp fun hpos ↦
    not_isIso_npow_of_abelianVariety_dim_pos B hpos hn' hIso) Order.krullDim_nonneg

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
private theorem finite_underlying_kernel_of_mono_torsionMap {G H : CommGrp (Over S)}
    [IsProper G.X.hom] [IsSeparated H.X.hom] (f : G ⟶ H)
    (n : ℕ) (hn : IsUnit (n : k)) (hn' : 1 < n)
    [Mono (GroupScheme.torsionMap f (n : ℤ)).left] :
    Finite (kernel (underlyingGroupHom f)).X.left := by
  let g := underlyingGroupHom f
  let Q := kernel g
  let P := GroupScheme.reduced Q
  let e := GroupScheme.reducedOverι Q
  have hQ : IsProper Q.X.hom := isProper_kernel_hom_of_proper g
  have hP : IsProper P.X.hom := inferInstanceAs (IsProper (e.left ≫ Q.X.hom))
  have hSmooth : Smooth P.X.hom := inferInstance
  have hN : IsLocallyNoetherian P.X.left := LocallyOfFiniteType.isLocallyNoetherian P.X.hom
  have hC : CompactSpace P.X.left := QuasiCompact.compactSpace_of_compactSpace P.X.hom
  obtain ⟨B, h, hhMon, hhClosed, hhRange⟩ := exists_abelian_identity_component P.X
  let v : B.toOver ⟶ G.X := h ≫ e ≫ (kernel.ι g).hom.hom
  have hv : IsMonHom v := inferInstanceAs (IsMonHom (h ≫ e ≫ (kernel.ι g).hom.hom))
  have hva : Mono v.left := by
    let j := (kernel.ι g).hom.hom
    have hj : Mono j.left := Over.mono_left_of_mono _
    change Mono (h.left ≫ e.left ≫ j.left)
    infer_instance
  have hKill : v ≫ f.hom.hom.hom = 1 := by
    change (h ≫ e ≫ (kernel.ι g).hom.hom) ≫ g.hom.hom = 1
    rw [Category.assoc, Category.assoc, GroupScheme.kernel_ι_comp_hom, MonObj.comp_one,
      MonObj.comp_one]
  have hDim := dim_eq_zero_of_mono_torsionMap f n hn hn' B v hKill
  have hIso : IsIso B.toOver.hom := (AbelianVariety.isIso_toOver_hom_iff B).mpr hDim
  have hSub : Subsingleton B.toOver.left := B.toOver.hom.homeomorph.toEquiv.subsingleton
  have hdense : DenseRange (fun a : 𝟙_ (Over S) ⟶ P.X ↦ evaluateSection a) := by
    intro x
    apply closure_mono _ (P.X.hom.denseRange_rationalSections x)
    rintro y ⟨a, rfl⟩
    let a' : 𝟙_ (Over S) ⟶ P.X := Over.homMk a.val a.property
    exact ⟨a', congrArg a.val (Subsingleton.elim _ _)⟩
  have hd : Dense (Set.range (fun a : 𝟙_ (Over S) ⟶ P.X ↦ evaluateSection a)) := hdense
  have hSubcomp (x : P.X.left) : (connectedComponent x).Subsingleton := by
    obtain ⟨y, ⟨a, rfl⟩, ha⟩ := hd.exists_mem_open isOpen_connectedComponent
      ⟨x, mem_connectedComponent⟩
    rw [connectedComponent_eq ha, ← range_leftTranslation_comp_of_connectedComponent h hhRange a]
    exact Set.subsingleton_range _
  have hInjective : Function.Injective (ConnectedComponents.mk : P.X.left → _) := by
    intro x y heq
    have hy : y ∈ connectedComponent x := by
      rw [← ConnectedComponents.coe_opens_mk x]
      exact ConnectedComponents.mem_opens.mpr heq.symm
    exact (hSubcomp x) mem_connectedComponent hy
  have hFin : Finite P.X.left := Finite.of_injective _ hInjective
  exact Finite.of_surjective (fun x : P.X.left ↦ e.left x)
    (IsUniversalHomeomorphism.isHomeomorph e.left).surjective

end AlgebraicallyClosed

section Field

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
/-- A proper group-scheme homomorphism that is injective on some invertible-order
torsion of order greater than one has a finite scheme-theoretic kernel. -/
theorem isFinite_kernel_of_mono_torsionMap {G H : CommGrp (Over S)}
    [IsProper G.X.hom] [IsSeparated H.X.hom] (f : G ⟶ H)
    (n : ℕ) (hn : IsUnit (n : k)) (hn' : 1 < n)
    [Mono (GroupScheme.torsionMap f (n : ℤ)).left] :
    IsFinite (kernel (underlyingGroupHom f)).X.hom := by
  let L := AlgebraicClosure k
  let s := Spec.algebraMap k L
  let SL := Spec (CommRingCat.of L)
  let f' := (Over.pullback s).mapCommGrp.map f
  let g := underlyingGroupHom f
  let Q := kernel g
  let g' := underlyingGroupHom f'
  have hPr : IsProper Q.X.hom := isProper_kernel_hom_of_proper g
  have hGPr : IsProper ((Over.pullback s).mapCommGrp.obj G).X.hom :=
    inferInstanceAs (IsProper (pullback.snd G.X.hom s))
  have hHSep : IsSeparated ((Over.pullback s).mapCommGrp.obj H).X.hom :=
    inferInstanceAs (IsSeparated (pullback.snd H.X.hom s))
  have hMono : Mono (GroupScheme.torsionMap f' (n : ℤ)).left :=
    mono_torsionMap_baseChange f s n
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap k L)
  have hFinite : Finite (kernel g').X.left :=
    finite_underlying_kernel_of_mono_torsionMap f' n hnL hn'
  let e := GroupScheme.kernelBaseChangeSchemeIso s g
  have hFin : Finite ↥(pullback Q.X.hom s : Scheme.{u}) :=
    Finite.of_equiv ↥(kernel g').X.left e.hom.homeomorph.toEquiv.symm
  have hSurj : Function.Surjective (pullback.fst Q.X.hom s) := by
    intro x
    let y : SL := IsLocalRing.closedPoint L
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback x y
      (Subsingleton.elim (Q.X.hom x) (s y))
    exact ⟨z, hz⟩
  have hFiniteQ : Finite Q.X.left := Finite.of_surjective _ hSurj
  have hQuasi : LocallyQuasiFinite Q.X.hom :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end Field

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reduction of a generically monic homomorphism of smooth proper commutative
group schemes over a discrete valuation ring has finite scheme-theoretic kernel. -/
theorem isFinite_specialKernel_of_genericMono {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G H : Grp (Over (Spec (.of R)))} [IsCommMonObj G.X] [IsCommMonObj H.X]
    [IsProper G.X.hom] [IsProper H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
    (f : G ⟶ H) [Mono ((Over.pullback (Spec.algebraMap R K)).map f.hom.hom).left] :
    IsFinite (kernel ((Over.pullback
      (Spec.algebraMap R (IsLocalRing.ResidueField R))).mapGrp.map f)).X.hom := by
  let k := IsLocalRing.ResidueField R
  let s := Spec.algebraMap R k
  let generic := Spec.algebraMap R K
  let FC : CommGrp.mk G.X ⟶ CommGrp.mk H.X := CommGrp.homMk f.hom.hom
  have hF : Mono ((Over.pullback generic).map FC.hom.hom.hom).left :=
    inferInstanceAs (Mono ((Over.pullback generic).map f.hom.hom).left)
  obtain ⟨n, hn', hn⟩ : ∃ n : ℕ, 1 < n ∧ IsUnit (n : R) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (3 : R) with h | h
    · exact ⟨3, by decide, h⟩
    · refine ⟨2, by decide, ?_⟩
      have hh : 1 - (3 : R) = -(2 : R) := by ring
      rw [hh] at h
      simpa using h.neg
  have hMono : Mono (GroupScheme.torsionMap ((Over.pullback s).mapCommGrp.map FC) (n : ℤ)).left :=
    mono_torsionMap_baseChange_of_mono FC generic s n hn
  have hnK : IsUnit (n : k) := by simpa using hn.map (algebraMap R k)
  have hGPr : IsProper ((Over.pullback s).mapCommGrp.obj (CommGrp.mk G.X)).X.hom :=
    inferInstanceAs (IsProper (pullback.snd G.X.hom s))
  have hHSep : IsSeparated ((Over.pullback s).mapCommGrp.obj (CommGrp.mk H.X)).X.hom :=
    inferInstanceAs (IsSeparated (pullback.snd H.X.hom s))
  exact isFinite_kernel_of_mono_torsionMap ((Over.pullback s).mapCommGrp.map FC) n hnK hn'

#print axioms isFinite_kernel_of_mono_torsionMap
#print axioms isFinite_specialKernel_of_genericMono

end
end GonalityDensity
