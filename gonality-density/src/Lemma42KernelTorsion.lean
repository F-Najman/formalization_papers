import DensityMordellLangAbelianPower
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-! # Specialization of injectivity on invertible-order torsion -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism of group schemes is a monomorphism if its kernel is a
monomorphism over the base. -/
theorem mono_left_of_mono_kernel_hom {S : Scheme.{u}} {G H : Grp (Over S)}
    (f : G ⟶ H) [Mono (kernel f).X.hom] : Mono f.hom.hom.left := by
  constructor
  intro Z a b hab
  let T := Over.mk (a ≫ G.X.hom)
  let a' : T ⟶ G.X := Over.homMk a rfl
  have hbase : b ≫ G.X.hom = a ≫ G.X.hom := by
    rw [← Over.w f.hom.hom, ← Category.assoc, ← Category.assoc, hab]
  let b' : T ⟶ G.X := Over.homMk b hbase
  have heq : a' ≫ f.hom.hom = b' ≫ f.hom.hom := Over.OverMorphism.ext hab
  have hkill : (a' / b') ≫ f.hom.hom = 1 := by rw [GrpObj.div_comp, heq, div_self']
  let q := GroupScheme.kernelLift (a' / b') hkill
  have hq : q = 1 := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (kernel f).X.hom).mp
    exact (Over.w q).trans (Over.w (1 : T ⟶ (kernel f).X)).symm
  have hh := GroupScheme.kernelLift_ι (a' / b') hkill
  change q ≫ (kernel.ι f).hom.hom = a' / b' at hh
  rw [hq, MonObj.one_comp] at hh
  exact congrArg Over.Hom.left (div_eq_one.mp hh.symm)

section LocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

local notation "S" => Spec (CommRingCat.of R)

set_option backward.isDefEq.respectTransparency false in
private theorem finite_etale_torsion (G : CommGrp (Over S))
    [IsProper G.X.hom] [Smooth G.X.hom] (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite (GroupScheme.torsion G (n : ℤ)).X.hom ∧
      Etale (GroupScheme.torsion G (n : ℤ)).X.hom := by
  have hOver : IsPullback (GroupScheme.torsionι G (n : ℤ)) (toUnit _)
      ((𝟙 G.X) ^ n) η[G.X] := by
    simpa only [zpow_natCast] using GroupScheme.isPullback_torsionι G (n : ℤ)
  have h : IsPullback (GroupScheme.torsionι G (n : ℤ)).left
      (GroupScheme.torsion G (n : ℤ)).X.hom ((𝟙 G.X) ^ n).left η[G.X].left :=
    hOver.map (Over.forget S)
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) h
    (finite_npow_groupScheme_localBase G.X n hn),
    MorphismProperty.of_isPullback (P := @Etale) h
    (etale_npow_groupScheme_localBase G.X n hn)⟩


end LocalRing

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_hom_of_isIso_pullback_of_etale {S T : Scheme.{u}} [PreconnectedSpace S]
    [Nonempty T] (s : T ⟶ S) (P : Over S) [IsFinite P.hom] [Etale P.hom]
    [IsIso ((Over.pullback s).obj P).hom] : IsIso P.hom := by
  let x : T := Classical.choice inferInstance
  have hIso : IsIso (pullback.snd P.hom s) :=
    inferInstanceAs (IsIso ((Over.pullback s).obj P).hom)
  have hx : P.hom.finrank (s x) = 1 := by
    rw [← Scheme.Hom.finrank_pullback_snd, Scheme.Hom.finrank_eq_one_of_isIso, Pi.one_apply]
  refine (Scheme.Hom.isIso_iff_finrank_eq P.hom).mpr (funext fun y ↦ ?_)
  rw [Pi.one_apply, P.hom.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (s x), hx]

set_option backward.isDefEq.respectTransparency false in
/-- Monicity of an invertible-order torsion map is preserved by base change. -/
theorem mono_torsionMap_baseChange {S T : Scheme.{u}} {G H : CommGrp (Over S)}
    (f : G ⟶ H) (s : T ⟶ S) (n : ℕ)
    [Mono (GroupScheme.torsionMap f (n : ℤ)).left] :
    Mono (GroupScheme.torsionMap ((Over.pullback s).mapCommGrp.map f) (n : ℤ)).left := by
  let g := GroupScheme.torsionMap f (n : ℤ)
  have hMono : Mono g.left := inferInstanceAs (Mono (GroupScheme.torsionMap f (n : ℤ)).left)
  have hMonOver : Mono g := (Over.forget S).mono_of_mono_map hMono
  have hMonU : Mono ((Over.pullback s).map g).left := Over.mono_left_of_mono _
  let eG := GroupScheme.torsionBaseChangeIso G s (n : ℤ)
  let eH := GroupScheme.torsionBaseChangeIso H s (n : ℤ)
  have heG : IsIso eG.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget (Over T) ⋙ Over.forget T).map eG.hom))
  have heH : IsIso eH.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget (Over T) ⋙ Over.forget T).map eH.hom))
  have he := congrArg Over.Hom.left
    (GroupScheme.torsionBaseChangeIso_hom_hom_hom_comp_torsionMap f s (n : ℤ))
  change eG.hom.hom.hom.left ≫ (GroupScheme.torsionMap ((Over.pullback s).mapCommGrp.map f) _).left =
    ((Over.pullback s).map g).left ≫ eH.hom.hom.hom.left at he
  have hComp : Mono
      (eG.hom.hom.hom.left ≫ (GroupScheme.torsionMap ((Over.pullback s).mapCommGrp.map f) _).left) :=
    he.symm ▸ inferInstance
  let h := (GroupScheme.torsionMap ((Over.pullback s).mapCommGrp.map f) (n : ℤ)).left
  have hh : Mono (inv eG.hom.hom.hom.left ≫ (eG.hom.hom.hom.left ≫ h)) := inferInstance
  simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using hh


set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- When a homomorphism of proper smooth commutative groups over a local domain
is monic on one nonempty base change, its restriction to invertible-order
torsion is monic after every base change. -/
theorem mono_torsionMap_baseChange_of_mono {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    {G H : CommGrp (Over (Spec (.of R)))} [IsProper G.X.hom] [Smooth G.X.hom]
    [IsProper H.X.hom] [Smooth H.X.hom]
    (f : G ⟶ H) {T U : Scheme.{u}} [Nonempty T] (s : T ⟶ Spec (.of R))
    (t : U ⟶ Spec (.of R)) [Mono ((Over.pullback s).map f.hom.hom.hom).left]
    (n : ℕ) (hn : IsUnit (n : R)) :
    Mono (GroupScheme.torsionMap ((Over.pullback t).mapCommGrp.map f) (n : ℤ)).left := by
  let g := GroupScheme.torsionMap f (n : ℤ)
  let g' : GroupScheme.torsion G (n : ℤ) ⟶ GroupScheme.torsion H (n : ℤ) := Grp.ofHom g
  obtain ⟨hGF, hGE⟩ := finite_etale_torsion G n hn
  obtain ⟨hHF, hHE⟩ := finite_etale_torsion H n hn
  have hCompF : IsFinite (g.left ≫ (GroupScheme.torsion H (n : ℤ)).X.hom) := (Over.w g).symm ▸ hGF
  have hCompE : Etale (g.left ≫ (GroupScheme.torsion H (n : ℤ)).X.hom) := (Over.w g).symm ▸ hGE
  have hF : IsFinite g'.hom.hom.left :=
    IsFinite.of_comp g.left (GroupScheme.torsion H (n : ℤ)).X.hom
  have hE : Etale g'.hom.hom.left :=
    Etale.of_comp g.left (GroupScheme.torsion H (n : ℤ)).X.hom
  let gs := (Over.pullback s).mapGrp.map g'
  have hgMon : Mono gs.hom.hom.left := by
    have hw := congrArg (fun z ↦ ((Over.pullback s).map z).left) (GroupScheme.torsionMap_ι f (n : ℤ))
    simp only [Functor.map_comp, Over.comp_left] at hw
    change gs.hom.hom.left ≫ ((Over.pullback s).map (GroupScheme.torsionι H (n : ℤ))).left =
      ((Over.pullback s).map (GroupScheme.torsionι G (n : ℤ))).left ≫
        ((Over.pullback s).map f.hom.hom.hom).left at hw
    have hι : Mono (GroupScheme.torsionι G (n : ℤ)) := inferInstance
    have hι' : Mono ((Over.pullback s).map (GroupScheme.torsionι G (n : ℤ))).left :=
      Over.mono_left_of_mono _
    have : Mono (gs.hom.hom.left ≫ ((Over.pullback s).map (GroupScheme.torsionι H (n : ℤ))).left) :=
      hw.symm ▸ inferInstance
    exact mono_of_mono gs.hom.hom.left
      ((Over.pullback s).map (GroupScheme.torsionι H (n : ℤ))).left
  have hgs : Mono gs := (Grp.forget (Over T) ⋙ Over.forget T).mono_of_mono_map hgMon
  have hPullIso : IsIso ((Over.pullback s).obj (kernel g').X).hom := by
    let e := GroupScheme.kernelBaseChangeIso s g' ≪≫ kernel.ofMono gs ≪≫
      (isZero_zero _).iso (Grp.isZero_trivial (Over T))
    have hi : IsIso e.hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Grp.forget (Over T) ⋙ Over.forget T).map e.hom))
    let a : (Over.pullback s).obj (kernel g').X ⟶ (Grp.trivial (Over T)).X := e.hom.hom.hom
    have ha : IsIso a.left := hi
    have hw := Over.w a
    change a.left ≫ 𝟙 (Grp.trivial (Over T)).X.left =
      ((Over.pullback s).obj (kernel g').X).hom at hw
    rw [Category.comp_id] at hw
    exact hw ▸ ha
  have hKE : Etale (kernel g').X.hom :=
    MorphismProperty.of_isPullback (P := @Etale) (GroupScheme.isPullback_kernel_left g') hE
  have hKF : IsFinite (kernel g').X.hom := inferInstance
  have hIso : IsIso (kernel g').X.hom :=
    isIso_hom_of_isIso_pullback_of_etale s (kernel g').X
  have hMono : Mono g.left := mono_left_of_mono_kernel_hom g'
  exact mono_torsionMap_baseChange f t n

#print axioms mono_left_of_mono_kernel_hom
#print axioms mono_torsionMap_baseChange_of_mono

end
end GonalityDensity
