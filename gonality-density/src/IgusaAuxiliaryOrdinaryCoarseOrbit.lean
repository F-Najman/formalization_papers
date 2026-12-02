import IgusaAuxiliaryOrdinaryCoarseGenerators
import IgusaAuxiliaryModuliSmall

/-! # The small tame level moduli problem with an ordinary Igusa generator -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaTameAction IgusaPrincipalMass IgusaAuxiliaryModuli
open IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction
open IgusaGonality IsLocalRing MonoidalCategory MonObj
open scoped MatrixGroups

namespace IgusaAuxiliaryOrdinary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

private abbrev KSpec (K : Type) [Field K] := Spec (.of K)

local notation "S" => KSpec K
local notation "hS" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of K)

private abbrev fieldCurve (E : EllipticCurveGeom S) : EllObj S := EllObj.mk S (𝟙 _) E

variable (n : ℕ) {E F : EllipticCurveGeom (Spec (.of K))}
    (hE : IsGeometricallyOrdinary E p) (hF : IsGeometricallyOrdinary F p)

local notation "D" => primitiveSectionProblem p hS n

private def fieldSectionsEquiv (E : EllipticCurveGeom S) :
    PrimitiveSection p hS n (fieldCurve E) ≃ (Over.mk (𝟙 S) ⟶ residualOver E p hS n) where
  toFun s := Over.homMk s.1 s.2
  invFun x := ⟨x.left, Over.w x⟩
  left_inv _ := rfl
  right_inv _ := Over.OverMorphism.ext rfl

/-- On an ordinary elliptic curve over an algebraically closed field, decoration by the
primitive divisor is equivalent to choosing a generator of the iterated Verschiebung kernel. -/
def ordinaryDecorationEquiv (E : EllipticCurveGeom S) (hE : IsGeometricallyOrdinary E p) :
    (D).obj (op (fieldCurve E)) ≃ FullGenerator E p hS n :=
  Equiv.ulift.trans ((fieldSectionsEquiv n E).trans (ordinaryPrimitiveEquiv E p hS hE n))

private abbrev generatorDecoration (hE : IsGeometricallyOrdinary E p) (g : FullGenerator E p hS n) : (D).obj (op (fieldCurve E)) :=
  (ordinaryDecorationEquiv n E hE).symm g

/-- View the generator as an actual point of the Frobenius twist. -/
abbrev generatorPoint (g : FullGenerator E p hS n) :
    S ⟶ (twist E p hS (n + 1)).carrier :=
  (g.1 ≫ (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom).left

/-- The arrow induced by an elliptic family comparison on the containing Frobenius twist. -/
def generatorTwistMap (f : fieldCurve E ⟶ fieldCurve F) :
    (twist E p hS (n + 1)).carrier ⟶ (twist F p hS (n + 1)).carrier :=
  let P : FamilyPullback E F f.base := ⟨f.total, f.isPullback, f.zero_total⟩
  (P.tower p hS (n + 1)).proj

private theorem generatorDecoration_subschemeι (g : FullGenerator E p hS n) :
    ((generatorDecoration n hE g).down).1 ≫ (primitiveIdeal E p hS n).subschemeι =
      generatorPoint n g := by
  let s := (generatorDecoration n hE g).down
  have H := ordinaryPrimitiveEquiv_value E p hS hE n ((fieldSectionsEquiv n E) s)
  have he : ordinaryPrimitiveEquiv E p hS hE n ((fieldSectionsEquiv n E) s) = g :=
    (ordinaryDecorationEquiv n E hE).apply_symm_apply g
  rw [he] at H
  have H' := congrArg (fun x ↦
    (x ≫ (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom).left) H
  change _ = (s.1 ≫ toKernel E p hS n) ≫ (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom.left at H'
  rw [Category.assoc, toKernel_comp_inclusion] at H'
  exact H'.symm

/-- Preservation of the decoration means that the same elliptic comparison transports
the chosen full-order point of the Frobenius twist. -/
theorem generatorDecoration_map_iff (f : fieldCurve E ⟶ fieldCurve F)
    (g : FullGenerator E p hS n) (g' : FullGenerator F p hS n) :
    (D).map f.op (generatorDecoration n hF g') = generatorDecoration n hE g ↔
      generatorPoint n g ≫ generatorTwistMap n f = f.base ≫ generatorPoint n g' := by
  let s := (generatorDecoration n hE g).down
  let t := (generatorDecoration n hF g').down
  let P : FamilyPullback E F f.base := ⟨f.total, f.isPullback, f.zero_total⟩
  let H := familyPrimitiveMap_isPullback p hS n f
  let j := (primitiveIdeal F p hS n).subschemeι
  have hι : familyPrimitiveMap p hS n f ≫ j =
      (primitiveIdeal E p hS n).subschemeι ≫ generatorTwistMap n f :=
    primitiveProjection_ι P p hS n
  have hcalc :
      (s.1 ≫ familyPrimitiveMap p hS n f) ≫ j = generatorPoint n g ≫ generatorTwistMap n f := by
    rw [Category.assoc, hι, ← Category.assoc, generatorDecoration_subschemeι n hE g]
  have hcalc' : (f.base ≫ t.1) ≫ j = f.base ≫ generatorPoint n g' := by
    rw [Category.assoc, generatorDecoration_subschemeι n hF g']
  change ULift.up (pullbackPrimitiveSection p hS n f t) = ULift.up s ↔ _
  rw [ULift.up.injEq, ← hcalc, ← hcalc']
  constructor
  · intro h
    rw [← h, pullbackPrimitiveSection_fac]
  · intro h
    apply Subtype.ext
    apply H.hom_ext
    · exact (pullbackPrimitiveSection_fac p hS n f t).trans ((cancel_mono j).mp h).symm
    · exact (pullbackPrimitiveSection p hS n f t).2.trans s.2.symm

section SmallLevel

variable {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0) (h4M : 4 ≤ M)
    (x : fullLevelScheme K M)

local notation "R" => restrictLevel hNM hN hM

include hE h4M in
/-- Every independently described ordinary low-level elliptic curve with an Igusa generator
can be lifted to a fine tame marking on the specified component, keeping its generator. -/
theorem ordinary_small_level_lift_in_component (hsmall : N = 1 ∨ N = 2)
    (β : (gamma S N).obj (op (fieldCurve E))) (g : FullGenerator E p hS n) :
    ∃ (α : (gamma S M).obj (op (fieldCurve E))) (δ : (D).obj (op (fieldCurve E))),
      (R).app _ α = β ∧ classifyFullLevel α (closedPoint K) ∈ connectedComponent x ∧
        ordinaryDecorationEquiv n E hE δ = g := by
  obtain ⟨α, ha, hc⟩ := small_level_lift_in_component (p := p) hNM hN hM h4M hsmall x E β
  exact ⟨α, generatorDecoration n hE g, ha, hc, (ordinaryDecorationEquiv n E hE).apply_symm_apply g⟩

include hE hF h4M in
/-- At small tame level the orbits of the fine markings under the tame congruence kernel
are precisely the isomorphism classes of the actual retained low marking and Igusa generator.
The kernel element has unit coordinate one, so the generator is carried only by the elliptic
isomorphism. -/
theorem ordinary_low_iso_iff_orbit
    (α : (gamma S M).obj (op (fieldCurve E))) (β : (gamma S M).obj (op (fieldCurve F)))
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent x)
    (hβ : classifyFullLevel β (closedPoint K) ∈ connectedComponent x)
    (g : FullGenerator E p hS n) (g' : FullGenerator F p hS n) :
    (∃ f : fieldCurve E ≅ fieldCurve F, f.hom.base = 𝟙 _ ∧
      generatorPoint n g ≫ generatorTwistMap n f.hom = generatorPoint n g' ∧
      (gamma S N).map f.hom.op ((R).app _ β) = (R).app _ α) ↔
    (∃ (k : (tameReduction p (n+1) hNM).ker) (f : fieldCurve E ≅ fieldCurve F),
      f.hom.base = 𝟙 _ ∧
      generatorPoint n g ≫ generatorTwistMap n f.hom = generatorPoint n g' ∧
      (gamma S M).map f.hom.op β = changeMark (Matrix.SpecialLinearGroup.toGL k.1.2) α) := by
  have H := low_iso_iff_decorated_orbit (p := p) hNM hN hM h4M x α β hα hβ
    D (generatorDecoration n hE g) (generatorDecoration n hF g')
  constructor
  · rintro ⟨f, hf, hgen, hmark⟩
    have hg := (generatorDecoration_map_iff n hE hF f.hom g g').mpr (by simpa only
      [hf, Category.id_comp] using hgen)
    obtain ⟨k, f', hk, hf', hg', hm⟩ := H.mp ⟨f.hom,hf,hg,hmark⟩
    have : IsIso f' := (EllObj.isIso_iff_isIso_base _ f').mpr (by rw [hf']; infer_instance)
    have hker : tameReduction p (n+1) hNM (1,k) = 1 := Prod.ext rfl hk
    refine ⟨⟨(1,k),hker⟩,asIso f',hf',?_,hm⟩
    have hg'' := (generatorDecoration_map_iff n hE hF f' g g').mp hg'
    simpa only [asIso_hom, hf', Category.id_comp] using hg''
  · rintro ⟨k, f, hf, hgen, hmark⟩
    have hg := (generatorDecoration_map_iff n hE hF f.hom g g').mpr (by simpa only
      [hf, Category.id_comp] using hgen)
    have hk : Matrix.SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) k.1.2 = 1 :=
      congrArg Prod.snd (MonoidHom.mem_ker.mp k.property)
    obtain ⟨f', hf', hg', hm⟩ := H.mpr ⟨k.1.2,f.hom,hk,hf,hg,hmark⟩
    have : IsIso f' := (EllObj.isIso_iff_isIso_base _ f').mpr (by rw [hf']; infer_instance)
    refine ⟨asIso f',hf',?_,hm⟩
    have hg'' := (generatorDecoration_map_iff n hE hF f' g g').mp hg'
    simpa only [asIso_hom, hf', Category.id_comp] using hg''

end SmallLevel

#print axioms ordinaryDecorationEquiv
#print axioms generatorDecoration_map_iff
#print axioms ordinary_small_level_lift_in_component
#print axioms ordinary_low_iso_iff_orbit

end
end IgusaAuxiliaryOrdinary
