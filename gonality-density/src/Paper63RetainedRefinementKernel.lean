import IgusaAuxiliaryCommonMark
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The finite étale change of full level is the quotient by the kernel of reduction. -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti Scheme IsLocalRing
open TauCeti.AlgebraicGeometry ModuliProblem
open IgusaTameAction IgusaPrincipalMass IgusaAuxiliaryModuli
open IgusaAuxiliaryCommon IgusaAuxiliaryTameOrbit
open scoped MatrixGroups

namespace Paper63RetainedRefinement

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)
    (h3N : 3 ≤ N) (h3M : 3 ≤ M)

local notation "forget" => forgetLevel hNM hN hM h3N h3M
local notation "Xₘ" => fullLevelScheme K M
local notation "Xₙ" => fullLevelScheme K N
local notation "D" => pullback forget forget

/-- Each geometric point at retained full level lifts to the higher full level. -/
theorem forgetLevel_lift {L : Type} [Field L] [IsAlgClosed L]
    (y : Spec (.of L) ⟶ Xₙ) :
    ∃ x : Spec (.of L) ⟶ Xₘ, x ≫ forget = y := by
  let s := y ≫ (fullLevelSchemeOver K N hN h3N).hom
  have hLN : (N : L) ≠ 0 := by
    simpa only [map_natCast] using (_root_.map_ne_zero (Spec.preimage s).hom).mpr hN
  have hLM : (M : L) ≠ 0 := by
    simpa only [map_natCast] using (_root_.map_ne_zero (Spec.preimage s).hom).mpr hM
  obtain ⟨E, β, hβ⟩ := classifyFullLevel_surjective_strictlyHenselian hN h3N s y rfl
  let T := EllObj.mk (Spec (.of L)) s E
  obtain ⟨φ, hφ⟩ := E.exists_isFiberwiseInjective hLM
  let α : (gamma (Spec (.of K)) M).obj (op T) :=
    (gammaNaiveToGamma (Spec (.of K)) M).app _ ((naiveLevelEquiv T).symm ⟨φ, hφ⟩)
  let r := restrictLevel hNM hN hM
  obtain ⟨g, hg⟩ := exists_changeMark hLN s E (r.app (op T) α) β
  obtain ⟨a, ha⟩ := reduceGL_surjective hNM g
  refine ⟨classifyFullLevel (changeMark a α), ?_⟩
  rw [classify_forgetLevel, restrictLevel_changeMark, ha]
  exact (congrArg classifyFullLevel hg).trans hβ

/-- Forgetting full level is surjective, including over a field with several fine components. -/
theorem forgetLevel_surjective : Surjective forget := by
  constructor
  intro y
  let L := AlgebraicClosure (Scheme.residueField Xₙ y)
  let a := Spec.map (CommRingCat.ofHom (algebraMap (Scheme.residueField Xₙ y) L)) ≫
    Scheme.fromSpecResidueField Xₙ y
  obtain ⟨x, hx⟩ := forgetLevel_lift hNM hN hM h3N h3M a
  refine ⟨x (closedPoint L), ?_⟩
  rw [← Scheme.Hom.comp_apply, hx, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _

private def graph (g : (reduceGL hNM).ker) : Xₘ ⟶ D :=
  pullback.lift (𝟙 Xₘ) (schemeIso hM h3M g.val).hom (by
    rw [Category.id_comp, forgetLevel_equivariant, MonoidHom.mem_ker.mp g.property,
      schemeIso_one, Category.comp_id])

private theorem graph_open (g : (reduceGL hNM).ker) :
    IsOpenImmersion (graph hNM hN hM h3N h3M g) := by
  let j := graph hNM hN hM h3N h3M g
  let π := pullback.fst forget forget
  have : Etale forget := (finiteEtale_forgetLevel hNM hN hM h3N h3M).2
  have : Etale π := inferInstanceAs (Etale (pullback.fst forget forget))
  have hj : j ≫ π = 𝟙 Xₘ := pullback.lift_fst _ _ _
  have : Etale (j ≫ π) := hj.symm ▸ inferInstanceAs (Etale (𝟙 Xₘ))
  have : Etale j := Etale.of_comp j π
  have : Mono (j ≫ π) := hj.symm ▸ inferInstanceAs (Mono (𝟙 Xₘ))
  have : Mono j := mono_of_mono j π
  exact IsOpenImmersion.of_flat_of_mono j

private theorem graph_covers (d : (D : Scheme)) :
    ∃ (g : (reduceGL hNM).ker) (x : Xₘ), graph hNM hN hM h3N h3M g x = d := by
  let L := AlgebraicClosure (Scheme.residueField D d)
  let z := Spec.map (CommRingCat.ofHom (algebraMap (Scheme.residueField D d) L)) ≫
    Scheme.fromSpecResidueField D d
  let x := z ≫ pullback.fst forget forget
  let y := z ≫ pullback.snd forget forget
  have h : x ≫ forget = y ≫ forget := by
    simp only [x, y, Category.assoc, pullback.condition]
  obtain ⟨g, hg, hy⟩ := exists_gl_of_forgetLevel_eq hNM hN hM h3N h3M x y h
  let a : (reduceGL hNM).ker := ⟨g, MonoidHom.mem_ker.mpr hg⟩
  have hz : x ≫ graph hNM hN hM h3N h3M a = z := by
    apply pullback.hom_ext
    · simp [graph, x]
    · simpa only [Category.assoc, graph, pullback.lift_snd] using hy.symm
  refine ⟨a, x (closedPoint L), ?_⟩
  rw [← Scheme.Hom.comp_apply, hz, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _

/-- Every morphism invariant under the reduction kernel descends to the retained fine level. -/
theorem exists_forgetLevel_desc {Z : Scheme} (b : Xₘ ⟶ Z)
    (hb : ∀ g : (reduceGL hNM).ker, (schemeIso hM h3M g.val).hom ≫ b = b) :
    ∃! c : Xₙ ⟶ Z, forget ≫ c = b := by
  have : Etale forget := (finiteEtale_forgetLevel hNM hN hM h3N h3M).2
  have : Surjective forget := forgetLevel_surjective hNM hN hM h3N h3M
  have : IsRegularEpi forget := isRegularEpi_of_flat_of_surjective_of_isAffine forget
  let C : Scheme.OpenCover D := {
    I₀ := (reduceGL hNM).ker
    X := fun _ ↦ Xₘ
    f := graph hNM hN hM h3N h3M
    mem₀ := by
      rw [presieve₀_mem_precoverage_iff]
      exact ⟨fun d ↦ by
        obtain ⟨g, x, hx⟩ := graph_covers hNM hN hM h3N h3M d
        exact ⟨g, x, hx⟩, graph_open hNM hN hM h3N h3M⟩ }
  have he : pullback.fst forget forget ≫ b = pullback.snd forget forget ≫ b := by
    apply C.hom_ext
    intro g
    change graph hNM hN hM h3N h3M g ≫ _ = graph hNM hN hM h3N h3M g ≫ _
    simp only [graph, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp, hb]
  obtain ⟨c, hc⟩ := IsRegularEpi.exists_of_isKernelPair forget (IsKernelPair.of_hasPullback forget) b he
  exact ⟨c, hc, fun c' hc' ↦ (cancel_epi forget).mp (hc'.trans hc.symm)⟩

#print axioms forgetLevel_lift
#print axioms exists_forgetLevel_desc

end
end Paper63RetainedRefinement
