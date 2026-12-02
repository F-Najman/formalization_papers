import IgusaFourSpecializationPoints
import IgusaFourDivision
import IgusaTameActionPairing
import IgusaPrincipalMassPairingInvariant

/-! # The change-of-basis orbit of the conic component -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaPrincipalMass IgusaMarkedTower
open IgusaTameAction NajmanSupersingular
open scoped MatrixGroups

namespace IgusaLevelFour

noncomputable section

attribute [local instance] Classical.decEq

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

omit [IsAlgClosed K] in
private theorem four_ne_zero_orbit : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

private abbrev FullMarking (W : WeierstrassCurve K) [W.IsElliptic] :=
  (ModuliProblem.gamma (Spec (.of K)) 4).obj (op (weierstrassEllObj W))

/-- The basis-change action is transitive on full markings of any fixed elliptic equation. -/
theorem exists_changeMark_eq {W : WeierstrassCurve K} [W.IsElliptic]
    (α β : FullMarking K W) : ∃ g : GL (Fin 2) (ZMod 4), changeMark g β = α := by
  let e := fullLevelEquivBasis W 4 (four_ne_zero_orbit K)
  obtain ⟨g, hg⟩ := (basisMatrixEquiv (e β)).surjective (e α)
  exact ⟨g, e.injective ((basis_changeMark W (four_ne_zero_orbit K) g β).trans hg)⟩

/-- Every elliptic equation with a full level-four marking has a marking on the conic chart.
The new marking is on the original equation and is in the orbit of the given marking. -/
theorem exists_conicMarking_changeMark {W : WeierstrassCurve K} [W.IsElliptic]
    (α : FullMarking K W) :
    ∃ (t : SmoothConicParameter K) (β : FullMarking K W) (g : GL (Fin 2) (ZMod 4)),
      classifyFullLevel β = conicOpenPoint K t ≫ conicOpenClassifyingMap K ∧
      changeMark g β = α := by
  obtain ⟨l, hl₀, hl₁, _, _, hj⟩ := IgusaFourDivision.exists_parameter_squares_j_of_fullLevel
    (NeZero.ne (2 : K)) (𝟙 (Spec (.of K))) α
  let V := scaledLegendre 1 l
  let : V.IsElliptic := (isElliptic_scaledLegendre_iff_ne_zero 1 l (NeZero.ne (2 : K))).mpr
    ⟨one_ne_zero, hl₀, hl₁⟩
  obtain ⟨t, δ, _, hδ⟩ := exists_conicOpenSpecialMark_of_smooth K l
  have hWV : W.j = V.j := hj.trans (scaledLegendre_j 1 l).symm
  obtain ⟨f, hf⟩ := exists_modelHom_of_j_eq (W₁ := W) (W₂ := V) hWV
  let δ' : FullMarking K V := δ
  let β : FullMarking K W := (ModuliProblem.gamma (Spec (.of K)) 4).map f.op δ'
  obtain ⟨g, hg⟩ := exists_changeMark_eq K α β
  refine ⟨t, β, g, (classifyFullLevel_map (N := 4) f δ').trans ?_, hg⟩
  exact (congrArg (fun b : Spec (.of K) ⟶ Spec (.of K) ↦
    b ≫ (classifyFullLevel δ' : Spec (.of K) ⟶ fullLevelScheme K 4)) hf).trans
    ((Category.id_comp _).trans hδ)

/-- The scheme point of a marking of an elliptic Weierstrass equation over K. -/
def fullMarkingCenter {W : WeierstrassCurve K} [W.IsElliptic]
    (α : FullMarking K W) : fullLevelScheme K 4 :=
  (classifyFullLevel α : Spec (.of K) ⟶ fullLevelScheme K 4) (closedPoint K)

/-- The full moduli point of any marked smooth Weierstrass equation is a tame translate
of a point on the fixed conic component. -/
theorem exists_conicChart_orbit_of_marking {W : WeierstrassCurve K} [W.IsElliptic]
    (α : FullMarking K W) :
    ∃ (y : fullLevelScheme K 4) (g : GL (Fin 2) (ZMod 4)),
      y ∈ connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))) ∧
      (schemeIso (K := K) (N := 4) (four_ne_zero_orbit K) (by decide) g).hom y = fullMarkingCenter K (W := W) α := by
  obtain ⟨t, β, g, hβ, hg⟩ := exists_conicMarking_changeMark K α
  have hc : fullMarkingCenter K (W := W) β =
      conicOpenClassifyingMap K (conicOpenPoint K t (closedPoint K)) :=
    congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K 4 ↦ m (closedPoint K)) hβ
  refine ⟨fullMarkingCenter K (W := W) β, g, ?_, ?_⟩
  · rw [hc]
    exact conicOpenClassifyingMap_mem_component K _
  · have hmap := (congrArg (fun γ : FullMarking K W ↦ classifyFullLevel γ) hg).symm.trans
      (classify_changeMark (K := K) (N := 4) (four_ne_zero_orbit K) (by decide) g β)
    exact (congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K 4 ↦ m (closedPoint K)) hmap).symm

/-- Any marked supersingular tower is a tame translate of a marked tower on the
chosen conic component. The two towers use the same supersingular equation. -/
theorem exists_conicMark_orbit {p : ℕ} [Fact p.Prime] [CharP K p] (T : Mark K p 4) :
    ∃ (T' : Mark K p 4) (g : GL (Fin 2) (ZMod 4)),
      T'.point ∈ connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))) ∧
      (schemeIso T.tame T.fine g).hom T'.point = T.point := by
  obtain ⟨t, β, g, hβ, hg⟩ := exists_conicMarking_changeMark K T.marking
  let T' : Mark K p 4 := ⟨T.tame, T.fine, ⟨T.model, β⟩⟩
  refine ⟨T', g, ?_, ?_⟩
  · have hpt : T'.point = conicOpenClassifyingMap K (conicOpenPoint K t (closedPoint K)) :=
      congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K 4 ↦ m (closedPoint K)) hβ
    rw [hpt]
    exact conicOpenClassifyingMap_mem_component K _
  · have hmap := (congrArg (fun γ : MarkingOf 4 T.model ↦ classifyFullLevel γ) hg).symm.trans
      (classify_changeMark T.tame T.fine g β)
    exact (congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K 4 ↦ m (closedPoint K)) hmap).symm

#print axioms exists_changeMark_eq
#print axioms exists_conicMarking_changeMark
#print axioms exists_conicChart_orbit_of_marking
#print axioms exists_conicMark_orbit

end

end IgusaLevelFour
