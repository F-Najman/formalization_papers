import IgusaArithmeticOrdinary
import IgusaArithmeticQuotient
import IgusaAuxiliaryOrdinaryCoarseSections
import IgusaPrimitiveDivisor
import IgusaGenericOrientation

/-! # Fine modular points over a separable extension from arithmetic markings -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaAllTame IgusaAuxiliaryCurve IgusaAuxiliaryOrdinary IgusaFullLevelUniversal
open IgusaPrincipalMass IgusaMarkedTower IgusaOrdinaryScheme
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaTameAction IgusaTameComponents NajmanSupersingular
open IgusaTameCuspInertia IgusaAuxiliaryModuli
open scoped Classical WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
variable {p M : ℕ} [Fact p.Prime] [CharP k p] [NeZero M]
variable (E : WeierstrassCurve F) [E.IsElliptic]

private abbrev S := Spec (CommRingCat.of k)
private abbrev U := Spec (CommRingCat.of L)
private abbrev base := Spec.map (CommRingCat.ofHom (algebraMap k L))
private abbrev fieldBase : Spec (CommRingCat.of F) ⟶ S (k := k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k F))
private abbrev X : EllObj (S (k := k)) :=
  extensionModel (L := L) E (fieldBase (k := k))

variable (T : Mark k p M)

private abbrev MarkAt := (ModuliProblem.gamma (S (k := k)) M).obj (op (X (k := k) (L := L) E))

/-- The arithmetic full marking contained in the prescribed closed-and-open
component determines a point of that component over the extension field. -/
def arithmeticTamePoint (α : MarkAt (k := k) (L := L) (M := M) E)
    (hα : classifyFullLevel α (closedPoint L) ∈ connectedComponent T.point) :
    U (L := L) ⟶ T.base :=
  IsOpenImmersion.lift T.inclusion (classifyFullLevel α) (by
    rintro z ⟨y, rfl⟩
    rw [Subsingleton.elim y (closedPoint L)]
    have hy := hα
    rw [← componentOpen_coe k M T.tame T.fine T.point] at hy
    exact ⟨⟨_, hy⟩, rfl⟩)

omit [IsAlgClosed k] [IsSepClosed L] [IsScalarTower k F L] [Fact p.Prime] [CharP k p] in
@[reassoc] theorem arithmeticTamePoint_inclusion
    (α : MarkAt (k := k) (L := L) (M := M) E)
    (hα : classifyFullLevel α (closedPoint L) ∈ connectedComponent T.point) :
    arithmeticTamePoint E T α hα ≫ T.inclusion = classifyFullLevel α :=
  IsOpenImmersion.lift_fac _ _ _

/-- The associated cartesian arrow realizes the specified arithmetic curve
as the elliptic fibre of the fine modular point. -/
def arithmeticClassifyingFamily (α : MarkAt (k := k) (L := L) (M := M) E)
    (hα : classifyFullLevel α (closedPoint L) ∈ connectedComponent T.point) :
    X (k := k) (L := L) E ⟶ markedFamily T :=
  let j := (universalFamily k M T.tame T.fine).baseChangeFunctorHom (Over.mk T.inclusion)
  let f := (existsUnique_universalFamily k M T.tame T.fine α).exists.choose
  EllObj.Hom.lift j f (arithmeticTamePoint E T α hα)
    ((arithmeticTamePoint_inclusion E T α hα).trans
      (existsUnique_universalFamily k M T.tame T.fine α).exists.choose_spec.1.symm)

omit [IsAlgClosed k] [IsSepClosed L] [Fact p.Prime] [CharP k p] in
/-- The arithmetic tame point is a point over the constant field. -/
theorem arithmeticTamePoint_over (α : MarkAt (k := k) (L := L) (M := M) E)
    (hα : classifyFullLevel α (closedPoint L) ∈ connectedComponent T.point) :
    arithmeticTamePoint E T α hα ≫ T.baseMap = base (k := k) := by
  change arithmeticTamePoint E T α hα ≫
    T.inclusion ≫ (fullLevelSchemeOver k M T.tame T.fine).hom = _
  rw [arithmeticTamePoint_inclusion_assoc]
  rw [classifyFullLevel_comp_structure T.tame T.fine α]
  change ((extBase : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of F)) ≫ fieldBase (k := k)) = _
  rw [extBase, fieldBase, ← Spec.map_comp, base, Spec.map_inj]
  ext c
  exact (IsScalarTower.algebraMap_apply k F L c).symm

/-- The arithmetic cartesian arrow realizes the given tame marking. -/
theorem arithmeticClassifyingFamily_mark (α : MarkAt (k := k) (L := L) (M := M) E)
    (hα : classifyFullLevel α (closedPoint L) ∈ connectedComponent T.point) :
    (ModuliProblem.gamma (S (k := k)) M).map
      (arithmeticClassifyingFamily E T α hα).op (componentUniversalMark T) = α := by
  let j := (universalFamily k M T.tame T.fine).baseChangeFunctorHom (Over.mk T.inclusion)
  let f := (existsUnique_universalFamily k M T.tame T.fine α).exists.choose
  have hf : arithmeticClassifyingFamily E T α hα ≫ j = f := EllObj.Hom.lift_comp _ _ _ _
  rw [componentUniversalMark, ← Functor.map_comp_apply, ← op_comp, hf]
  exact (existsUnique_universalFamily k M T.tame T.fine α).exists.choose_spec.2

private def someFullMark (hML : (M : L) ≠ 0) : MarkAt (k := k) (L := L) (M := M) E :=
  let W := E⁄L
  let β := (fullLevelEquivBasis W M hML).symm (W.nonempty_basis_torsionBy M hML).some
  (ModuliProblem.gammaEquiv (X (k := k) (L := L) E)).symm
    (ModuliProblem.gammaEquiv (weierstrassEllObj W) β)

/-- At every fine level at least four the given elliptic curve acquires a full
tame marking on any prescribed component over the separably closed extension. -/
theorem exists_arithmeticTameMark (h4 : 4 ≤ M) :
    ∃ α : MarkAt (k := k) (L := L) (M := M) E,
      classifyFullLevel α (closedPoint L) ∈ connectedComponent T.point := by
  have hML : (M : L) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k L)).mpr T.tame
  let α := someFullMark (k := k) E hML
  obtain ⟨c, hc⟩ := exists_diagonalOrbit (p := p) T.tame h4
  obtain ⟨d, hd⟩ := diagonal_moves_into T.tame T.fine hc
    (classifyFullLevel α (closedPoint L)) T.point
  refine ⟨changeMark (secondDiagonal M d) α, ?_⟩
  rw [classify_changeMark T.tame T.fine, Scheme.Hom.comp_apply]
  exact hd

variable (hE : Transcendental k E.j)
local notation "hS" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of k)

include hE in
omit [IsAlgClosed k] in
private theorem primitiveSections_nonempty (n : ℕ) :
    Nonempty (PrimitiveSection p hS n (X (k := k) (L := L) E)) := by
  let W := E⁄L
  let C := X (k := k) (L := L) E
  let hC := ellipticChar p hS C
  have ht : Transcendental k W.j := by
    change Transcendental k (E.map (algebraMap F L)).j
    rw [E.map_j]
    exact (transcendental_algebraMap_iff (algebraMap F L).injective).mpr hE
  let : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hOrd := isGeometricallyOrdinary_of_transcendental_j (p := p) W ht
  let g := generatorStructureMap C.curve p hC n
  let facts := generatorStructureMap_of_isGeometricallyOrdinary C.curve p hC hOrd n
  let : IsFinite g := facts.1
  let : Etale g := facts.2.1
  have hc := (g.natCard_eq_finrank_of_etale (closedPoint L)).trans (facts.2.2 _)
  have hn : 0 < (p ^ (n + 1)).totient := Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (hc.symm ▸ hn)).1
  refine ⟨⟨s.left ≫ fromGeneratorOpen C.curve p hC n, ?_⟩⟩
  rw [Category.assoc, fromGeneratorOpen_structureMap]
  exact Over.w s

include hE in
omit [IsAlgClosed k] in
/-- A fine tame marking on the prescribed component extends to a fine modular
point at every Igusa exponent over the separably closed extension. -/
theorem exists_arithmeticFinePoint (e : ℕ)
    (α : MarkAt (k := k) (L := L) (M := M) E)
    (hα : classifyFullLevel α (closedPoint L) ∈ connectedComponent T.point) :
    ∃ a : U (L := L) ⟶ affineChart T e,
      a ≫ (affineChart T e ↘ S (k := k)) = base (k := k) ∧
        match e with
        | 0 => a = (arithmeticClassifyingFamily E T α hα).base
        | n+1 => a ≫ T.projection n = (arithmeticClassifyingFamily E T α hα).base := by
  let f := arithmeticClassifyingFamily E T α hα
  have hf : f.base = arithmeticTamePoint E T α hα := rfl
  cases e with
  | zero =>
    exact ⟨arithmeticTamePoint E T α hα, arithmeticTamePoint_over E T α hα, hf.symm⟩
  | succ n =>
    obtain ⟨g⟩ := primitiveSections_nonempty (L := L) (p := p) E hE n
    let a := (primitiveSectionEquivFibre p hS n f g).val
    have ha : a ≫ T.projection n = f.base := (primitiveSectionEquivFibre p hS n f g).property
    refine ⟨a, ?_, ha⟩
    change a ≫ T.projection n ≫ T.baseMap = _
    rw [← Category.assoc, ha, hf]
    exact arithmeticTamePoint_over E T α hα

#print axioms arithmeticClassifyingFamily_mark
#print axioms exists_arithmeticTameMark
#print axioms exists_arithmeticFinePoint

end
end IgusaArithmetic
