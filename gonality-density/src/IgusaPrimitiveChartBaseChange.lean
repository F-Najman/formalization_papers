import IgusaPrimitiveDivisor
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction

/-! # Base change of the primitive Igusa divisor -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme

namespace IgusaPrimitiveChart

noncomputable section

universe u

variable {S T : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom T}
  {g : T ⟶ S} (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private abbrev charPullback : (p : Γ(T, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom g hS

/-- A pointed cartesian comparison of elliptic families. -/
structure FamilyPullback (E' : EllipticCurveGeom T) (E : EllipticCurveGeom S) (g : T ⟶ S) where
  proj : E'.carrier ⟶ E.carrier
  cartesian : IsPullback proj E'.structureMap E.structureMap g
  zero : E'.zero ≫ proj = g ≫ E.zero

namespace FamilyPullback

/-- The canonical elliptic base change is a pointed cartesian comparison. -/
def canonical (E : EllipticCurveGeom S) (g : T ⟶ S) : FamilyPullback (E.baseChange g) E g where
  proj := (E.baseChangeIso g).hom ≫ pullback.fst _ _
  cartesian := E.isPullback_baseChange g
  zero := by rw [EllipticCurveGeom.zero_baseChangeIso_hom_assoc, pullbackSection_fst]

variable (P : FamilyPullback E' E g)

private abbrev fs := S.frobenius p hS
private abbrev ft := T.frobenius p (charPullback (g := g) p hS)

private def twistMap :
    pullback E'.structureMap (ft (g := g) p hS) ⟶ pullback E.structureMap (fs p hS) :=
  pullback.map _ _ _ _ P.proj g g P.cartesian.w.symm (Scheme.frobenius_naturality _ hS g)

/-- Frobenius twist preserves the pointed cartesian comparison. -/
def twisted : FamilyPullback (E'.baseChange (ft (g := g) p hS))
    (E.baseChange (fs p hS)) g where
  proj := (E'.baseChangeIso _).hom ≫ P.twistMap p hS ≫ (E.baseChangeIso _).inv
  cartesian := by
    have H := Scheme.Hom.isPullback_frobeniusTwist_of_isPullback hS (p := p) P.cartesian
    exact H.of_iso (E'.baseChangeIso _).symm (E.baseChangeIso _).symm (.refl _) (.refl _)
      (by simp [twistMap]) (by rfl) (by rfl) (by simp)
  zero := by
    rw [← Category.assoc, EllipticCurveGeom.zero_baseChangeIso_hom]
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, EllipticCurveGeom.zero_baseChangeIso_hom]
    apply pullback.hom_ext
    · simp [twistMap, P.zero, fs, ft]
      rw [← Category.assoc, ← Category.assoc, Scheme.frobenius_naturality _ hS g]
    · simp [twistMap]

private theorem frobenius_comp :
    (E'.relativeFrobenius p (charPullback (g := g) p hS)).hom.hom.hom.left ≫
        (P.twisted p hS).proj =
      P.proj ≫ (E.relativeFrobenius p hS).hom.hom.hom.left := by
  have H := Scheme.Hom.isPullback_relativeFrobenius_of_isPullback hS (p := p) P.cartesian
  change _ ≫ (_ ≫ P.twistMap p hS ≫ _) = _
  rw [EllipticCurveGeom.relativeFrobenius_left_baseChangeIso_hom_assoc,
    E.relativeFrobenius_left, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (E.baseChangeIso (fs p hS)).inv) H.w

private theorem frobenius_verschiebung_left {U : Scheme.{u}} (D : EllipticCurveGeom U)
    (hU : (p : Γ(U, ⊤)) = 0) :
    (D.relativeFrobenius p hU).hom.hom.hom.left ≫ (D.verschiebung p hU).hom.hom.hom.left =
      (D.mulBy (p : ℤ)).left := by
  have h := congrArg (fun q : D.toCommGrp ⟶ D.toCommGrp ↦ q.hom.hom.hom.left)
    (D.relativeFrobenius_verschiebung p hU)
  change (D.relativeFrobenius p hU).hom.hom.hom.left ≫
    (D.verschiebung p hU).hom.hom.hom.left = _ at h
  simpa using h

/-- Verschiebung commutes with the pointed comparison of twists. -/
theorem verschiebung_comp :
    (E'.verschiebung p (charPullback (g := g) p hS)).hom.hom.hom.left ≫ P.proj =
      (P.twisted p hS).proj ≫ (E.verschiebung p hS).hom.hom.hom.left := by
  let F := (E'.relativeFrobenius p (charPullback (g := g) p hS)).hom.hom.hom.left
  have hF := (E'.isIsogeny_relativeFrobenius p (charPullback (g := g) p hS)).isIsogeny
  have : Flat F := hF.flat
  have : Surjective F := hF.surjective
  let : Epi F := Flat.epi_of_flat_of_surjective _
  apply (cancel_epi F).mp
  dsimp only [F]
  rw [← Category.assoc, frobenius_verschiebung_left p E' (charPullback (g := g) p hS),
    ← Category.assoc, P.frobenius_comp p hS, Category.assoc,
    frobenius_verschiebung_left p E hS]
  exact EllipticCurveGeom.mulBy_left_comp_of_isPullback P.cartesian P.zero p

/-- The compatible pointed base changes at all levels of the tower. -/
def tower : (n : ℕ) → FamilyPullback (twist E' p (charPullback (g := g) p hS) n)
    (twist E p hS n) g
  | 0 => P
  | n + 1 => (tower n).twisted p hS

set_option backward.isDefEq.respectTransparency false in
private theorem iterate_comp (n : ℕ) :
    (iterate E' p (charPullback (g := g) p hS) n).hom.hom.hom.left ≫ P.proj =
      (P.tower p hS n).proj ≫ (iterate E p hS n).hom.hom.hom.left := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ P.proj = P.proj ≫ 𝟙 _
    simp
  | succ n ih =>
    let Pn := P.tower p hS n
    change (_ ≫ _) ≫ P.proj = (Pn.twisted p hS).proj ≫ (_ ≫ _)
    rw [Category.assoc, ih, ← Category.assoc, Pn.verschiebung_comp p hS, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem tail_comp (n : ℕ) :
    (tail E' p (charPullback (g := g) p hS) n).hom.hom.hom.left ≫ (P.tower p hS 1).proj =
      (P.tower p hS (n + 1)).proj ≫ (tail E p hS n).hom.hom.hom.left := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (P.tower p hS 1).proj = (P.tower p hS 1).proj ≫ 𝟙 _
    simp
  | succ n ih =>
    let Pn := P.tower p hS (n + 1)
    change (_ ≫ _) ≫ (P.tower p hS 1).proj = (Pn.twisted p hS).proj ≫ (_ ≫ _)
    rw [Category.assoc, ih, ← Category.assoc, Pn.verschiebung_comp p hS, Category.assoc]

variable {B : EllipticCurveGeom S} {B' : EllipticCurveGeom T}

/-- The ideal of an elliptic group homomorphism's kernel is pulled back from the zero section. -/
theorem kernel_ideal {U : Scheme.{u}} {A B : EllipticCurveGeom U}
    (f : A.toCommGrp ⟶ B.toCommGrp) :
    (kernel.ι f.hom).hom.hom.left.ker = B.zero.ker.comap f.hom.hom.hom.left :=
  Scheme.IdealSheafData.ker_eq_comap_of_isPullback B.zero (GroupScheme.isPullback_kernel_left f.hom)

private theorem comap_kernel_ideal (Q : FamilyPullback B' B g)
    (f : E.toCommGrp ⟶ B.toCommGrp) (f' : E'.toCommGrp ⟶ B'.toCommGrp)
    (h : f'.hom.hom.hom.left ≫ Q.proj = P.proj ≫ f.hom.hom.hom.left) :
    ((kernel.ι f.hom).hom.hom.left.ker).comap P.proj =
      (kernel.ι f'.hom).hom.hom.left.ker := by
  have hz := Q.cartesian.ker_eq_comap_of_comp_eq_id B.zero_comp B'.zero_comp Q.zero
  rw [kernel_ideal, kernel_ideal, hz, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, h]

/-- The full Verschiebung kernel divisor commutes with arbitrary base change. -/
theorem fullIdeal_comap (n : ℕ) :
    (IgusaPrimitiveDivisor.fullIdeal E p hS n).comap (P.tower p hS (n + 1)).proj =
      IgusaPrimitiveDivisor.fullIdeal E' p (charPullback (g := g) p hS) n :=
  (P.tower p hS (n + 1)).comap_kernel_ideal P _ _ (P.iterate_comp p hS (n + 1))

/-- The shorter Verschiebung kernel divisor commutes with arbitrary base change. -/
theorem smallerIdeal_comap (n : ℕ) :
    (IgusaPrimitiveDivisor.smallerIdeal E p hS n).comap (P.tower p hS (n + 1)).proj =
      IgusaPrimitiveDivisor.smallerIdeal E' p (charPullback (g := g) p hS) n :=
  (P.tower p hS (n + 1)).comap_kernel_ideal (P.tower p hS 1) _ _ (P.tail_comp p hS n)

theorem smaller_cartier (E : EllipticCurveGeom S) (n : ℕ) :
    (IgusaPrimitiveDivisor.smallerIdeal E p hS n).IsEffectiveCartier := by
  let f := tail E p hS n
  let B := twist E p hS 1
  have : Flat f.hom.hom.hom.left := (tail_isogenyOfDegree E p hS n).isIsogeny.flat
  have hz := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := B.structureMap) B.zero (by exact B.zero_comp)
  change (kernel.ι f.hom).hom.hom.left.ker.IsEffectiveCartier
  rw [kernel_ideal f]
  exact (hz.comap_of_flat f.hom.hom.hom.left).isEffectiveCartier

/-- The residual primitive Igusa ideal commutes with arbitrary base change. -/
theorem primitiveIdeal_comap (n : ℕ) :
    (IgusaPrimitiveDivisor.primitiveIdeal E p hS n).comap (P.tower p hS (n + 1)).proj =
      IgusaPrimitiveDivisor.primitiveIdeal E' p (charPullback (g := g) p hS) n := by
  unfold IgusaPrimitiveDivisor.primitiveIdeal
  rw [Scheme.IdealSheafData.comap_colon _ _ (smaller_cartier p hS E n).locallyPrincipal
      (IgusaPrimitiveDivisor.fullIdeal_le_smallerIdeal E p hS n)]
  · rw [P.fullIdeal_comap p hS, P.smallerIdeal_comap p hS]
  · rw [P.smallerIdeal_comap p hS]
    exact smaller_cartier p (charPullback (g := g) p hS) E' n

include P in
/-- The primitive Igusa scheme on the pulled-back family is the cartesian pullback of the
primitive Igusa scheme on the original family. -/
theorem primitive_isPullback (n : ℕ) :
    ∃ π,
      IsPullback π (IgusaPrimitiveDivisor.structureMap E' p (charPullback (g := g) p hS) n)
        (IgusaPrimitiveDivisor.structureMap E p hS n) g :=
  ⟨_, Scheme.IdealSheafData.isPullback_subschemeMap_of_eq
    (P.primitiveIdeal_comap p hS n).symm (P.tower p hS (n + 1)).cartesian⟩

end FamilyPullback
end
end IgusaPrimitiveChart
