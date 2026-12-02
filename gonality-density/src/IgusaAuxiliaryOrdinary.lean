import IgusaTameActionJoint

/-! # Naturality of positive Igusa levels along elliptic family comparisons -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction

namespace IgusaAuxiliaryOrdinary

noncomputable section

universe u

variable {S₀ S₁ S₂ S₃ : Scheme.{u}} {E₀ : EllipticCurveGeom S₀} {E₁ : EllipticCurveGeom S₁}
    {E₂ : EllipticCurveGeom S₂} {E₃ : EllipticCurveGeom S₃}
    {a : S₀ ⟶ S₁} {b : S₁ ⟶ S₃} {c : S₀ ⟶ S₂} {d : S₂ ⟶ S₃}
    (P : FamilyPullback E₀ E₁ a) (Q : FamilyPullback E₁ E₃ b)
    (R : FamilyPullback E₀ E₂ c) (W : FamilyPullback E₂ E₃ d)
    (p : ℕ) [Fact p.Prime] (h₃ : (p : Γ(S₃, ⊤)) = 0)

private abbrev h₁ : (p : Γ(S₁, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom b h₃
private abbrev h₂ : (p : Γ(S₂, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom d h₃

private theorem twisted_square (hbase : a ≫ b = c ≫ d)
    (htotal : P.proj ≫ Q.proj = R.proj ≫ W.proj) :
    (P.twisted p (h₁ (b := b) p h₃)).proj ≫ (Q.twisted p h₃).proj =
      (R.twisted p (h₂ (d := d) p h₃)).proj ≫ (W.twisted p h₃).proj := by
  let f₀ := S₀.frobenius p (Scheme.natCast_eq_zero_of_hom a (h₁ (b := b) p h₃))
  let f₁ := S₁.frobenius p (h₁ (b := b) p h₃)
  let f₂ := S₂.frobenius p (h₂ (d := d) p h₃)
  let f₃ := S₃.frobenius p h₃
  let e₀ := E₀.baseChangeIso f₀
  let e₁ := E₁.baseChangeIso f₁
  let e₂ := E₂.baseChangeIso f₂
  let e₃ := E₃.baseChangeIso f₃
  let m₁ := pullback.map E₀.structureMap f₀ E₁.structureMap f₁ P.proj a a P.cartesian.w.symm
    (Scheme.frobenius_naturality _ (h₁ (b := b) p h₃) a)
  let m₂ := pullback.map E₁.structureMap f₁ E₃.structureMap f₃ Q.proj b b Q.cartesian.w.symm
    (Scheme.frobenius_naturality _ h₃ b)
  let m₃ := pullback.map E₀.structureMap f₀ E₂.structureMap f₂ R.proj c c R.cartesian.w.symm
    (Scheme.frobenius_naturality _ (h₂ (d := d) p h₃) c)
  let m₄ := pullback.map E₂.structureMap f₂ E₃.structureMap f₃ W.proj d d W.cartesian.w.symm
    (Scheme.frobenius_naturality _ h₃ d)
  have hm : m₁ ≫ m₂ = m₃ ≫ m₄ := by
    apply pullback.hom_ext
    · simp only [m₁, m₂, m₃, m₄, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      rw [htotal]
    · simp only [m₁, m₂, m₃, m₄, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      rw [hbase]
  change (e₀.hom ≫ m₁ ≫ e₁.inv) ≫ e₁.hom ≫ m₂ ≫ e₃.inv =
    (e₀.hom ≫ m₃ ≫ e₂.inv) ≫ e₂.hom ≫ m₄ ≫ e₃.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← reassoc_of% hm]

private theorem tower_square (hbase : a ≫ b = c ≫ d)
    (htotal : P.proj ≫ Q.proj = R.proj ≫ W.proj) (r : ℕ) :
    (P.tower p (h₁ (b := b) p h₃) r).proj ≫ (Q.tower p h₃ r).proj =
      (R.tower p (h₂ (d := d) p h₃) r).proj ≫ (W.tower p h₃ r).proj := by
  induction r with
  | zero => exact htotal
  | succ r ih => exact twisted_square _ _ _ _ p h₃ hbase ih

/-- A commuting square of pointed elliptic family maps induces a commuting square on
the actual primitive Igusa covers. -/
theorem primitiveProjection_square (hbase : a ≫ b = c ≫ d)
    (htotal : P.proj ≫ Q.proj = R.proj ≫ W.proj) (n : ℕ) :
    primitiveProjection P p (h₁ (b := b) p h₃) n ≫ primitiveProjection Q p h₃ n =
      primitiveProjection R p (h₂ (d := d) p h₃) n ≫ primitiveProjection W p h₃ n := by
  apply (cancel_mono (primitiveIdeal E₃ p h₃ n).subschemeι).mp
  simp only [Category.assoc, primitiveProjection_ι, primitiveProjection_ι_assoc]
  exact congrArg (_ ≫ ·) (tower_square P Q R W p h₃ hbase htotal (n + 1))

section OrdinaryGenerators

variable (h₁ord : IsGeometricallyOrdinary E₁ p)
    (hp₁ : (p : Γ(S₁, ⊤)) = 0)

private abbrev hp₀ : (p : Γ(S₀, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom a hp₁

/-- On ordinary families the cartesian map of primitive divisors gives the map of
Verschiebung-generator schemes. -/
def generatorProjection (n : ℕ) :
    generators E₀ p (hp₀ (a := a) p hp₁) n ⟶ generators E₁ p hp₁ n :=
  letI := isIso_fromGeneratorOpen E₁ p hp₁ h₁ord n
  fromGeneratorOpen E₀ p (hp₀ (a := a) p hp₁) n ≫ primitiveProjection P p hp₁ n ≫
    inv (fromGeneratorOpen E₁ p hp₁ n)

@[reassoc] theorem generatorProjection_toPrimitive (n : ℕ) :
    generatorProjection P p h₁ord hp₁ n ≫ fromGeneratorOpen E₁ p hp₁ n =
      fromGeneratorOpen E₀ p (hp₀ (a := a) p hp₁) n ≫ primitiveProjection P p hp₁ n := by
  let := isIso_fromGeneratorOpen E₁ p hp₁ h₁ord n
  simp [generatorProjection]

/-- The Verschiebung-generator scheme commutes cartesianly with change of ordinary base. -/
theorem generatorProjection_isPullback (h₀ : IsGeometricallyOrdinary E₀ p) (n : ℕ) :
    IsPullback (generatorProjection P p h₁ord hp₁ n)
      (generatorStructureMap E₀ p (hp₀ (a := a) p hp₁) n) (generatorStructureMap E₁ p hp₁ n) a := by
  let := isIso_fromGeneratorOpen E₀ p (hp₀ (a := a) p hp₁) h₀ n
  let := isIso_fromGeneratorOpen E₁ p hp₁ h₁ord n
  exact (primitiveProjection_isPullback P p hp₁ n).of_iso
    (asIso (fromGeneratorOpen E₀ p (hp₀ (a := a) p hp₁) n)).symm
    (asIso (fromGeneratorOpen E₁ p hp₁ n)).symm (Iso.refl _) (Iso.refl _)
    (by simp [generatorProjection])
    (by simp [← fromGeneratorOpen_structureMap E₀ p (hp₀ (a := a) p hp₁) n])
    (by simp [← fromGeneratorOpen_structureMap E₁ p hp₁ n])
    (by simp)

end OrdinaryGenerators

section Units

variable (hp₁ : (p : Γ(S₁, ⊤)) = 0) (n : ℕ)
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E₀ p (hp₀ (a := a) p hp₁) n)]
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E₁ p hp₁ n)]

/-- Scaling an Igusa generator commutes with the primitive projection between two
possibly different elliptic families. -/
theorem primitiveProjection_unit (v : (ZMod (p ^ (n + 1)))ˣ) :
    primitiveProjection P p hp₁ n ≫ (residualUnit E₁ p hp₁ n v).left =
      (residualUnit E₀ p (hp₀ (a := a) p hp₁) n v).left ≫ primitiveProjection P p hp₁ n := by
  let q := P.tower p hp₁ (n + 1)
  apply (cancel_mono (primitiveIdeal E₁ p hp₁ n).subschemeι).mp
  simp only [Category.assoc, primitiveProjection_ι, primitiveProjection_ι_assoc,
    IgusaTameAction.residualUnit_subschemeι, IgusaTameAction.residualUnit_subschemeι_assoc]
  exact congrArg (_ ≫ ·)
    (EllipticCurveGeom.mulBy_left_comp_of_isPullback q.cartesian q.zero (v.val.val : ℤ)).symm

end Units

#print axioms primitiveProjection_square
#print axioms generatorProjection_isPullback
#print axioms primitiveProjection_unit

end
end IgusaAuxiliaryOrdinary
