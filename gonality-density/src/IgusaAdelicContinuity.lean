import IgusaArithmeticTameReduction
import TauCeti.AlgebraicGeometry.RationalPoint.Geometric
import Mathlib.FieldTheory.KrullTopology

/-! # Krull continuity of the actual arithmetic adelic action -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open Filter IgusaOrdinaryScheme MonoidalCategory MonObj
open scoped Classical MatrixGroups MonoidalCategory PadicInt Topology WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

variable {F L : Type} [Field F] [Field L] [algFL : Algebra F L]

private theorem isOpen_iInf_subgroup {G I : Type*} [Group G] [TopologicalSpace G] [Finite I]
    (H : I → Subgroup G) (hH : ∀ i, IsOpen (H i : Set G)) :
    IsOpen ((⨅ i, H i : Subgroup G) : Set G) := by
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hH

section Wild

variable [IsSepClosed L]
variable (E : EllipticCurveGeom (Spec (.of F))) (p : ℕ) [Fact p.Prime]
    (hF : (p : Γ(Spec (.of F), ⊤)) = 0) (e : ℕ)

private theorem transport_units_eq_one {A : Type*} [Group A] {m n : ℕ} (h : m = n)
    (ρ : A →* (ZMod m)ˣ) (a : A) (ha : ρ a = 1) :
    (h ▸ ρ : A →* (ZMod n)ˣ) a = 1 := by
  subst n
  exact ha

private theorem wildAction_eq_one_of_fixed_all (hOrd : IsGeometricallyOrdinary E p)
    (σ : L ≃ₐ[F] L)
    (h : ∀ x : VerschiebungPoints (L := L) E p hF e,
      verschiebungGaloisAction E p hF e σ x = x) :
    ordinaryVerschiebungAction E p hF e hOrd σ = 1 := by
  have he : verschiebungGaloisAction E p hF e σ = 1 := MulEquiv.ext h
  unfold ordinaryVerschiebungAction verschiebungUnitAction
  apply transport_units_eq_one
  rw [MonoidHom.comp_apply, he, map_one]

/-- The arithmetic action on an ordinary finite Verschiebung kernel has open kernel. -/
theorem ordinaryVerschiebungAction_ker_isOpen (hOrd : IsGeometricallyOrdinary E p) :
    IsOpen ((ordinaryVerschiebungAction (L := L) E p hF e hOrd).ker : Set (L ≃ₐ[F] L)) := by
  let Y := (levelKernel E p hF e).X
  let : IsFinite Y.hom := levelKernel_isFinite E p hF e
  let P := VerschiebungPoints (L := L) E p hF e
  let : Finite P := Nat.finite_of_card_ne_zero ((card_verschiebungPoints (L := L)
    E p hF e hOrd).trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have hpoint (x : P) := Y.hom.exists_finiteDimensional_forall_mem_fixingSubgroup_SpecMap_comp_eq
    x.left (Over.w x)
  choose D hD hfix using hpoint
  let H (x : P) := (D x).fixingSubgroup
  have hH (x : P) : IsOpen (H x : Set (L ≃ₐ[F] L)) := by
    let : FiniteDimensional F (D x) := hD x
    exact (D x).fixingSubgroup_isOpen
  apply Subgroup.isOpen_mono _ (isOpen_iInf_subgroup H hH)
  intro σ hσ
  rw [MonoidHom.mem_ker]
  apply wildAction_eq_one_of_fixed_all E p hF e hOrd
  intro x
  apply Over.OverMorphism.ext
  rw [verschiebungGaloisAction_left]
  exact hfix x σ ((Subgroup.mem_iInf.mp hσ) x)

end Wild

section Tame

open WeierstrassCurve

variable [Algebra.IsAlgebraic F L]
variable (E : WeierstrassCurve F) (N : ℕ)
variable (b : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ)))

include b in
/-- The kernel of the actual linear action on tame torsion is open for the Krull topology. -/
theorem tameLinearAction_ker_isOpen :
    IsOpen ((tameLinearAction (L := L) E N).ker : Set (L ≃ₐ[F] L)) := by
  have hcoords (i : Fin 2) := E.exists_finset_pointGaloisAction_eq_self (b i).val
  choose t ht using hcoords
  let s : Finset L := Finset.univ.biUnion t
  let D := IntermediateField.adjoin F (s : Set L)
  let : FiniteDimensional F D := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  apply Subgroup.isOpen_mono _ D.fixingSubgroup_isOpen
  intro σ hσ
  rw [MonoidHom.mem_ker]
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro i
  change tameLinearAction E N σ (b i) = b i
  apply Subtype.ext
  rw [tameLinearAction_apply, torsionGaloisAction_apply_coe]
  apply ht i
  intro x hx
  apply (IntermediateField.mem_fixingSubgroup_iff D σ).mp hσ
  exact IntermediateField.subset_adjoin F (s : Set L)
    (show x ∈ s from Finset.mem_biUnion.mpr ⟨i, by simp, hx⟩)

variable {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k F] [Algebra k L] [IsScalarTower k F L]
variable [E.IsElliptic] [IsSepClosed L] [NeZero N] (hN : (N : L) ≠ 0)

/-- The determinant-one tame representation has open kernel. -/
theorem geometricTameAction_ker_isOpen :
    IsOpen ((geometricTameAction (k := k) E N b hN).ker : Set (L ≃ₐ[F] L)) := by
  apply Subgroup.isOpen_mono _ (tameLinearAction_ker_isOpen E N b)
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [map_one]
  change Matrix.SpecialLinearGroup.toGL
      (tameSLAction E N b hN _ σ) = _
  rw [toGL_tameSLAction, tameGLAction, MonoidHom.comp_apply, hσ, map_one]

end Tame

section Adelic

variable {p : ℕ} [Fact p.Prime]

/-- Open kernels of the finite reductions imply continuity of a homomorphism
into Poonen's adelic group. -/
theorem continuous_of_open_adelic_reduction_kernels {A : Type*} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] (ρ : A →* IgusaAdelic.S p)
    (hker : ∀ M : IgusaAdelic.Level p,
      IsOpen ((((IgusaAdelic.reduction M).comp ρ).ker) : Set A)) :
    Continuous ρ := by
  apply continuous_of_tendsto_nhds_one ρ
  refine tendsto_def.2 fun U hU => ?_
  obtain ⟨M,hM⟩ := IgusaAdelic.exists_reduction_ker_subset hU
  apply mem_of_superset ((hker M).mem_nhds (Subgroup.one_mem _))
  exact fun σ hσ => hM (show ρ σ ∈ (IgusaAdelic.reduction M).ker from hσ)

variable [Algebra.IsAlgebraic F L] [charF : CharP F p] [IsSepClosed L]
variable {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k F] [Algebra k L] [IsScalarTower k F L]
variable (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j)

private def wildReductionAction (M : IgusaAdelic.Level p) : (L ≃ₐ[F] L) →* (ZMod (p^M.e))ˣ :=
  ordinaryVerschiebungAction E.toEllipticCurveGeom p
    (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)) M.e
    (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE)

private instance primeFactorFact {M : IgusaAdelic.Level p} (q : M.N.primeFactors) :
    Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩

private abbrev localExponent {M : IgusaAdelic.Level p} (q : M.N.primeFactors) :=
  M.N.factorization q

private instance localNeZero {M : IgusaAdelic.Level p} (q : M.N.primeFactors) :
    NeZero (q.val ^ localExponent q) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero⟩

include algFL charF in
omit [Algebra.IsAlgebraic F L] [IsSepClosed L] in
private theorem localPrime_ne_zero {M : IgusaAdelic.Level p} (q : M.N.primeFactors) :
    (q.val : L) ≠ 0 :=
  cast_ne_zero_of_otherPrime (F := F) (L := L) (p := p)
    ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩ (IgusaAdelic.factorPrime M.tame q).property.2

include algFL charF in
omit [Algebra.IsAlgebraic F L] [IsSepClosed L] in
private theorem localPower_ne_zero {M : IgusaAdelic.Level p} (q : M.N.primeFactors) :
    ((q.val ^ localExponent q : ℕ) : L) ≠ 0 := by
  simpa only [Nat.cast_pow] using pow_ne_zero (localExponent q) (localPrime_ne_zero (F := F) q)

private def tameReductionAction {M : IgusaAdelic.Level p} (q : M.N.primeFactors) :
    (L ≃ₐ[F] L) →* SL(2, IgusaAdelic.PrimePower M.N q) :=
  geometricTameAction (k := k) E (q.val ^ localExponent q)
    (tameReductionBasis E q.val (localPrime_ne_zero (F := F) q) (localExponent q))
    (localPower_ne_zero (F := F) q)

/-- Every finite adelic quotient of the actual action has open kernel. -/
theorem geometricAdelicAction_reduction_ker_isOpen (M : IgusaAdelic.Level p) :
    IsOpen ((((IgusaAdelic.reduction M).comp (geometricAdelicAction (L := L) E (p := p) hE)).ker) :
      Set (L ≃ₐ[F] L)) := by
  let W := (wildReductionAction (L := L) E hE M).ker
  let T (q : M.N.primeFactors) := (tameReductionAction (L := L) (k := k) E q).ker
  have hW : IsOpen (W : Set (L ≃ₐ[F] L)) :=
    ordinaryVerschiebungAction_ker_isOpen (L := L) E.toEllipticCurveGeom p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)) M.e
      (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE)
  have hT (q : M.N.primeFactors) : IsOpen (T q : Set (L ≃ₐ[F] L)) :=
    geometricTameAction_ker_isOpen (L := L) (k := k) E (q.val ^ localExponent q)
      (tameReductionBasis E q.val (localPrime_ne_zero (F := F) q) (localExponent q))
      (localPower_ne_zero (F := F) q)
  have hI := isOpen_iInf_subgroup T hT
  have hWT : IsOpen ((W ⊓ ⨅ q, T q : Subgroup (L ≃ₐ[F] L)) : Set (L ≃ₐ[F] L)) :=
    hW.inter hI
  apply Subgroup.isOpen_mono _ hWT
  intro σ hσ
  have hw : wildReductionAction E hE M σ = 1 := MonoidHom.mem_ker.mp hσ.1
  have ht (q : M.N.primeFactors) : tameReductionAction (L := L) (k := k) E q σ = 1 :=
    MonoidHom.mem_ker.mp ((Subgroup.mem_iInf.mp hσ.2) q)
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  apply Prod.ext
  · exact (geometricAdelicAction_reduction_wild E hE M σ).trans hw
  · change (IgusaAdelic.reduction M (geometricAdelicAction E (p := p) hE σ)).2 = 1
    apply IgusaAdelic.sl_crt_ext M.pos.ne'
    intro q
    rw [map_one]
    exact (geometricAdelicAction_reduction_prime E hE M q σ).trans (ht q)

/-- The actual wild and tame arithmetic Galois action is continuous for the
Krull topology and the product topology on the adelic group. -/
theorem geometricAdelicAction_continuous :
    Continuous (geometricAdelicAction (L := L) E (p := p) hE) :=
  continuous_of_open_adelic_reduction_kernels _ (geometricAdelicAction_reduction_ker_isOpen E hE)

end Adelic

#print axioms ordinaryVerschiebungAction_ker_isOpen
#print axioms tameLinearAction_ker_isOpen
#print axioms geometricTameAction_ker_isOpen
#print axioms geometricAdelicAction_reduction_ker_isOpen
#print axioms geometricAdelicAction_continuous

end
end IgusaArithmetic
