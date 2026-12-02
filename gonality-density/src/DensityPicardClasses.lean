import Lemma43Intersection
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.FieldPoint
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.Topology.NoetherianSpace.Decomposition
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero

/-!
# Closed points and the Picard scheme in Lemma 4.1

Closed points below gonality give distinct rational points of the Picard
sheaf, hence distinct rational sections of a representing Picard scheme.
The last lemma extracts an infinite component and a dense intersection
from a finite irredundant decomposition of the closure.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k]

include k in
private theorem coheight_closedPoint_eq_one {x : X} (hx : IsClosed ({x} : Set X)) :
    Order.coheight x = 1 := by
  rw [TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le]
  intro h
  rw [h] at hx
  obtain ⟨a, b, hab⟩ := @exists_pair_ne X (Scheme.IsCurveOver.nontrivial k X)
  have hall (y : X) : y = genericPoint X :=
    (genericPoint_specializes y).mem_closed hx rfl
  exact hab ((hall a).trans (hall b).symm)

/-- Degree-`d` closed points, with their scheme-theoretic residue degrees. -/
abbrev ClosedPointsOfDegree (d : ℕ) :=
  {x : X // IsClosed ({x} : Set X) ∧ (X ↘ Spec (.of k)).residueDegree x = d}

/-- The effective prime divisor supported at a closed point. -/
def closedPointDivisor {d : ℕ} (x : ClosedPointsOfDegree (k := k) (X := X) d) :
    SchemeWeilDivisor X :=
  WeilDivisor.ofPoint ⟨x.val, coheight_closedPoint_eq_one (k := k) x.property.1⟩

theorem closedPointDivisor_injective (d : ℕ) :
    Function.Injective (closedPointDivisor (k := k) (X := X) (d := d)) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : CodimensionOnePoint X ↦ z.val)
    ((WeilDivisor.ofPoint_injective (X := CodimensionOnePoint X)) h)

theorem closedPointDivisor_degree {d : ℕ} (x : ClosedPointsOfDegree (k := k) (X := X) d) :
    SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) (closedPointDivisor x) = d := by
  rw [closedPointDivisor, SchemeWeilDivisor.relativeDegree_ofPoint]
  exact_mod_cast x.property.2

variable [Smooth (X ↘ Spec (.of k))]

local instance : ∀ y : CodimensionOnePoint X,
    IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  isDiscreteValuationRing_stalk_of_smooth k

/-- The class of a closed point in the actual relative fppf Picard sheaf. -/
def closedPointPicardClass {d : ℕ} (x : ClosedPointsOfDegree (k := k) (X := X) d) :
    picardSheafPoints (X ↘ Spec (.of k)) :=
  let _ : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k))
    (Additive.ofMul (SchemeWeilDivisor.toLineBundleClass
      (Scheme.IsCurveOver.coheight_le_one (k := k)) (closedPointDivisor x)))

/-- Distinct closed points of degree below gonality give distinct classes in the
relative fppf Picard sheaf. -/
theorem closedPointPicardClass_injective {d : ℕ} (hd : d < gonality k X.functionField) :
    Function.Injective (closedPointPicardClass (k := k) (X := X) (d := d)) := by
  intro x y h
  let _ : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  apply closedPointDivisor_injective d
  refine lineBundleClass_injOn_low_degree_effective (k := k) (X := X) ?_ ?_ ?_
  · exact ⟨WeilDivisor.ofPoint_nonneg _, by rw [closedPointDivisor_degree]; exact_mod_cast hd⟩
  · exact ⟨WeilDivisor.ofPoint_nonneg _, by rw [closedPointDivisor_degree]; exact_mod_cast hd⟩
  · exact Additive.ofMul.injective ((picardSheafPoints.ofLineBundleClass_injective
      (X ↘ Spec (.of k))) h)

/-- The Picard class of a degree-`d` closed point belongs to the actual degree-`d`
subfunctor of the relative fppf Picard sheaf. -/
theorem closedPointPicardClass_mem_degree {d : ℕ}
    (x : ClosedPointsOfDegree (k := k) (X := X) d) :
    closedPointPicardClass x ∈
      (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) (d : ℤ)).obj
        (op (Over.mk (𝟙 (Spec (.of k))))) := by
  let f := X ↘ Spec (.of k)
  let _ : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  let L := SchemeWeilDivisor.toLineBundleClass
    (Scheme.IsCurveOver.coheight_le_one (k := k)) (closedPointDivisor x)
  have hL : LineBundleClass.eulerDegree k L = d := by
    have := finiteDimensional_cohomology_one_trivial_of_isCurveOver k X
    exact (LineBundleClass.eulerDegree_toLineBundleClass k
      (Scheme.IsCurveOver.coheight_le_one (k := k)) _).trans (closedPointDivisor_degree x)
  change picardSheafPoints.ofLineBundleClass f (Additive.ofMul L) ∈ _
  rw [picardSheafPoints.ofLineBundleClass_apply, toMul_ofMul]
  refine (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff f
    (d := (d : ℤ)) (T := op (Over.mk (𝟙 (Spec (.of k)))))
    (LineBundleClass.pullback (pullback.snd (𝟙 _) f) L)).mpr ?_
  intro Ω _ _ ξ
  let T := pullback (𝟙 (Spec (.of k))) f
  let _ : T.Over (Spec (.of k)) := ⟨pullback.fst _ _⟩
  let e : T ⟶ X := pullback.snd _ _
  have : IsIso e := by dsimp only [e]; infer_instance
  have hbase : e ≫ f = T ↘ Spec (.of k) := by
    change pullback.snd (𝟙 _) f ≫ f = pullback.fst (𝟙 _) f
    rw [← pullback.condition, Category.comp_id]
  exact (relativePicardFiberDegree_mk_eq_eulerDegree f (𝟙 _) ξ
    (LineBundleClass.pullback e L)).trans
    ((LineBundleClass.eulerDegree_pullback_of_isIso e hbase L).trans hL)

/-- The actual rational Picard section represented by the divisor of a closed point. -/
def closedPointPicardSection [HasPicardScheme (X ↘ Spec (.of k))]
    {d : ℕ} (x : ClosedPointsOfDegree (k := k) (X := X) d) :
    Over.mk (𝟙 (Spec (.of k))) ⟶ picardScheme (X ↘ Spec (.of k)) :=
  (picardSchemeRepresentableBy (X ↘ Spec (.of k))).homEquiv.symm (closedPointPicardClass x)

/-- The section attached to a degree-`d` point factors through any representing
degree-`d` Picard component. -/
theorem closedPointPicardSection_factors_degree [HasPicardScheme (X ↘ Spec (.of k))]
    {d : ℕ} [HasPicardComponent (X ↘ Spec (.of k)) (d : ℤ)]
    (x : ClosedPointsOfDegree (k := k) (X := X) d) :
    ∃ s : Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) (d : ℤ),
      s ≫ picardComponentι (X ↘ Spec (.of k)) (d : ℤ) = closedPointPicardSection x := by
  apply (exists_comp_picardComponentι_eq_iff _ _ _).mpr
  let R := picardSchemeRepresentableBy (X ↘ Spec (.of k))
  let T := Over.mk (𝟙 (Spec (.of k)))
  let c : (((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙
      forget AddCommGrpCat).obj (op T)) := closedPointPicardClass x
  change R.homEquiv (X := T) (R.homEquiv.symm c) ∈ _
  rw [Equiv.apply_symm_apply]
  exact closedPointPicardClass_mem_degree x

/-- Infinitely many closed points of a fixed degree below gonality give infinitely
many actual sections of the Picard scheme. -/
theorem infinite_range_closedPointPicardSection [HasPicardScheme (X ↘ Spec (.of k))]
    {d : ℕ} (hd : d < gonality k X.functionField)
    (hinf : Infinite (ClosedPointsOfDegree (k := k) (X := X) d)) :
    (Set.range (closedPointPicardSection (k := k) (X := X) (d := d))).Infinite := by
  let _ := hinf
  apply Set.infinite_range_of_injective
  exact (picardSchemeRepresentableBy (X ↘ Spec (.of k))).homEquiv.symm.injective.comp
    (closedPointPicardClass_injective hd)

/-- The underlying rational point of the Picard scheme of a closed-point divisor. -/
def closedPointPicardPoint [HasPicardScheme (X ↘ Spec (.of k))]
    {d : ℕ} (x : ClosedPointsOfDegree (k := k) (X := X) d) :
    (picardScheme (X ↘ Spec (.of k))).left :=
  (closedPointPicardSection x).left (IsLocalRing.closedPoint k)

/-- Low-degree closed points remain distinct as underlying points of the Picard scheme. -/
theorem closedPointPicardPoint_injective [HasPicardScheme (X ↘ Spec (.of k))]
    {d : ℕ} (hd : d < gonality k X.functionField) :
    Function.Injective (closedPointPicardPoint (k := k) (X := X) (d := d)) := by
  intro x y hxy
  let f := (picardScheme (X ↘ Spec (.of k))).hom
  let s := closedPointPicardSection x
  let t := closedPointPicardSection y
  have hs : s.left ≫ f = 𝟙 _ := Over.w s
  have ht : t.left ≫ f = 𝟙 _ := Over.w t
  have heq : s.left = t.left := by
    have he := (comp_eq_comp_iff_of_section hs ht (𝟙 (Spec (.of k)))
      (IsLocalRing.closedPoint k)).mpr hxy
    simpa only [Category.id_comp] using he
  have hst : s = t := Over.OverMorphism.ext heq
  apply closedPointPicardClass_injective hd
  exact (picardSchemeRepresentableBy (X ↘ Spec (.of k))).homEquiv.symm.injective hst

end Curve

section Closure

variable {T ι : Type*} [TopologicalSpace T] [Finite ι]
variable {S W : Set T} {C : ι → Set T}

/-- Each member of a finite irredundant irreducible decomposition of a closure
is the closure of the original set's intersection with that member. -/
theorem closure_inter_eq_of_irreducible_decomposition (h : closure S = ⋃ i, C i)
    (hc : ∀ i, IsClosed (C i)) (hirr : ∀ i, IsIrreducible (C i))
    (hmax : ∀ i j, C i ⊆ C j → C j = C i) (i : ι) :
    closure (S ∩ C i) = C i := by
  have hs : S = ⋃ j, S ∩ C j := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ ⋃ j, C j := h ▸ subset_closure hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
      exact Set.mem_iUnion.mpr ⟨j, hx, hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact hj.1
  have hclosure : closure S = ⋃ j, closure (S ∩ C j) := by
    conv_lhs => rw [hs]
    exact closure_iUnion_of_finite _
  have hs' : C i ⊆ ⋃ j, closure (S ∩ C j) := by
    rw [← hclosure, h]
    exact Set.subset_iUnion C i
  obtain ⟨j, hj⟩ := (hirr i).exists_subset_of_subset_iUnion
    (fun _ ↦ isClosed_closure) hs'
  have hj' : C i ⊆ C j := hj.trans (closure_minimal Set.inter_subset_right (hc j))
  have heq := hmax i j hj'
  refine (closure_minimal Set.inter_subset_right (hc i)).antisymm ?_
  simpa only [heq] using hj

/-- An infinite set in a closed subset meets one component of its finite
irreducible closure decomposition densely and in infinitely many points. -/
theorem exists_infinite_component_of_closure (hS : S.Infinite) (hW : IsClosed W) (hSW : S ⊆ W)
    (h : closure S = ⋃ i, C i) (hc : ∀ i, IsClosed (C i)) (hirr : ∀ i, IsIrreducible (C i))
    (hmax : ∀ i j, C i ⊆ C j → C j = C i) :
    ∃ i, C i ⊆ W ∧ (S ∩ C i).Infinite ∧ closure (S ∩ C i) = C i := by
  have hex : ∃ i, (S ∩ C i).Infinite := by
    by_contra! hfin
    apply hS
    refine (Set.finite_iUnion hfin).subset ?_
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h ▸ subset_closure hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, (Set.subset_iUnion C i).trans (h ▸ closure_minimal hSW hW), hi,
    closure_inter_eq_of_irreducible_decomposition h hc hirr hmax i⟩

end Closure

section PicardComponents

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [Smooth (X ↘ Spec (.of k))] [HasPicardScheme (X ↘ Spec (.of k))]
  {ι : Type*} [Finite ι] {d : ℕ}

/-- Suppose the closure supplied by Mordell–Lang is a finite union of closed
images of abelian varieties, with no strict containment among them. The degree-
`d` points are then dense in a positive-dimensional component of that union. -/
theorem exists_positiveDimensional_picard_component
    (hd : d < gonality k X.functionField)
    (hinf : Infinite (ClosedPointsOfDegree (k := k) (X := X) d))
    (A : ι → AbelianVariety k)
    (j : ∀ i, (A i).toScheme ⟶ (picardScheme (X ↘ Spec (.of k))).left)
    (hj : ∀ i, IsClosedImmersion (j i))
    {W : Set (picardScheme (X ↘ Spec (.of k))).left}
    (hW : IsClosed W)
    (hWcontains : Set.range (closedPointPicardPoint (k := k) (X := X) (d := d)) ⊆ W)
    (hdecomp : closure (Set.range (closedPointPicardPoint (k := k) (X := X) (d := d))) =
      ⋃ i, Set.range (j i))
    (hmax : ∀ i l, Set.range (j i) ⊆ Set.range (j l) → Set.range (j l) = Set.range (j i)) :
    ∃ i, 0 < (A i).dim ∧ Set.range (j i) ⊆ W ∧
      closure (Set.range (closedPointPicardPoint (k := k) (X := X) (d := d)) ∩
        Set.range (j i)) = Set.range (j i) := by
  let _ := hinf
  have hs : (Set.range (closedPointPicardPoint (k := k) (X := X) (d := d))).Infinite :=
    Set.infinite_range_of_injective (closedPointPicardPoint_injective hd)
  have hc (i : ι) : IsClosed (Set.range (j i)) := by
    let := hj i
    exact (j i).isClosedEmbedding.isClosed_range
  have hirr (i : ι) : IsIrreducible (Set.range (j i)) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ ((A i).toScheme)).image (j i)
        (j i).continuous.continuousOn
  obtain ⟨i, hiW, hi, hclosure⟩ :=
    exists_infinite_component_of_closure hs hW hWcontains hdecomp hc hirr hmax
  refine ⟨i, ?_, hiW, hclosure⟩
  by_contra! hnonpos
  have : Nonempty (TopologicalSpace.IrreducibleCloseds (A i).toScheme) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  have hzero : (A i).dim = 0 := hnonpos.antisymm Order.krullDim_nonneg
  have hsurj := (AbelianVariety.surjective_zeroSection_iff (A i)).mpr hzero
  let := hsurj
  have : Finite (A i).toScheme := Finite.of_surjective _ (A i).zeroSection.surjective
  exact hi ((Set.finite_range (j i)).inter_of_right _)

end PicardComponents

#print axioms exists_positiveDimensional_picard_component
#print axioms closedPointPicardSection_factors_degree
#print axioms closedPointPicardPoint_injective
#print axioms closedPointPicardClass_injective
#print axioms infinite_range_closedPointPicardSection
#print axioms exists_infinite_component_of_closure

end

end GonalityDensity
