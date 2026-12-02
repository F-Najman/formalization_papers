import Theorem12ArithmeticFullFamily
import TauCeti.AlgebraicGeometry.Fibers

/-! Connected components in an affine smooth family over a good-prime trait. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace TheoremTwelve.ArithmeticFull
noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]

include f in
private theorem locallyNoetherian_total : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

include f in
private theorem locallyConnected_total : LocallyConnectedSpace X :=
  letI := locallyNoetherian_total f
  locallyConnectedSpace_of_isLocallyNoetherian X

/-- The arithmetic component through a chosen point of the total space. -/
def totalComponentOpen (x : X) : X.Opens :=
  let _ := locallyConnected_total f
  X.connectedComponentOpen x

abbrev totalComponent (x : X) := (totalComponentOpen f x).toScheme
abbrev totalInclusion (x : X) : totalComponent f x ⟶ X := (totalComponentOpen f x).ι
abbrev totalStructure (x : X) := totalInclusion f x ≫ f

instance totalInclusion_closed (x : X) : IsClosedImmersion (totalInclusion f x) := by
  let _ := locallyConnected_total f
  exact inferInstanceAs (IsClosedImmersion (X.connectedComponentOpen x).ι)

instance totalComponent_integral (x : X) : IsIntegral (totalComponent f x) := by
  let _ := locallyConnected_total f
  let _ : ConnectedSpace (totalComponent f x) :=
    inferInstanceAs (ConnectedSpace (X.connectedComponentOpen x).toScheme)
  let _ : IsRegular (totalComponent f x) := IsRegular.of_smooth (totalStructure f x)
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk _

instance totalComponent_affine [IsAffine X] (x : X) : IsAffine (totalComponent f x) :=
  isAffine_of_isAffineHom (totalInclusion f x)

section Change

variable {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : X)

private abbrev totalSquare := IsPullback.of_hasPullback (totalStructure f x) t
private abbrev wholeSquare := IsPullback.of_hasPullback f t

/-- After any base change the component open is the pullback of its original inclusion. -/
def changedComponentInclusion : pullback (totalStructure f x) t ⟶ pullback f t :=
  (wholeSquare f t).flip.lift (pullback.snd _ _) (pullback.fst _ _ ≫ totalInclusion f x)
    (by rw [Category.assoc]; exact (totalSquare f t x).flip.w)

theorem isPullback_changedComponent :
    IsPullback (changedComponentInclusion f t x) (pullback.fst _ _)
      (pullback.fst f t) (totalInclusion f x) :=
  (totalSquare f t x).flip.of_right' (wholeSquare f t).flip

instance changedComponentInclusion_open : IsOpenImmersion (changedComponentInclusion f t x) :=
  MorphismProperty.of_isPullback (isPullback_changedComponent f t x).flip inferInstance

instance changedComponentInclusion_closed : IsClosedImmersion (changedComponentInclusion f t x) :=
  MorphismProperty.of_isPullback (isPullback_changedComponent f t x).flip inferInstance

@[reassoc]
theorem changedComponentInclusion_over :
    changedComponentInclusion f t x ≫ pullback.snd f t = pullback.snd _ _ :=
  (wholeSquare f t).flip.lift_fst _ _ _

theorem range_changedComponent :
    Set.range (changedComponentInclusion f t x) =
      (pullback.fst f t) ⁻¹' connectedComponent x := by
  rw [Scheme.Pullback.range_fst_of_isPullback (isPullback_changedComponent f t x)]
  congr 1
  exact Scheme.Opens.range_ι (totalComponentOpen f x)

end Change

section Lift

variable {T Y : Scheme.{u}} (t : T ⟶ Spec (.of R))
variable (j : Y ⟶ pullback f t) [IsOpenImmersion j] [ConnectedSpace Y] (y : Y)

abbrev componentCenter : X := pullback.fst f t (j y)

omit [IsOpenImmersion j] in
private theorem range_in_changedComponent :
    Set.range j ⊆ Set.range (changedComponentInclusion f t (componentCenter f t j y)) := by
  rw [range_changedComponent]
  let q := j ≫ pullback.fst f t
  have h : _root_.IsPreconnected (Set.range q) := isPreconnected_range q.continuous
  rintro _ ⟨z, rfl⟩
  exact h.subset_connectedComponent ⟨y, rfl⟩ ⟨z, rfl⟩

/-- A connected open subscheme of a fibre lifts to the fibre of the arithmetic component
containing its image. -/
def liftIntoChangedComponent :
    Y ⟶ pullback (totalStructure f (componentCenter f t j y)) t :=
  IsOpenImmersion.lift (changedComponentInclusion f t (componentCenter f t j y)) j
    (range_in_changedComponent f t j y)

@[reassoc]
theorem liftIntoChangedComponent_fac :
    liftIntoChangedComponent f t j y ≫
      changedComponentInclusion f t (componentCenter f t j y) = j :=
  IsOpenImmersion.lift_fac _ _ _

instance liftIntoChangedComponent_open : IsOpenImmersion (liftIntoChangedComponent f t j y) := by
  have h : IsOpenImmersion (liftIntoChangedComponent f t j y ≫
      changedComponentInclusion f t (componentCenter f t j y)) := by
    rw [liftIntoChangedComponent_fac]
    infer_instance
  exact IsOpenImmersion.of_comp _ (changedComponentInclusion f t (componentCenter f t j y))

@[reassoc]
theorem liftIntoChangedComponent_over :
    liftIntoChangedComponent f t j y ≫ pullback.snd _ _ = j ≫ pullback.snd _ _ := by
  rw [← changedComponentInclusion_over f t (componentCenter f t j y), ← Category.assoc,
    liftIntoChangedComponent_fac]

end Lift

section Generic

variable (x : X)
local notation "K" => FractionRing R
local notation "g" => Spec.algebraMap R K

instance genericTotalComponent_nonempty :
    Nonempty (genericFiber R K (totalStructure f x)).left := by
  let s := totalStructure f x
  let _ : Smooth s := inferInstanceAs (Smooth (totalInclusion f x ≫ f))
  let p := genericPoint (Spec (.of R))
  have hr : IsOpen (Set.range s) := by rw [← Set.image_univ]; exact s.isOpenMap _ isOpen_univ
  have hnon : (Set.range s).Nonempty :=
    ⟨s ⟨x, mem_connectedComponent⟩, _, rfl⟩
  have hp : p ∈ Set.range s := (genericPoint_spec _).mem_open_set_iff hr |>.mpr (by simpa using hnon)
  rcases hp with ⟨v, hv⟩
  have hv' : v ∈ Set.range (genericFiberι R K s) := by
    rw [range_genericFiberι]
    exact hv
  obtain ⟨v', -⟩ := hv'
  exact ⟨v'⟩

instance genericTotalComponent_integral :
    IsIntegral (genericFiber R K (totalStructure f x)).left := by
  let _ := isOpenImmersion_genericFiberι R K (totalStructure f x)
  exact isIntegral_of_isOpenImmersion (genericFiberι R K (totalStructure f x))

/-- The generic component of the arithmetic component is a full component of the generic fibre. -/
theorem range_genericComponent (y : (genericFiber R K (totalStructure f x)).left) :
    Set.range (changedComponentInclusion f g x) =
      connectedComponent (changedComponentInclusion f g x y) := by
  let q := changedComponentInclusion f g x
  let _ : IsIntegral (pullback (totalStructure f x) g) := genericTotalComponent_integral f x
  have hpre : _root_.IsPreconnected (Set.range q) := isPreconnected_range q.continuous
  have hclopen : IsClopen (Set.range q) :=
    ⟨q.isClosedMap.isClosed_range, q.isOpenMap.isOpen_range⟩
  exact (hpre.subset_connectedComponent ⟨y, rfl⟩).antisymm
    (hclopen.connectedComponent_subset ⟨y, rfl⟩)

end Generic

#print axioms totalComponent_integral
#print axioms range_changedComponent
#print axioms liftIntoChangedComponent_over
#print axioms genericTotalComponent_integral
#print axioms range_genericComponent

end
end TheoremTwelve.ArithmeticFull
