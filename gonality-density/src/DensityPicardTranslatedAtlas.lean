import DensityPicardCanonicalChartOpen
import DensityPicardSmoothChartGluing
import DensityPicardDivisorSmooth
import DensityPicardGeometricDivisorEffectivity
import DensityPicardEffectiveDescent

/-!
# Degree-zero Picard charts translated by actual relative divisors

A chosen degree-genus divisor lets the proper divisor scheme map to
degree zero. Further degree-genus divisors translate the nonspecial
open chart. A covering criterion on the proper divisor scheme then
gives the relative degree-zero representative and its universal section.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "W_D" => nonspecialDegreeDivisorOpen π r
local notation "H_W" => Over.mk (Scheme.Opens.ι W_D ≫ Over.hom H)
local notation "Pic" => relativePicardFppfSheaf f
local notation "P" n => relativePicardDegreeFppfSubfunctor f n
local notation "F" => Subfunctor.toFunctor (P 0)

variable {B : Scheme.{u}} (b : B ⟶ Spec (.of R))

local notation "H_B" => Functor.obj (Over.pullback b) H
local notation "W_B" => Functor.obj (Over.pullback b) H_W
local notation "F_B" => Functor.op (Over.map b) ⋙ F
local notation "D_B" => Functor.obj (Subfunctor.toFunctor (relativeEffectiveCartierDegreeSubfunctor f d))
  (op (Over.mk b))

/-- A test over the new base, viewed as a morphism to that base in the
original over category. -/
def relativeTestToBase (T : Over B) : (Over.map b).obj T ⟶ Over.mk b :=
  Over.homMk T.hom rfl

omit [IsNoetherianRing R] in
@[simp]
theorem relativeTestToBase_comp {T V : Over B} (a : T ⟶ V) :
    (Over.map b).map a ≫ relativeTestToBase b V = relativeTestToBase b T :=
  Over.OverMorphism.ext (Over.w a)

/-- The restriction to a test of a divisor class on the base. -/
def divisorBasePicardClass (D : D_B) (T : Over B) :
    (Pic).obj.obj (op ((Over.map b).obj T)) :=
  (Pic).obj.map (relativeTestToBase b T).op (effectiveDivisorPicardClass f D)

omit [IsNoetherianRing R] in
theorem divisorBasePicardClass_mem_degree (D : D_B) (T : Over B) :
    divisorBasePicardClass b D T ∈ (P d).obj (op ((Over.map b).obj T)) :=
  (P d).map (relativeTestToBase b T).op (effectiveDivisorPicardClass_mem_degree f D)

omit [IsNoetherianRing R] [GeometricallyIntegral (C ↘ Spec (.of R))] in
@[simp]
theorem divisorBasePicardClass_map (D : D_B) {T V : Over B} (a : T ⟶ V) :
    (Pic).obj.map ((Over.map b).map a).op (divisorBasePicardClass b D V) =
      divisorBasePicardClass b D T := by
  rw [divisorBasePicardClass, divisorBasePicardClass, ← Functor.map_comp_apply, ← op_comp,
    relativeTestToBase_comp]

/-- The underlying relative Picard class of a section of a degree component. -/
abbrev picardDegreeClassVal {T : Over S} {n : ℤ} (z : (P n).toFunctor.obj (op T)) :
    (Pic).obj.obj (op T) := z.val

set_option backward.isDefEq.respectTransparency false in
/-- A divisor class on a test, translated to degree zero by a divisor on the base. -/
def translatedDivisorClass (D : D_B) (T : Over B)
    (z : (P d).toFunctor.obj (op ((Over.map b).obj T))) : (F_B).obj (op T) := by
  have hz : picardDegreeClassVal z ∈ (P d).obj (op ((Over.map b).obj T)) := z.property
  have h : picardDegreeClassVal z - divisorBasePicardClass b D T ∈
      (P 0).obj (op ((Over.map b).obj T)) := by
    simpa only [sub_self] using sub_mem_relativePicardDegreeFppfSubfunctor_obj f hz
      (divisorBasePicardClass_mem_degree b D T)
  exact (⟨_, h⟩ : (P 0).toFunctor.obj (op ((Over.map b).obj T)))

set_option backward.isDefEq.respectTransparency false in
/-- The incidence class of the nonspecial chart, translated by a divisor
on the new base. -/
def translatedNonspecialChartClass (D : D_B) : (F_B).obj (op W_B) :=
  by
    let a : (Over.map b).obj W_B ⟶ H_W := (Over.mapPullbackAdj b).counit.app H_W
    have h : nonspecialDegreeDivisorOpen_class π r ∈ (P d).obj (op H_W) :=
      effectiveDivisorPicardClass_mem_degree f _
    exact translatedDivisorClass b D W_B
      ⟨(Pic).obj.map a.op (nonspecialDegreeDivisorOpen_class π r), (P d).map a.op h⟩

set_option backward.isDefEq.respectTransparency false in
private theorem translatedNonspecialChartClass_val_map (D : D_B) {T : Over B} (a : T ⟶ W_B) :
    picardDegreeClassVal ((F_B).map a.op (translatedNonspecialChartClass π r b D)) =
      (Pic).obj.map (((Over.mapPullbackAdj b).homEquiv T H_W).symm a).op
        (nonspecialDegreeDivisorOpen_class π r) - divisorBasePicardClass b D T := by
  let c : (Over.map b).obj W_B ⟶ H_W := (Over.mapPullbackAdj b).counit.app H_W
  change (Pic).obj.map ((Over.map b).map a).op
    ((Pic).obj.map c.op (nonspecialDegreeDivisorOpen_class π r) - divisorBasePicardClass b D W_B) = _
  rw [map_sub, divisorBasePicardClass_map, ← Functor.map_comp_apply, ← op_comp,
    Adjunction.homEquiv_counit]

set_option backward.isDefEq.respectTransparency false in
/-- The translated chart distinguishes points valued in all tests. -/
theorem translatedNonspecialChartClass_injective (D : D_B) (T : Over B) :
    Function.Injective (fun a : T ⟶ W_B ↦ (F_B).map a.op (translatedNonspecialChartClass π r b D)) := by
  intro a a' h
  have h' := congrArg (fun z : (F_B).obj (op T) ↦ picardDegreeClassVal z) h
  rw [translatedNonspecialChartClass_val_map π r b D a,
    translatedNonspecialChartClass_val_map π r b D a'] at h'
  exact ((Over.mapPullbackAdj b).homEquiv T H_W).symm.injective
    (nonspecialDegreeDivisorOpen_class_injective π r (sub_left_injective h'))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The points of a test that lift to the translated chart make up the
canonical nonspecial open of the class after adding the base divisor. -/
theorem translatedNonspecialChartClass_range_iff
    (hd : ∀ s : S, residueFibreGenus f s = d) (D : D_B)
    {T V : Over B} (z : (F_B).obj (op T)) (g : V ⟶ T) :
    (∃ a : V ⟶ W_B, (F_B).map a.op (translatedNonspecialChartClass π r b D) = (F_B).map g.op z) ↔
      Set.range g.left ⊆
        ((show T.left.Opens from nonspecialPicardClassOpen π r hd
          (picardDegreeClassVal z + divisorBasePicardClass b D T)) : Set T.left) := by
  refine Iff.trans ?_ (nonspecialPicardClassOpen_range_iff π r hd
    (picardDegreeClassVal z + divisorBasePicardClass b D T) ((Over.map b).map g))
  let E := (Over.mapPullbackAdj b).homEquiv V H_W
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨E.symm a, ?_⟩
    have h := congrArg (fun z : (F_B).obj (op V) ↦ picardDegreeClassVal z) ha
    rw [translatedNonspecialChartClass_val_map] at h
    change _ = (Pic).obj.map ((Over.map b).map g).op (picardDegreeClassVal z) at h
    rw [map_add, divisorBasePicardClass_map]
    exact sub_eq_iff_eq_add.mp h
  · rintro ⟨a, ha⟩
    refine ⟨E a, Subtype.ext ?_⟩
    change picardDegreeClassVal ((F_B).map (E a).op (translatedNonspecialChartClass π r b D)) =
      picardDegreeClassVal ((F_B).map g.op z)
    rw [translatedNonspecialChartClass_val_map]
    change (Pic).obj.map (E.symm (E a)).op _ - _ =
      (Pic).obj.map ((Over.map b).map g).op (picardDegreeClassVal z)
    rw [Equiv.symm_apply_apply, ha, map_add, divisorBasePicardClass_map, add_sub_cancel_right]

set_option backward.isDefEq.respectTransparency false in
/-- The universal degree-genus divisor on the proper divisor scheme,
viewed over the new base and translated to degree zero. -/
def translatedUniversalDivisorClass (D : D_B) : (F_B).obj (op H_B) :=
  translatedDivisorClass b D H_B
    ⟨effectiveDivisorPicardClass f (r.homEquiv ((Over.mapPullbackAdj b).counit.app H)),
      effectiveDivisorPicardClass_mem_degree f _⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
omit [IsNoetherianRing R] in
/-- Its geometric points surject onto degree zero, by effectivity in
the genus degree. -/
theorem translatedUniversalDivisorClass_geometricallySurjective
    (hd : ∀ s : S, residueFibreGenus f s = d) (D : D_B) (K : Type u) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ B) (z : (F_B).obj (op (Over.mk s))) :
    ∃ a : Over.mk s ⟶ H_B,
      (F_B).map a.op (translatedUniversalDivisorClass r b D) = z := by
  let T := Over.mk s
  let z' := picardDegreeClassVal z + divisorBasePicardClass b D T
  have hz : picardDegreeClassVal z ∈ (P 0).obj (op ((Over.map b).obj T)) := z.property
  have hz' : z' ∈ (P d).obj (op ((Over.map b).obj T)) := by
    simpa only [z', zero_add] using add_mem_relativePicardDegreeFppfSubfunctor_obj f hz
      (divisorBasePicardClass_mem_degree b D T)
  obtain ⟨Q, hQ⟩ := exists_effectiveDivisor_of_geometric_picardDegree (s ≫ b) (hd _).le z' hz'
  let Q' : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op ((Over.map b).obj T)) := Q
  have hQ' : effectiveDivisorPicardClass f Q' = z' := hQ
  let a : (Over.map b).obj T ⟶ H := r.homEquiv.symm Q'
  let E := (Over.mapPullbackAdj b).homEquiv T H
  let c : (Over.map b).obj H_B ⟶ H := (Over.mapPullbackAdj b).counit.app H
  refine ⟨E a, Subtype.ext ?_⟩
  change (Pic).obj.map ((Over.map b).map (E a)).op
    (effectiveDivisorPicardClass f (r.homEquiv c) - divisorBasePicardClass b D H_B) =
      picardDegreeClassVal z
  have hcomp : (Over.map b).map (E a) ≫ c = a :=
    ((Over.mapPullbackAdj b).homEquiv_counit T H (E a)).symm.trans (E.symm_apply_apply a)
  have ha : r.homEquiv a = Q' := Equiv.apply_symm_apply _ _
  rw [map_sub, divisorBasePicardClass_map, effectiveDivisorPicardClass_map, ← r.homEquiv_comp,
    hcomp, ha, hQ']
  exact add_sub_cancel_right _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- If actual translated nonspecial charts cover the degree-genus proper
divisor scheme, the restriction of degree-zero Picard is represented
by a smooth scheme with its universal class. -/
theorem exists_smooth_picardZeroRestriction_of_translatedNonspecial_cover
    {ι : Type u} (hd : ∀ s : S, residueFibreGenus f s = d)
    (D : D_B) (E : ι → D_B)
    (hcover : (⨆ i, nonspecialPicardClassOpen π r hd
      (picardDegreeClassVal (translatedUniversalDivisorClass r b D) +
        divisorBasePicardClass b (E i) H_B)) = ⊤) :
    ∃ (A : Over B) (_ : (F_B).RepresentableBy A), Smooth A.hom := by
  let W := W_B
  let G := F_B
  let v := translatedUniversalDivisorClass r b D
  let e (i : ι) := translatedNonspecialChartClass π r b (E i)
  have hG : Presieve.IsSheaf (Scheme.zariskiTopology.over B) G := by
    apply (Over.map b).op_comp_isSheaf_of_isSheaf_type (Scheme.zariskiTopology.over B)
      (K := Scheme.zariskiTopology.over S)
    apply Presieve.isSheaf_of_le _ ?_ (isSheaf_relativePicardDegreeFppfSubfunctor f 0)
    exact GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology _
  have hmono (i : ι) (T : Over B) := translatedNonspecialChartClass_injective π r b (E i) T
  have hopen (i : ι) (T : Over B) (z : G.obj (op T)) : ∃ U : T.left.Opens,
      ∀ {V : Over B} (g : V ⟶ T),
        (∃ a : V ⟶ W, G.map a.op (e i) = G.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left) :=
    ⟨_, fun {V} g ↦ translatedNonspecialChartClass_range_iff π r b hd (E i) z g⟩
  have hgeom (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B)
      (z : G.obj (op (Over.mk s))) : ∃ (i : ι) (a : Over.mk s ⟶ W), G.map a.op (e i) = z := by
    obtain ⟨a, ha⟩ := translatedUniversalDivisorClass_geometricallySurjective r b hd D K s z
    have hw : a.left (default : Spec (.of K)) ∈ (⨆ i, nonspecialPicardClassOpen π r hd
        (picardDegreeClassVal v + divisorBasePicardClass b (E i) H_B)) := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hw
    have hsub : Set.range a.left ⊆ ((show (H_B).left.Opens from nonspecialPicardClassOpen π r hd
        (picardDegreeClassVal v + divisorBasePicardClass b (E i) H_B)) : Set (H_B).left) := by
      rintro _ ⟨x, rfl⟩
      have hx : x = (default : Spec (.of K)) :=
        @Subsingleton.elim ↥(Spec (.of K)) inferInstance x _
      rw [hx]
      exact hi
    obtain ⟨c, hc⟩ := (translatedNonspecialChartClass_range_iff π r b hd (E i) v a).mpr hsub
    exact ⟨i, c, hc.trans ha⟩
  obtain ⟨A, ⟨rA⟩⟩ := isRepresentable_over_of_open_scheme_charts_geometric e hG hmono hopen hgeom
  have : Smooth H.hom := smooth_singleDegreeDivisorRepresentative f
    (degreeDivisor_isRepresentable_of_finite_to_projectiveLine π) d r
  have : Smooth W.hom := by
    change Smooth (pullback.snd ((W_D).ι ≫ H.hom) b)
    infer_instance
  have : ∀ _ : ι, Smooth W.hom := fun _ ↦ inferInstance
  exact ⟨A, rA, smooth_of_representableBy_open_scheme_charts_geometric rA e hmono hopen hgeom⟩

#print axioms divisorBasePicardClass_map
#print axioms translatedNonspecialChartClass
#print axioms translatedNonspecialChartClass_injective
#print axioms translatedNonspecialChartClass_range_iff
#print axioms translatedUniversalDivisorClass_geometricallySurjective
#print axioms exists_smooth_picardZeroRestriction_of_translatedNonspecial_cover

end
end GonalityDensity
