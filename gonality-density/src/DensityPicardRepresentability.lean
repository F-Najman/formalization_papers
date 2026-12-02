import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor

/-!
# Picard component representability from a degree class
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {d : ℤ}

private abbrev Pic (f : X ⟶ S) := relativePicardFppfSheaf f

private abbrev PicOfDegree (f : X ⟶ S) (d : ℤ) :=
  (relativePicardDegreeFppfSubfunctor f d).toFunctor

variable (a : (PicOfDegree f d).obj (op (Over.mk (𝟙 S))))

private def picardClassOn (T : (Over S)ᵒᵖ) : (Pic f).obj.obj T :=
  (Pic f).obj.map (Over.mkIdTerminal.from T.unop).op a.val

omit [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
private theorem picardClassOn_mem (T : (Over S)ᵒᵖ) :
    picardClassOn f a T ∈ (relativePicardDegreeFppfSubfunctor f d).obj T :=
  (relativePicardDegreeFppfSubfunctor f d).map (Over.mkIdTerminal.from T.unop).op a.property

omit [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
private theorem picardClassOn_map {T U : (Over S)ᵒᵖ} (t : T ⟶ U) :
    (Pic f).obj.map t (picardClassOn f a T) = picardClassOn f a U := by
  have h : t.unop ≫ Over.mkIdTerminal.from T.unop = Over.mkIdTerminal.from U.unop :=
    Over.mkIdTerminal.hom_ext _ _
  have hop : (Over.mkIdTerminal.from T.unop).op ≫ t = (Over.mkIdTerminal.from U.unop).op :=
    congrArg Quiver.Hom.op h
  simp only [picardClassOn, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hop]

private def picardDegreeTwistEquiv (T : (Over S)ᵒᵖ) :
    (PicOfDegree f 0).obj T ≃ (PicOfDegree f d).obj T where
  toFun x := ⟨(show (Pic f).obj.obj T from x.val) + picardClassOn f a T, by
    simpa only [zero_add] using add_mem_relativePicardDegreeFppfSubfunctor_obj f
      x.property (picardClassOn_mem f a T)⟩
  invFun x := ⟨(show (Pic f).obj.obj T from x.val) + -picardClassOn f a T, by
    simpa only [add_neg_cancel] using add_mem_relativePicardDegreeFppfSubfunctor_obj f x.property
      (neg_mem_relativePicardDegreeFppfSubfunctor_obj f (picardClassOn_mem f a T))⟩
  left_inv x := Subtype.ext (add_neg_cancel_right (show (Pic f).obj.obj T from x.val) _)
  right_inv x := Subtype.ext (neg_add_cancel_right (show (Pic f).obj.obj T from x.val) _)

/-- Translation by a Picard class over the base identifies the whole degree component
with the degree-zero functor, on all relative test schemes. -/
def picardDegreeTwistIso :
    (relativePicardDegreeFppfSubfunctor f 0).toFunctor ≅
      (relativePicardDegreeFppfSubfunctor f d).toFunctor :=
  NatIso.ofComponents (fun T ↦ (picardDegreeTwistEquiv f a T).toIso) (by
    intro T U t
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (Pic f).obj.map t x.val + picardClassOn f a U =
      (Pic f).obj.map t ((show (Pic f).obj.obj T from x.val) + picardClassOn f a T)
    rw [map_add, picardClassOn_map])

/-- A representative of the degree-zero Picard functor also represents the degree-`d`
part, after translating by a supplied degree-`d` section over the base. -/
def picardDegreeRepresentableByOfClass {J : Over S}
    (r : ((relativePicardDegreeFppfSubfunctor f 0).toFunctor).RepresentableBy J) :
    ((relativePicardDegreeFppfSubfunctor f d).toFunctor).RepresentableBy J :=
  r.ofIso (picardDegreeTwistIso f a)

omit a in
/-- A section of the relative curve supplies a degree-`d` Picard class over the base
for every integer `d`. -/
theorem nonempty_relativePicardDegreeOfSection (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) (d : ℤ) :
    Nonempty ((relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op (Over.mk (𝟙 S)))) := by
  obtain ⟨x, hx⟩ := relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty f d
  let b : Over.mk (𝟙 S) ⟶ Over.mk f := Over.homMk s hs
  exact ⟨(PicOfDegree f d).map b.op ⟨x, hx⟩⟩

/-- For a pointed curve, a single Picard scheme in degree zero gives representatives
in all degrees. Each such representation uses the same underlying scheme over the base. -/
theorem hasPicardComponent_of_section (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) (d : ℤ)
    [HasPicardComponent f 0] : HasPicardComponent f d := by
  obtain ⟨b⟩ := nonempty_relativePicardDegreeOfSection f s hs d
  exact (picardDegreeRepresentableByOfClass f b (picardComponentRepresentableBy f 0)).isRepresentable

include a in
/-- The actual degree component is proper when the neutral component is proper
and the specified degree has a class over the base. -/
theorem isProper_picardComponent_of_relativeDegreeClass
    [HasPicardComponent f 0] [HasPicardComponent f d]
    [IsProper (picardComponent f 0).hom] : IsProper (picardComponent f d).hom := by
  let e := (picardComponentRepresentableBy f d).uniqueUpToIso
    (picardDegreeRepresentableByOfClass f a (picardComponentRepresentableBy f 0))
  rw [← Over.w e.hom]
  infer_instance

omit a in
/-- For a pointed smooth proper curve, all represented Picard degree components
inherit properness from the degree-zero component. -/
theorem isProper_picardComponent_of_section
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) [HasPicardComponent f 0] [HasPicardComponent f d]
    [IsProper (picardComponent f 0).hom] : IsProper (picardComponent f d).hom := by
  obtain ⟨b⟩ := nonempty_relativePicardDegreeOfSection f s hs d
  exact isProper_picardComponent_of_relativeDegreeClass f b

#print axioms picardDegreeTwistIso
#print axioms nonempty_relativePicardDegreeOfSection
#print axioms hasPicardComponent_of_section
#print axioms isProper_picardComponent_of_section

end

end GonalityDensity
