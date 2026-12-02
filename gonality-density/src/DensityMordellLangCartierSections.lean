import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-!
# Loss of global sections under a Cartier cut

The same scheme-theoretic divisor can be used repeatedly to bound the
loss of sections when a positive twist is replaced by a negative twist.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Dimension of the actual space of sections of a line-bundle class. -/
def lineBundleSectionFinrank (a : LineBundleClass X) : ℕ :=
  LineBundleClass.lift (fun L => Module.finrank k (Cohomology L.obj 0))
    (fun _ _ ⟨e⟩ => finrank_cohomology_congr k e 0) a

@[simp]
theorem lineBundleSectionFinrank_mk (L : InvertibleSheaf X) :
    lineBundleSectionFinrank k (LineBundleClass.mk L) = Module.finrank k (Cohomology L.obj 0) :=
  LineBundleClass.lift_mk L

private theorem sectionFinrank_middle_le_of_shortExact {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [FiniteDimensional k (Cohomology S.X₂ 0)]
    [FiniteDimensional k (Cohomology S.X₃ 0)] :
    Module.finrank k (Cohomology S.X₂ 0) ≤
      Module.finrank k (Cohomology S.X₁ 0) + Module.finrank k (Cohomology S.X₃ 0) := by
  let f := cohomologyMapBaseLinear k X S.f 0
  let g := cohomologyMapBaseLinear k X S.g 0
  have hf : Function.Injective f := by
    have := hS.mono_f
    simpa only [f, coe_cohomologyMapBaseLinear] using cohomologyMap_injective S.f
  have hfg : Function.Exact f g := by
    simpa only [f, g, coe_cohomologyMapBaseLinear] using exact_cohomologyMap_cohomologyMap hS 0
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf] at h
  have hg : Module.finrank k g.range ≤ Module.finrank k (Cohomology S.X₃ 0) :=
    Submodule.finrank_le _
  omega

set_option backward.isDefEq.respectTransparency false in
/-- Imposing vanishing on the entire Cartier subscheme costs at most
the dimension of the space of sections on that subscheme. -/
theorem lineBundleSectionFinrank_le_of_cartier [X.IsProjectiveOver k]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (a : LineBundleClass X) :
    lineBundleSectionFinrank k a ≤
      lineBundleSectionFinrank k (a * LineBundleClass.mk hI.toInvertibleSheaf) +
        lineBundleSectionFinrank k (LineBundleClass.pullback I.subschemeι a) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let S := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have hY : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have hMiddle : FiniteDimensional k (Cohomology S.X₂ 0) :=
    (finiteDimensional_cohomology_congr k (ρ_ E.obj) 0).mpr
      (inferInstanceAs (FiniteDimensional k (Cohomology L.obj 0)))
  have hLast : FiniteDimensional k (Cohomology S.X₃ 0) :=
    (I.finiteDimensional_cohomology_tensor_pushforwardSubscheme_iff k E 0).mpr inferInstance
  have h := sectionFinrank_middle_le_of_shortExact k hS
  change Module.finrank k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 0) ≤
    Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 0) +
      Module.finrank k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0) at h
  rw [finrank_cohomology_congr k (ρ_ E.obj) 0,
    finrank_cohomology_congr k (I.tensorPushforwardSubschemeIso E) 0,
    Scheme.Hom.finrank_cohomology_pushforward] at h
  have e₁ : (L.tensorProduct hI.toInvertibleSheaf).obj ≅ L.obj ⊗ I.sheaf :=
    InvertibleSheaf.tensorProductObjIso _ _ ≪≫
      whiskerLeftIso _ (eqToIso hI.toInvertibleSheaf_obj)
  have e₂ : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj ≅
      ((InvertibleSheaf.pullback I.subschemeι).obj L).obj :=
    eqToIso (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj I.subschemeι L)
  change Module.finrank k (Cohomology L.obj 0) ≤
    Module.finrank k (Cohomology (L.obj ⊗ I.sheaf) 0) +
      Module.finrank k (Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj 0) at h
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk]
  simpa only [lineBundleSectionFinrank_mk, finrank_cohomology_congr k e₁ 0,
    ← finrank_cohomology_congr k e₂ 0] using h

set_option backward.isDefEq.respectTransparency false in
/-- Iteration bounds the total loss by a sum of dimensions on the same
Cartier subscheme at the successive twists. -/
theorem lineBundleSectionFinrank_le_add_sum_cartier [X.IsProjectiveOver k]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (a : LineBundleClass X) (n : ℕ) :
    let c := LineBundleClass.mk hI.toInvertibleSheaf
    lineBundleSectionFinrank k a ≤ lineBundleSectionFinrank k (a * c ^ n) +
      ∑ j ∈ Finset.range n, lineBundleSectionFinrank k
        (LineBundleClass.pullback I.subschemeι (a * c ^ j)) := by
  let c := LineBundleClass.mk hI.toInvertibleSheaf
  change lineBundleSectionFinrank k a ≤ lineBundleSectionFinrank k (a * c ^ n) +
    ∑ j ∈ Finset.range n, lineBundleSectionFinrank k
      (LineBundleClass.pullback I.subschemeι (a * c ^ j))
  induction n with
  | zero => simp
  | succ n ih =>
    have hStep := lineBundleSectionFinrank_le_of_cartier k I hI (a * c ^ n)
    change lineBundleSectionFinrank k (a * c ^ n) ≤
      lineBundleSectionFinrank k ((a * c ^ n) * c) +
      lineBundleSectionFinrank k (LineBundleClass.pullback I.subschemeι (a * c ^ n)) at hStep
    rw [mul_assoc, ← pow_succ] at hStep
    simp only [Finset.sum_range_succ]
    omega

end
end GonalityDensity

#print axioms GonalityDensity.lineBundleSectionFinrank_le_of_cartier
#print axioms GonalityDensity.lineBundleSectionFinrank_le_add_sum_cartier
