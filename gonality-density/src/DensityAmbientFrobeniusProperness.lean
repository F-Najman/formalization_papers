import DensityAtThreeIntersection
import DensityAmbientComponentProperness
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Proper intersection from the finiteness of horizontal fibres

A reduced divisor finite over the parameter cannot support an orbit of
field-valued points which projects to the generic point of the curve while
each step increases the degree on that curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u

/-- A finite scheme over a field has only finitely many rational sections. -/
theorem finite_sections_of_isFinite {L : Type u} [Field L] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of L)) [IsFinite f] :
    Finite {s : Spec (.of L) ⟶ X // s ≫ f = 𝟙 _} := by
  let o := IsLocalRing.closedPoint L
  have hf : Finite (f ⁻¹' ({o} : Set (Spec (.of L))) : Set X) := f.finite_preimage_singleton o
  let ev (s : {s : Spec (.of L) ⟶ X // s ≫ f = 𝟙 _}) :
      f ⁻¹' ({o} : Set (Spec (.of L))) :=
    ⟨s.val o, Set.mem_singleton_iff.mpr (section_apply s.property o)⟩
  apply Finite.of_injective ev
  intro s t hst
  apply Subtype.ext
  exact (comp_eq_comp_iff_of_section s.property t.property (𝟙 _) o).mpr
    (congrArg Subtype.val hst) |> fun h ↦ by simpa only [Category.id_comp] using h

/-- Field-valued lifts of a point along a finite morphism form a finite set. -/
theorem finite_point_lifts_of_isFinite {L : Type u} [Field L] {X A : Scheme.{u}}
    (f : X ⟶ A) [IsFinite f] (a : Spec (.of L) ⟶ A) :
    Finite {s : Spec (.of L) ⟶ X // s ≫ f = a} := by
  have := finite_sections_of_isFinite (pullback.snd f a)
  let intoFibre (s : {s : Spec (.of L) ⟶ X // s ≫ f = a}) :
      {s : Spec (.of L) ⟶ pullback f a // s ≫ pullback.snd f a = 𝟙 _} :=
    ⟨pullback.lift s.val (𝟙 _) (by simpa only [Category.id_comp] using s.property), by simp⟩
  apply Finite.of_injective intoFibre
  intro s t heq
  apply Subtype.ext
  simpa only [intoFibre, pullback.lift_fst] using
    congrArg (fun x ↦ x.val ≫ pullback.fst f a) heq

/-- A map from a field whose point lands in a closed subscheme factors through it. -/
private theorem factors_through_ideal_of_mem_support {L : Type u} [Field L] {X : Scheme.{u}}
    (I : X.IdealSheafData) (t : Spec (.of L) ⟶ X)
    (ht : t (IsLocalRing.closedPoint L) ∈ (I.support : Set X)) :
    ∃ s : Spec (.of L) ⟶ I.subscheme, s ≫ I.subschemeι = t := by
  have h : I.subschemeι.ker ≤ t.ker := by
    rw [I.ker_subschemeι]
    apply (le_support_iff_le_vanishingIdeal.mp le_rfl).trans
    apply vanishingIdeal_le_ker_of_range_subset
    rintro _ ⟨z, rfl⟩
    rwa [show z = IsLocalRing.closedPoint L from Subsingleton.elim _ _]
  exact ⟨IsClosedImmersion.lift I.subschemeι t h, IsClosedImmersion.lift_fac _ _ _⟩

private theorem isDominant_fieldPoint_of_generic {L : Type u} [Field L] {C : Scheme.{u}}
    [IsIntegral C] (t : Spec (.of L) ⟶ C) (h : t (IsLocalRing.closedPoint L) = genericPoint C) :
    IsDominant t := by
  rw [isDominant_iff]
  apply Dense.mono (s₁ := {genericPoint C})
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨_, h⟩
  · exact dense_iff_closure_eq.mpr (genericPoint_closure C)

/-- For a finite family dominating an integral curve, one cannot repeatedly move a point
within its parameter fibre by curve morphisms of the same degree greater than one. -/
theorem not_exists_horizontal_steps_of_isFinite {X C A S : Scheme.{u}} [IsIntegral C]
    (c : X ⟶ C) (a : X ⟶ A) (k : C ⟶ S) [IsSeparated k] (I : X.IdealSheafData)
    [IsFinite (I.subschemeι ≫ a)] (q : ℕ) (hq : 1 < q)
    (hx : ∃ z : I.subscheme, c (I.subschemeι z) = genericPoint C)
    (hstep : ∀ x ∈ (I.support : Set X), ∃ (v : X ⟶ X) (w : C ⟶ C),
      ∃ (_ : IsDominant w), w.toRationalMap.topologicalDegree = q ∧
        v ≫ a = a ∧ v ≫ c = c ≫ w ∧ w ≫ k = k ∧ v x ∈ (I.support : Set X)) :
    False := by
  classical
  obtain ⟨z, hz⟩ := hx
  let L : Type u := I.subscheme.residueField z
  let t₀ : Spec (.of L) ⟶ I.subscheme := I.subscheme.fromSpecResidueField z
  let o : Spec (.of L) := IsLocalRing.closedPoint L
  let p := t₀ ≫ I.subschemeι ≫ a
  let T := {t : Spec (.of L) ⟶ I.subscheme //
    t ≫ I.subschemeι ≫ a = p ∧ c (I.subschemeι (t o)) = genericPoint C}
  let Lift := {s : Spec (.of L) ⟶ I.subscheme // s ≫ I.subschemeι ≫ a = p}
  have : Finite Lift := finite_point_lifts_of_isFinite (I.subschemeι ≫ a) p
  have : Finite T := Finite.of_injective
    (fun t : T ↦ (⟨t.val, t.property.1⟩ : Lift)) (fun _ _ h ↦
      Subtype.ext (congrArg (fun v : Lift ↦ v.val) h))
  let start : T := ⟨t₀, rfl, by
    change c (I.subschemeι (I.subscheme.fromSpecResidueField z o)) = _
    rwa [fromSpecResidueField_apply]⟩
  let toCurve (t : T) := t.val ≫ I.subschemeι ≫ c
  have startGen : toCurve start o = genericPoint C := by
    change c (I.subschemeι (start.val o)) = _
    exact start.property.2
  have steps (t : T) : ∃ (n : T) (w : C ⟶ C), ∃ (_ : IsDominant w),
      w.toRationalMap.topologicalDegree = q ∧ w ≫ k = k ∧
        toCurve n = toCurve t ≫ w := by
    obtain ⟨v, w, hwDom, hwDeg, hva, hvc, hwk, hIn⟩ :=
      hstep (I.subschemeι (t.val o)) (I.range_subschemeι ▸ Set.mem_range_self _)
    obtain ⟨n, hn⟩ := factors_through_ideal_of_mem_support I (t.val ≫ I.subschemeι ≫ v) (by
      change v (I.subschemeι (t.val o)) ∈ (I.support : Set X)
      exact hIn)
    have hnA : n ≫ I.subschemeι ≫ a = p := by
      rw [← Category.assoc, hn, Category.assoc t.val, Category.assoc I.subschemeι, hva]
      exact t.property.1
    have hnC : n ≫ I.subschemeι ≫ c = toCurve t ≫ w := by
      rw [← Category.assoc, hn, Category.assoc t.val, Category.assoc I.subschemeι, hvc]
      simp only [toCurve, Category.assoc]
    have hnGen : c (I.subschemeι (n o)) = genericPoint C := by
      change (n ≫ I.subschemeι ≫ c) o = _
      rw [hnC, Hom.comp_apply]
      have ht : toCurve t o = genericPoint C := t.property.2
      rw [ht, isDominant_iff_genericPoint_eq.mp hwDom]
    exact ⟨⟨n, hnA, hnGen⟩, w, hwDom, hwDeg, hwk, hnC⟩
  choose next w hwDom hwDeg hwOver hwComp using steps
  let orbit (n : ℕ) : T := Nat.rec start (fun _ t ↦ next t) n
  let maps (n : ℕ) : C ⟶ C := Nat.rec (𝟙 C) (fun m f ↦ f ≫ w (orbit m)) n
  have mapsZero : maps 0 = 𝟙 C := rfl
  have mapsSucc (n : ℕ) : maps (n + 1) = maps n ≫ w (orbit n) := rfl
  have orbitZero : orbit 0 = start := rfl
  have orbitSucc (n : ℕ) : orbit (n + 1) = next (orbit n) := rfl
  have hDom (n : ℕ) : IsDominant (maps n) := by
    induction n with
    | zero => rw [mapsZero]; infer_instance
    | succ n ih =>
      have hd : IsDominant (w (orbit n)) := hwDom (orbit n)
      have hm : IsDominant (maps n) := ih
      rw [mapsSucc]
      exact IsDominant.mk (((isDominant_iff _).mp hd).comp
        ((isDominant_iff _).mp hm) (w (orbit n)).continuous)
  have hOver (n : ℕ) : maps n ≫ k = k := by
    induction n with
    | zero => rw [mapsZero, Category.id_comp]
    | succ n ih => rw [mapsSucc, Category.assoc, hwOver, ih]
  let degree (f : C ⟶ C) (hf : IsDominant f) : ℕ := f.toRationalMap.topologicalDegree
  have degCongr {f g : C ⟶ C} (h : f = g) (hf : IsDominant f) (hg : IsDominant g) :
      degree f hf = degree g hg := by
    subst g
    rfl
  have degComp (f g : C ⟶ C) (hf : IsDominant f) (hg : IsDominant g)
      (hfg : IsDominant (f ≫ g)) :
      degree (f ≫ g) hfg = degree f hf * degree g hg :=
    Scheme.Hom.topologicalDegree_comp f g
  have idDeg : degree (𝟙 C) inferInstance = 1 := by
    dsimp only [degree]
    rw [Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank _ (genericPoint C),
      Scheme.Hom.finrank_eq_one_of_isIso]
    rfl
  have hdeg (n : ℕ) : degree (maps n) (hDom n) = q ^ n := by
    induction n with
    | zero =>
      exact (degCongr mapsZero (hDom 0) inferInstance).trans (idDeg.trans (pow_zero q).symm)
    | succ n ih =>
      have hcomp : IsDominant (maps n ≫ w (orbit n)) := mapsSucc n ▸ hDom (n + 1)
      calc
        degree (maps (n + 1)) (hDom (n + 1)) = degree _ hcomp :=
          degCongr (mapsSucc n) (hDom (n + 1)) hcomp
        _ = degree (maps n) (hDom n) * degree (w (orbit n)) (hwDom (orbit n)) :=
          degComp (maps n) (w (orbit n)) (hDom n) (hwDom (orbit n)) hcomp
        _ = q ^ (n + 1) := by
          rw [ih, show degree (w (orbit n)) (hwDom (orbit n)) = q from hwDeg _, pow_succ]
  have htrace (n : ℕ) : toCurve (orbit n) = toCurve start ≫ maps n := by
    induction n with
    | zero => rw [orbitZero, mapsZero, Category.comp_id]
    | succ n ih => rw [orbitSucc, mapsSucc, hwComp, ih, Category.assoc]
  obtain ⟨m, n, heq, hne⟩ := Function.not_injective_iff.mp
    (not_injective_infinite_finite orbit)
  have h := congrArg toCurve heq
  rw [htrace m, htrace n] at h
  have : IsDominant (toCurve start) := isDominant_fieldPoint_of_generic _ startGen
  have : IsSchemeTheoreticallyDominant (toCurve start) := .of_isDominant _
  have hmap : maps m = maps n :=
    ext_of_isSchemeTheoreticallyDominant _ k ((hOver m).trans (hOver n).symm) h
  have hdegrees := degCongr hmap (hDom m) (hDom n)
  rw [hdeg m, hdeg n] at hdegrees
  exact hne ((pow_right_strictMono₀ hq).injective hdegrees)

/-- A homeomorphism preserving the support of a closed subscheme permutes the
irreducible components of that subscheme, viewed in the ambient space. -/
theorem image_mem_ambientDivisorComponents {X : Scheme.{u}} (I : X.IdealSheafData)
    (e : X ≃ₜ X) (he : ∀ x, x ∈ (I.support : Set X) ↔ e x ∈ (I.support : Set X))
    {W : Set X} (hW : W ∈ ambientDivisorComponents I) :
    e '' W ∈ ambientDivisorComponents I := by
  obtain ⟨V, hV, rfl⟩ := hW
  let i := I.subschemeι
  let r : I.subscheme ≃ₜ (I.support : Set X) :=
    i.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr I.range_subschemeι)
  let g := r.trans ((e.subtype he).trans r.symm)
  have hr (x : I.subscheme) : (r x).val = i x := rfl
  have hg (x : I.subscheme) : i (g x) = e (i x) := by
    have h : r (g x) = (e.subtype he) (r x) := r.apply_symm_apply _
    exact (hr _).symm.trans ((congrArg Subtype.val h).trans (congrArg e (hr x)))
  refine ⟨g '' V, (g.irreducibleComponentsEquiv ⟨V, hV⟩).property, ?_⟩
  change i '' (g '' V) = e '' (i '' V)
  rw [Set.image_image, Set.image_image]
  congr 1
  exact funext hg

/-- The conjugate of a degree-q endomorphism of the curve by a possibly
semilinear automorphism has the same degree and still fixes the base. -/
private theorem conjugate_horizontal_step {X C A S : Scheme.{u}} [IsIntegral C]
    (c : X ⟶ C) (a : X ⟶ A) (k : C ⟶ S)
    (v : X ⟶ X) (w : C ⟶ C) [IsDominant w] (hvA : v ≫ a = a)
    (hvC : v ≫ c = c ≫ w) (hwk : w ≫ k = k)
    (gX : X ⟶ X) [IsIso gX] (gC : C ⟶ C) [IsIso gC]
    (gA : A ⟶ A) [IsIso gA] (gS : S ⟶ S)
    (hgA : gX ≫ a = a ≫ gA) (hgC : gX ≫ c = c ≫ gC)
    (hgS : gC ≫ k = k ≫ gS) :
    let v' := inv gX ≫ v ≫ gX
    let w' := inv gC ≫ w ≫ gC
    letI : IsDominant w' := inferInstanceAs (IsDominant (inv gC ≫ w ≫ gC))
    w'.toRationalMap.topologicalDegree = w.toRationalMap.topologicalDegree ∧
      v' ≫ a = a ∧ v' ≫ c = c ≫ w' ∧ w' ≫ k = k := by
  have hi (f : C ⟶ C) [IsIso f] : f.toRationalMap.topologicalDegree = 1 := by
    rw [Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank f (genericPoint C),
      Scheme.Hom.finrank_eq_one_of_isIso]
    rfl
  have hgC' : inv gX ≫ c = c ≫ inv gC := by
    apply (cancel_mono gC).mp
    rw [Category.assoc, ← hgC, IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.topologicalDegree_comp, Scheme.Hom.topologicalDegree_comp,
      hi (inv gC), hi gC, Nat.one_mul, Nat.mul_one]
  · rw [Category.assoc, Category.assoc, hgA, ← Category.assoc v, hvA, ← hgA,
      IsIso.inv_hom_id_assoc]
  · rw [Category.assoc, Category.assoc, hgC, ← Category.assoc v, hvC, Category.assoc,
      ← Category.assoc (inv gX) c, hgC', Category.assoc]
  · rw [Category.assoc, Category.assoc, hgS, ← Category.assoc w, hwk, ← hgS,
      IsIso.inv_hom_id_assoc]

private theorem component_subset_support {X : Scheme.{u}} {I : X.IdealSheafData}
    {W : Set X} (hW : W ∈ ambientDivisorComponents I) : W ⊆ (I.support : Set X) := by
  obtain ⟨U, _, rfl⟩ := hW
  rw [← I.range_subschemeι]
  exact Set.image_subset_range _ _

/-- For conjugate horizontal components, a twisted Frobenius cannot share a
component with the original divisor. The conjugation can change the twist. -/
theorem disjoint_ambientDivisorComponents_of_horizontal_frobenius
    {X C A S : Scheme.{u}} [IsIntegral C] (c : X ⟶ C) (a : X ⟶ A)
    (k : C ⟶ S) [IsSeparated k] (I : X.IdealSheafData) [IsFinite (I.subschemeι ≫ a)]
    (hx : ∃ z : I.subscheme, c (I.subschemeι z) = genericPoint C)
    (u s v : X ⟶ X) [IsUniversalHomeomorphism u] [IsUniversalHomeomorphism s]
    (hs : ∀ x, x ∈ (I.support : Set X) ↔ s x ∈ (I.support : Set X)) (hvu : v ≫ u = s)
    (w : C ⟶ C) [IsDominant w] (hw : 1 < w.toRationalMap.topologicalDegree)
    (hvA : v ≫ a = a) (hvC : v ≫ c = c ≫ w) (hwk : w ≫ k = k)
    (hconj : ∀ U ∈ ambientDivisorComponents I, ∀ V ∈ ambientDivisorComponents I,
      ∃ (gX : X ⟶ X) (gC : C ⟶ C) (gA : A ⟶ A) (gS : S ⟶ S),
        IsIso gX ∧ IsIso gC ∧ IsIso gA ∧
          gX ≫ c = c ≫ gC ∧ gX ≫ a = a ≫ gA ∧ gC ≫ k = k ≫ gS ∧
          (gX : X → X) '' U = V ∧ Set.MapsTo gX (I.support : Set X) (I.support : Set X)) :
    Disjoint (ambientDivisorComponents I) (ambientDivisorComponents (I.comap u)) := by
  apply Set.disjoint_left.mpr
  intro W hW hWu
  rw [ambientDivisorComponents_comap_universalHomeomorphism] at hWu
  obtain ⟨V, hV, rfl⟩ := hWu
  let e := IsUniversalHomeomorphism.homeomorph s
  let U : Set X := e.symm '' V
  have hU : U ∈ ambientDivisorComponents I :=
    image_mem_ambientDivisorComponents I e.symm (fun x ↦ by
      have h := hs (e.symm x)
      change e.symm x ∈ (I.support : Set X) ↔ e (e.symm x) ∈ (I.support : Set X) at h
      simpa only [Homeomorph.apply_symm_apply] using h.symm) hV
  have hv : Set.MapsTo v U (I.support : Set X) := by
    rintro _ ⟨y, hy, rfl⟩
    apply component_subset_support hW
    change u (v (e.symm y)) ∈ V
    have h : u (v (e.symm y)) = e (e.symm y) :=
      congrArg (fun f : X ⟶ X ↦ f (e.symm y)) hvu
    rwa [h, Homeomorph.apply_symm_apply]
  apply not_exists_horizontal_steps_of_isFinite c a k I _ hw hx
  intro x hxs
  rw [← I.range_subschemeι] at hxs
  obtain ⟨y, rfl⟩ := hxs
  let T := I.subschemeι '' irreducibleComponent y
  have hT : T ∈ ambientDivisorComponents I :=
    ⟨_, irreducibleComponent_mem_irreducibleComponents y, rfl⟩
  obtain ⟨gX, gC, gA, gS, hgX, hgC, hgA, hgc, hga, hgS, hgU, hgSupport⟩ :=
    hconj U hU T hT
  have hy : I.subschemeι y ∈ T := ⟨y, mem_irreducibleComponent, rfl⟩
  rw [← hgU] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨hdeg, hA, hC, hk⟩ := conjugate_horizontal_step c a k v w hvA hvC hwk
    gX gC gA gS hga hgc hgS
  refine ⟨_, _, inferInstanceAs (IsDominant (inv gC ≫ w ≫ gC)), hdeg, hA, hC, hk, ?_⟩
  have hi : inv gX (gX z) = z := congrArg (fun f : X ⟶ X ↦ f z) (IsIso.hom_inv_id gX)
  change gX (v (inv gX (I.subschemeι y))) ∈ (I.support : Set X)
  rw [← hzy, hi]
  exact hgSupport (hv hz)

/-- In a finite-dimensional ambient scheme, an orbit of irreducible
components under homeomorphisms is equidimensional. -/
theorem exists_ambientDivisorComponents_dim_eq_of_conjugacy {X : Scheme.{u}}
    (I : X.IdealSheafData) [Nonempty I.subscheme]
    (hX : topologicalKrullDim X ≠ ⊤)
    (hconj : ∀ U ∈ ambientDivisorComponents I, ∀ V ∈ ambientDivisorComponents I,
      ∃ e : X ≃ₜ X, e '' U = V) :
    ∃ n : ℕ, ∀ W ∈ ambientDivisorComponents I, topologicalKrullDim W = n := by
  classical
  let z : I.subscheme := Classical.choice inferInstance
  let U := I.subschemeι '' irreducibleComponent z
  have hU : U ∈ ambientDivisorComponents I :=
    ⟨_, irreducibleComponent_mem_irreducibleComponents z, rfl⟩
  have hUi : IsIrreducible U :=
    (irreducibleComponent_mem_irreducibleComponents z).1.image _
      I.subschemeι.continuous.continuousOn
  have hnon : topologicalKrullDim U ≠ ⊥ := by
    rw [topologicalKrullDim, Order.krullDim_ne_bot_iff]
    have : IrreducibleSpace U := Subtype.irreducibleSpace hUi
    exact ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ U, isClosed_univ⟩⟩
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hnon
  have hmtop : m ≠ ⊤ := by
    intro he
    apply hX
    have hu : topologicalKrullDim U = ⊤ := by rw [← hm, he, WithBot.coe_top]
    exact top_unique (hu ▸ topologicalKrullDim_subspace_le X U)
  refine ⟨m.toNat, fun W hW ↦ ?_⟩
  obtain ⟨e, rfl⟩ := hconj U hU W hW
  rw [← (e.image U).isHomeomorph.topologicalKrullDim_eq, ← hm]
  exact congrArg (fun t : ℕ∞ ↦ (t : WithBot ℕ∞)) (ENat.natCast_toNat hmtop).symm

#print axioms finite_point_lifts_of_isFinite
#print axioms not_exists_horizontal_steps_of_isFinite
#print axioms disjoint_ambientDivisorComponents_of_horizontal_frobenius
#print axioms exists_ambientDivisorComponents_dim_eq_of_conjugacy

end GonalityDensity

