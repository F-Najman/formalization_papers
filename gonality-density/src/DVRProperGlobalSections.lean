import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic

/-!
# Constant sections of a flat proper scheme over a normal domain
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "T" => Spec (CommRingCat.of K)
local notation "f" => (X ↘ S)
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "G" => pullback f b

/-- The coefficient ring gives all global functions on a flat proper scheme over a normal
domain with geometrically integral generic fibre. -/
theorem properGlobalSections_bijective_of_geometricallyIntegral_generic
    [IsIntegrallyClosed R] [Flat f] [IsProper f] [GeometricallyIntegral (pullback.snd f b)] :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections R X) := by
  let g := pullback.fst f b
  have : IsSchemeTheoreticallyDominant b :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant g := inferInstance
  have hι : Function.Injective g.appTop := g.app_injective ⊤
  let _ : Scheme.Over G T := ⟨pullback.snd f b⟩
  have : UniversallyClosed (G ↘ T) := inferInstanceAs (UniversallyClosed (pullback.snd f b))
  have : GeometricallyIntegral (G ↘ T) := inferInstanceAs (GeometricallyIntegral (pullback.snd f b))
  let e := RingEquiv.ofBijective (Scheme.Modules.baseRingToGlobalSections K G)
    (Scheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral G K)
  let a := Scheme.Modules.baseRingToGlobalSections R X
  let u : Γ(X, ⊤) →+* K := e.symm.toRingHom.comp g.appTop.hom
  have hu : Function.Injective u := e.symm.injective.comp hι
  have hcomp (r : R) : u (a r) = algebraMap R K r := by
    change e.symm (g.appTop (Scheme.Modules.baseRingToGlobalSections R X r)) = _
    rw [appTop_baseRingToGlobalSections_of_isPullback (R' := K) (IsPullback.of_hasPullback f b)]
    exact e.symm_apply_apply _
  refine ⟨fun x y hxy ↦ (IsFractionRing.injective R K) ((hcomp x).symm.trans
    ((congrArg u hxy).trans (hcomp y))), fun s ↦ ?_⟩
  let _ : Algebra R Γ(X, ⊤) := a.toAlgebra
  let v : Γ(X, ⊤) →ₐ[R] K := ⟨u, hcomp⟩
  have hClosed : IsIntegrallyClosedIn R K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  have hs : _root_.IsIntegral R s := Scheme.Modules.isIntegral_baseRingToGlobalSections X R s
  obtain ⟨r, hr⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (hs.map v)
  exact ⟨r, hu ((hcomp r).trans hr)⟩

/-- A proper scheme over a domain with geometrically integral generic fibre covers the base. -/
theorem properSurjective_of_geometricallyIntegral_generic
    [IsProper f] [GeometricallyIntegral (pullback.snd f b)] : Surjective f := by
  have hB : IsDominant b := ⟨RingHom.denseRange_comap_of_injective _ (IsFractionRing.injective R K)⟩
  have hc : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact Scheme.Hom.isClosedMap f _ isClosed_univ
  have hsub : Set.range b ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (pullback.snd f b).surjective x
    refine ⟨pullback.fst f b y, ?_⟩
    rw [← hy, ← Scheme.Hom.comp_apply, pullback.condition]
    rfl
  have hd := hc.closure_subset_iff.mpr hsub
  rw [(Scheme.Hom.denseRange b).closure_eq] at hd
  exact ⟨fun x ↦ hd (Set.mem_univ x)⟩

/-- A nonempty scheme is connected if every idempotent global function is zero or one. -/
theorem connectedSpace_of_globalIdempotents (W : Scheme.{u}) [Nonempty W]
    (h : ∀ x : Γ(W, ⊤), IsIdempotentElem x → x = 0 ∨ x = 1) : ConnectedSpace W := by
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun s hs ↦ ?_⟩
  by_contra! hn
  let U : W.Opens := ⟨s, hs.isOpen⟩
  let V : W.Opens := ⟨sᶜ, hs.isClosed.isOpen_compl⟩
  have : Nonempty ↥U := hn.1.to_subtype
  have : Nonempty ↥V := (Set.nonempty_compl.mpr hn.2).to_subtype
  have hUV : U ⊓ V = ⊥ := by ext; simp [U, V]
  have hsup : U ⊔ V = ⊤ := by ext; simp [U, V]
  let e : Γ(W, ⊤) ≃+* Γ(W, U) × Γ(W, V) :=
    (W.presheaf.mapIso (eqToIso hsup).op ≪≫
      (W.sheaf.isProductOfDisjoint U V hUV).conePointUniqueUpToIso
        (CommRingCat.prodFanIsLimit _ _)).commRingCatIsoToRingEquiv
  have he : IsIdempotentElem ((1, 0) : Γ(W, U) × Γ(W, V)) := by
    simp [IsIdempotentElem, Prod.mk_mul_mk]
  rcases h _ (he.map e.symm.toRingHom) with h₀ | h₁
  · exact (one_ne_zero : (1 : Γ(W, U)) ≠ 0) (by simpa using congrArg (fun w ↦ (e w).1) h₀)
  · exact (zero_ne_one : (0 : Γ(W, V)) ≠ 1) (by simpa using congrArg (fun w ↦ (e w).2) h₁)

#print axioms properGlobalSections_bijective_of_geometricallyIntegral_generic
#print axioms properSurjective_of_geometricallyIntegral_generic
#print axioms connectedSpace_of_globalIdempotents

end
end NajmanSupersingular.YOneModel
