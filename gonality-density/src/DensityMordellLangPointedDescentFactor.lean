import DensityMordellLangPointedProjectiveCutStep
import DensityMordellLangInitialPointedFactor
import DensityMordellLangReindexedTerminalHeight

/-! # Pointed factors in the iteration of proper projective cuts -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.SymmetricAlgebra MvPolynomial Finset

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

/-- One factor of the descent inside its fixed original ambient variety.
The point is a lift of the same original rational point at every step. -/
structure PointedProjectiveFactor (idx : Fin (N+1) ≃ σ) (X : Over S)
    (i : X.left ⟶ Proj G) (x : S ⟶ X.left) where
  Y : Over S
  incl : Y ⟶ X
  closed : IsClosedImmersion incl.left
  integral : IsIntegral Y.left
  y : S ⟶ Y.left
  lift_point : y ≫ incl.left = x
  m : ℕ
  degreeCap : ℕ
  codim : ℕ
  dim : ℕ
  cap : ℕ
  equations : Fin m → MvPolynomial σ k
  degree_le : ∀ b, ∃ t ≤ degreeCap, (equations b).IsHomogeneous t
  pure_height : ∀ q ∈ (Ideal.span (Set.range equations)).minimalPrimes, q.height = codim
  p : ProjectiveSpectrum G
  minimal : p.asHomogeneousIdeal.toIdeal ∈ (Ideal.span (Set.range equations)).minimalPrimes
  codimension : codim+(dim+1) = Fintype.card σ
  image : Set.range (incl.left ≫ i) = closure {p}
  dimension : topologicalKrullDim Y.left = (dim : WithBot ℕ∞)
  canonical : ∃ a : Proj p.asHomogeneousIdeal.quotientGrading ≅ Y.left,
    a.hom ≫ incl.left ≫ i = projectiveConeInclusion p
  degree_budget : CartierCutChainDegreeBound dim Y (LineBundleClass.pullback
    ((incl.left ≫ i) ≫ polynomialProjToFinLinear (k:=k) idx)
    (LineBundleClass.mk (projectiveTwistingLine k N 1))) cap

set_option Elab.async false
set_option maxHeartbeats 1800000


/-- All initial numerical data and equations can be fixed before choosing
the point, so their heights count as constants in the final estimate. -/
theorem exists_initial_projective_descent_factor (idx : Fin (N+1) ≃ σ) (X : Over S) (i : X.left ⟶ Proj G) [IsIntegral X.left] [IsClosedImmersion i]
    (hi : i ≫ Proj.toSpecCoeff G = X.hom) :
    ∃ (m D d cap : ℕ) (H : ℝ), ∀ x : S ⟶ X.left, ∃ v : PointedProjectiveFactor idx X i x,
      v.m = m ∧ v.degreeCap = D ∧ v.dim = d ∧ v.cap = cap ∧ (∑ j, (v.equations j).logHeight) = H := by
  obtain ⟨m,D,s,d,cap,F,hF,_,hPure,hMin,hσ,hIm,hDim,hIso,hCap⟩ :=
    exists_initial_pointed_factor_presentation idx X i hi
  refine ⟨m,D,d,cap,∑ j, (F j).logHeight,fun x ↦ ?_⟩
  let v : PointedProjectiveFactor idx X i x := {
    Y := X, incl := 𝟙 X, closed := inferInstanceAs (IsClosedImmersion (𝟙 X.left))
    integral := inferInstance, y := x, lift_point := Category.comp_id _
    m := m, degreeCap := D, codim := s, dim := d, cap := cap, equations := F
    degree_le := hF, pure_height := hPure, p := i (genericPoint X.left), minimal := hMin
    codimension := hσ, image := by simpa using hIm
    dimension := hDim, canonical := by simpa using hIso
    degree_budget := by simpa using hCap }
  exact ⟨v,rfl,rfl,rfl,rfl,rfl⟩

/-- Bounded pure intersection after a single proper equation through the
fixed rational point. This step preserves the inclusion into the original
ambient variety. The equation retained in the list controls every component. -/
theorem exists_smaller_projective_descent_factor (idx : Fin (N+1) ≃ σ) (X : Over S) (i : X.left ⟶ Proj G) [Nonempty σ] [IsClosedImmersion i]
    (hi : i ≫ Proj.toSpecCoeff G = X.hom) (s d m D L : ℕ)
    (hσ : s+(d+2) = Fintype.card σ) :
    ∃ V : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ {x : S ⟶ X.left} (v : PointedProjectiveFactor idx X i x),
      v.codim = s → v.dim = d+1 → v.m = m → v.degreeCap ≤ D →
      ∀ (Q : MvPolynomial σ k) (t : ℕ), 0 < t → t ≤ L → Q.IsHomogeneous t →
      Q ∉ v.p.asHomogeneousIdeal → Q ∈ (i (x (IsLocalRing.closedPoint k))).asHomogeneousIdeal →
      ∃ (w : PointedProjectiveFactor idx X i x) (T : MvPolynomial σ k),
        w.m = v.m+1 ∧ w.dim = d ∧ w.codim = s+1 ∧ w.cap = t*v.cap ∧
        w.degreeCap ≤ max D V ∧ T.logHeight ≤ K*(1+Q.logHeight+∑ b,(v.equations b).logHeight) ∧
        (∑ b,(w.equations b).logHeight) = T.logHeight + ∑ b,(v.equations b).logHeight := by
  classical
  obtain ⟨V,K,hK,h⟩ := exists_pointed_projective_cut_step (m:=m) (k:=k) idx s d D L hσ
  refine ⟨V,K,hK,?_⟩
  intro x v hs hd hm hD Q t ht htL hQ hp hx
  subst m
  haveI := v.closed
  haveI := v.integral
  let j := v.incl.left ≫ i
  have hj : j ≫ Proj.toSpecCoeff G = v.Y.hom := by rw [Category.assoc,hi,Over.w]
  have hPt : j (v.y (IsLocalRing.closedPoint k)) = i (x (IsLocalRing.closedPoint k)) := by
    change i ((v.y ≫ v.incl.left) _) = _
    rw [v.lift_point]
  obtain ⟨g,hgT,hg,hg₀,hT,hTH,hAll,q,Y,f,y,a,hf,hY,hBase,hy,ha,hfRange,hq,hYDim,hCart⟩ :=
    h v.equations (fun b ↦ (v.degree_le b).imp (fun _ z ↦ ⟨z.1.trans hD,z.2⟩))
      (fun a ha ↦ (v.pure_height a ha).trans (by rw [hs])) v.Y j hj v.p v.image v.minimal v.y Q t ht htL hQ hp
      (hPt ▸ hx) v.cap (hd ▸ v.degree_budget)
  let f' : Y ⟶ v.Y := Over.homMk f hBase
  let inc := f' ≫ v.incl
  letI : IsClosedImmersion f := hf
  let w : PointedProjectiveFactor idx X i x := {
    Y := Y, incl := inc, closed := inferInstanceAs (IsClosedImmersion (f ≫ v.incl.left))
    integral := hY, y := y, lift_point := by change y ≫ f ≫ v.incl.left = _; rw [← Category.assoc,hy,v.lift_point]
    m := v.m+1, degreeCap := max D V, codim := s+1, dim := d, cap := t*v.cap
    equations := Matrix.vecCons hgT v.equations
    degree_le := fun b ↦ Fin.cases ⟨g,hg.trans (le_max_right ..),hT⟩ (fun b ↦
      (v.degree_le b).imp (fun _ z ↦ ⟨z.1.trans (hD.trans (le_max_left ..)),z.2⟩)) b
    pure_height := hAll, p := q, minimal := hq, codimension := by omega
    image := by simpa [inc,f',j,Category.assoc] using hfRange
    dimension := hYDim, canonical := ⟨a,by simpa [inc,f',j,Category.assoc] using ha⟩
    degree_budget := by simpa [inc,f',j,Category.assoc] using hCart }
  exact ⟨w,hgT,rfl,rfl,rfl,rfl,le_rfl,hTH,Fin.sum_univ_succ _⟩


end GonalityDensity

#print axioms GonalityDensity.exists_initial_projective_descent_factor
#print axioms GonalityDensity.exists_smaller_projective_descent_factor
