import DensityMordellLangDivisionDegreeBound
import DensityMordellLangEtalePointField
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime

/-! # An invertible division point is unramified at a prime of good reduction -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open IsDedekindDomain NumberField

namespace GonalityDensity

universe u

noncomputable section

variable {k Ω : Type u} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]

/-- A smooth proper commutative group model of an abelian variety at a finite place. -/
structure AbelianDvrGroupModel (A : AbelianVariety k)
    (v : HeightOneSpectrum (𝓞 k)) where
  model : Grp (Over (Spec (.of (Localization.AtPrime v.asIdeal))))
  proper : IsProper model.X.hom
  smooth : Smooth model.X.hom
  commutative : IsCommMonObj model.X
  genericIso : Grp.mk A.toOver ≅
    (Over.pullback (Spec.algebraMap (Localization.AtPrime v.asIdeal) k)).mapGrp.obj model

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The field of a division point over a number field is unramified at every
prime of good reduction at which the dividing integer is invertible. -/
theorem geometricPointField_isUnramifiedIn_of_abelianDivision
    {A : AbelianVariety k} {v : HeightOneSpectrum (𝓞 k)} (M : AbelianDvrGroupModel A v)
    (n : ℕ) (hn : IsUnit (n : Localization.AtPrime v.asIdeal))
    (P : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver)
    (Q : Over.mk (Spec.algebraMap k Ω) ⟶ A.toOver) (hQ : Q ^ n = toUnit _ ≫ P) :
    Algebra.IsUnramifiedIn (𝓞 (geometricPointField (k := k) Q.left)) v.asIdeal := by
  let R := Localization.AtPrime v.asIdeal
  let i := Spec.algebraMap R k
  let a := Spec.algebraMap k Ω
  let G := M.model
  have hprop : IsProper G.X.hom := M.proper
  have hsmooth : Smooth G.X.hom := M.smooth
  have hcomm : IsCommMonObj G.X := M.commutative
  let j : A.toOver ⟶ ((Over.pullback i).mapGrp.obj G).X := M.genericIso.hom.hom.hom
  have hj : IsIso j :=
    inferInstanceAs (IsIso ((Grp.forget (Over (Spec (.of k)))).map M.genericIso.hom))
  have hjl : IsIso j.left := inferInstanceAs (IsIso ((Over.forget _).map j))
  have hjm : IsMonHom j := M.genericIso.hom.hom.isMonHom_hom
  let U := 𝟙_ (Over (Spec (.of k)))
  let T := Over.mk a
  let p := GroupScheme.baseChangePointMulEquiv i G U (P ≫ j)
  let q := GroupScheme.baseChangePointMulEquiv i G T (Q ≫ j)
  have hp : p.left = P.left ≫ j.left ≫ pullback.fst G.X.hom i := by
    rw [GroupScheme.baseChangePointMulEquiv_apply_left, Over.comp_left, Category.assoc]
  have hq : q.left = Q.left ≫ j.left ≫ pullback.fst G.X.hom i := by
    rw [GroupScheme.baseChangePointMulEquiv_apply_left, Over.comp_left, Category.assoc]
  have hqn : (q ^ n).left = a ≫ p.left := by
    change ((GroupScheme.baseChangePointMulEquiv i G T (Q ≫ j)) ^ n).left = _
    rw [← map_pow, GroupScheme.baseChangePointMulEquiv_apply_left,
      ← MonObj.pow_comp, hQ, Category.assoc, Over.comp_left, Over.comp_left, Category.assoc, hp]
    rfl
  let pR : Over.mk (Spec.algebraMap R k) ⟶ G.X :=
    Over.homMk p.left (by
      have h := Over.w p
      change p.left ≫ G.X.hom = (𝟙 _) ≫ i at h
      change p.left ≫ G.X.hom = i
      exact h.trans (Category.id_comp _))
  let qR : Over.mk (a ≫ Spec.algebraMap R k) ⟶ G.X := q
  have hqRn : (qR ^ n).left = a ≫ pR.left := hqn
  obtain ⟨P₀, _, hfin, het, hLift⟩ :=
    exists_finite_etale_abelianDivisionFibre_over_dvr G.X n hn pR
  obtain ⟨t, ht, htq⟩ := hLift a qR hqRn
  have hu := geometricPointField_isUnramifiedIn_of_finite_etale v
    (abelianDivisionFibreStructure G.X n P₀) t ht
  have hc : IsClosedImmersion (abelianDivisionFibrePoint G.X n P₀) :=
    isClosedImmersion_abelianDivisionFibrePoint G.X n P₀
  have hi : IsOpenImmersion i := isOpenImmersion_Spec_map_fractionRing R k
  have hfi : IsOpenImmersion (pullback.fst G.X.hom i) := inferInstance
  have h1 := geometricPointField_comp_of_surjectiveOnStalks (k := k) t
    (abelianDivisionFibrePoint G.X n P₀)
  have h2 := geometricPointField_comp_of_surjectiveOnStalks (k := k) Q.left
    (j.left ≫ pullback.fst G.X.hom i)
  rw [htq, show qR.left = q.left from rfl, hq] at h1
  rw [h2] at h1
  rwa [h1]

#print axioms geometricPointField_isUnramifiedIn_of_abelianDivision

end
end GonalityDensity
