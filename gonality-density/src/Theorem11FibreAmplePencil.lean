import Theorem11FibreAmple
import Theorem11PencilHomogeneous
import DensityMordellLangAmpleProjectivePower

/-! # Two sections of an ample power on a curve over any field -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open GonalityDensity

namespace Theorem11
noncomputable section
universe u

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [hProper : IsProper (C ↘ Spec (.of k))] [hIntegral : IsIntegral C]
  [hNoetherian : TopologicalSpace.NoetherianSpace C]

include hProper hIntegral hNoetherian

set_option backward.isDefEq.respectTransparency false in
/-- An ample class on a proper integral curve over any field admits a generating
pair of sections in arbitrarily high powers. One section has both a zero and a
nonzero value, so the pair defines a nonconstant pencil. -/
theorem exists_sections_of_ample_power (a : LineBundleClass C) (ha : a.IsAmple)
    (hdim : topologicalKrullDim C = 1) (bound : ℕ) :
    ∃ (n : ℕ), bound < n ∧ ∃ (L : InvertibleSheaf C),
      LineBundleClass.mk L = a ^ n ∧ ∃ (s : Fin 2 → Γ(L.obj, ⊤)),
        (∀ x : C, ∃ i : Fin 2, x ∈ L.obj.nonvanishingLocus (s i)) ∧
        ∃ x y : C, x ∈ L.obj.nonvanishingLocus (s 0) ∧ y ∉ L.obj.nonvanishingLocus (s 0) := by
  obtain ⟨r, hr, N, e, he, _, hclass⟩ := exists_ample_projectivePower_over (k := k) ha
  have : IsClosedImmersion e := he
  let V := Fin (N + 1) → k
  let H := homogeneousSubmodule k V
  have hns : ¬ Subsingleton C := by
    intro h
    have := topologicalKrullDim_eq_zero_iff_subsingleton.mpr h
    rw [hdim] at this
    norm_num at this
  have : Nontrivial C := not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨x, hx⟩ := exists_ne (genericPoint C)
  have hxc := Scheme.isClosed_singleton_of_ne_genericPoint hdim.le hx
  have hex : IsClosed ({e x} : Set (Proj H)) := by
    simpa only [Set.image_singleton] using e.isClosedMap _ hxc
  let W : (Proj H).Opens := ⟨({e x} : Set (Proj H))ᶜ, hex.isOpen_compl⟩
  have hW : ({e (genericPoint C)} : Set (Proj H)) ⊆ W := by
    rintro z (rfl : z = e (genericPoint C))
    exact fun h ↦ hx ((IsClosedImmersion.isClosedEmbedding e).injective h).symm
  obtain ⟨m, hm, b, hb, hη, hbW⟩ :=
    Proj.exists_homogeneous_basicOpen_superset_le (Set.finite_singleton _) hW
  let U := e ⁻¹ᵁ Proj.basicOpen H b
  let T := (U : Set C)ᶜ
  have hT : T.Finite := Scheme.finite_of_isClosed_of_genericPoint_notMem hdim.le
    U.isOpen.isClosed_compl (not_not_intro (hη (Set.mem_singleton _)))
  obtain ⟨l, hl, c, hc, hTc, _⟩ :=
    Proj.exists_homogeneous_basicOpen_superset_le (W := ⊤) (hT.image e) (by simp)
  let d := m * l
  let B : Fin 2 → H d := ![⟨b ^ l, by simpa [d, mul_comm] using SetLike.pow_mem_graded l hb⟩,
    ⟨c ^ m, SetLike.pow_mem_graded m hc⟩]
  let M := projectiveTwistingLine k N (d : ℤ)
  let L := (InvertibleSheaf.pullback e).obj M
  let t (i : Fin 2) : Γ(M.obj, ⊤) :=
    Proj.toTwistingSheaf H (rfl : (d : ℤ) = d) ⊤ (B i)
  let E : (Scheme.Modules.pullback e).obj M.obj ≅ L.obj :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj e M)).symm
  let s (i : Fin 2) : Γ(L.obj, ⊤) :=
    E.hom.app ⊤ (e.pullbackSectionsLE M.obj ⊤ ⊤ (by simp) (t i))
  have hs (i : Fin 2) : L.obj.nonvanishingLocus (s i) = e ⁻¹ᵁ Proj.basicOpen H (B i : _) := by
    dsimp only [s]
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      e.nonvanishingLocus_pullbackSectionsLE (M := M.obj) (V := ⊤) (U := ⊤), top_inf_eq]
    congr 1
    dsimp only [t, M, projectiveTwistingLine]
    exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (_root_.SymmetricAlgebra.ι k V) (ι_mem_homogeneousSubmodule k V)
      (iSup_basicOpen_ι_eq_top k V id (by simp)) d (B i)
  have hs₀ : L.obj.nonvanishingLocus (s 0) = U := by
    rw [hs]
    change e ⁻¹ᵁ Proj.basicOpen H (b ^ l) = _
    rw [Proj.basicOpen_pow _ _ _ hl]
  have hs₁ : L.obj.nonvanishingLocus (s 1) = e ⁻¹ᵁ Proj.basicOpen H c := by
    rw [hs]
    change e ⁻¹ᵁ Proj.basicOpen H (c ^ m) = _
    rw [Proj.basicOpen_pow _ _ _ hm]
  have hL : LineBundleClass.mk L = a ^ (r * d) := by
    rw [← LineBundleClass.pullback_mk, mk_projectiveTwistingLine, zpow_natCast,
      LineBundleClass.pullback_pow, ← hclass, ← pow_mul]
  let q := bound + 1
  have hq : 0 < q := Nat.succ_pos _
  let F := TauCeti.tensorPow L q
  let v (i : Fin 2) := linePowerSection L (s i) q
  have hv (i : Fin 2) : F.obj.nonvanishingLocus (v i) = L.obj.nonvanishingLocus (s i) :=
    nonvanishingLocus_linePowerSection L (s i) hq
  have hrd : 0 < r * d := Nat.mul_pos hr (Nat.mul_pos hm hl)
  refine ⟨r * d * q, ?_, F, ?_, v, ?_, ?_⟩
  · have hqle := Nat.mul_le_mul_right q (show 1 ≤ r * d by omega)
    rw [one_mul] at hqle
    omega
  · rw [LineBundleClass.mk_tensorPow, hL, ← pow_mul]
  · intro y
    by_cases hy : y ∈ U
    · exact ⟨0, by rwa [hv, hs₀]⟩
    · exact ⟨1, by rw [hv, hs₁]; exact hTc ⟨y, hy, rfl⟩⟩
  · refine ⟨genericPoint C, x, ?_, ?_⟩
    · rw [hv, hs₀]
      exact hη (Set.mem_singleton _)
    · rw [hv, hs₀]
      exact fun h ↦ (hbW h) rfl

#print axioms exists_sections_of_ample_power
end
end Theorem11
