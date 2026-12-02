import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Hom.Defs

namespace GonalityDensity

/-- A projective representative of a frame vector in a faithful generic
field can be used to test all compatibility equations over the chart ring.
The two representatives have one common nonzero ratio. -/
theorem tensorFrame_crossProducts_iff_of_projective_match
    {T L I : Type*} [CommRing T] [Field L]
    (φ : T →+* L) (hφ : Function.Injective φ)
    (a C P : I → T) (s : L) (hs : s ≠ 0)
    (hmatch : ∀ i, φ (C i) = s * φ (P i)) :
    (∀ i j, a i * C j = a j * C i) ↔
      (∀ i j, a i * P j = a j * P i) := by
  have hc (i j : I) (h : a i * C j = a j * C i) :
      s * φ (a i * P j) = s * φ (a j * P i) := by
    simpa only [map_mul, hmatch, mul_left_comm] using congrArg φ h
  constructor
  · intro h i j
    exact hφ (mul_left_cancel₀ hs (hc i j (h i j)))
  · intro h i j
    apply hφ
    have hh := congrArg (fun z => s * φ z) (h i j)
    simpa only [map_mul, hmatch, mul_left_comm] using hh

end GonalityDensity

#print axioms GonalityDensity.tensorFrame_crossProducts_iff_of_projective_match
