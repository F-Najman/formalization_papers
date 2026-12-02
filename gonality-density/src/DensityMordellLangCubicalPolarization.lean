import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Weighted polarization from a cubical identity

The cubical identity yields a biadditive cross term and the weighted
difference formula without dividing by two. This applies to a Picard
group even in the presence of two-torsion.
-/

namespace GonalityDensity

section Cubical

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The cross term of a map satisfying a normalized cubical identity. -/
def cubicalCross (f : A → B) (x y : A) : B :=
  f (x + y) - f x - f y

private theorem cubicalCross_comm (f : A → B) (x y : A) :
    cubicalCross f x y = cubicalCross f y x := by
  rw [cubicalCross, cubicalCross, add_comm x y]
  abel

private theorem cubicalCross_add_right (f : A → B)
    (hCube : ∀ x y z, f (x + y + z) + (f x + f y + f z) =
      f (x + y) + f (x + z) + f (y + z))
    (x y z : A) :
    cubicalCross f x (y + z) = cubicalCross f x y + cubicalCross f x z := by
  unfold cubicalCross
  rw [← add_assoc]
  have h := congrArg (fun u => u - f x - f (y + z) - (f x + f y + f z)) (hCube x y z)
  convert h using 1 <;> abel

/-- The cubical cross term is additive in each variable. -/
def cubicalCrossAddHom (f : A → B) (hZero : f 0 = 0)
    (hCube : ∀ x y z, f (x + y + z) + (f x + f y + f z) =
      f (x + y) + f (x + z) + f (y + z)) : A →+ A →+ B where
  toFun x :=
    { toFun := cubicalCross f x
      map_zero' := by simp [cubicalCross, hZero]
      map_add' := cubicalCross_add_right f hCube x }
  map_zero' := by
    ext x
    simp [cubicalCross, hZero]
  map_add' x y := by
    ext z
    change cubicalCross f (x + y) z = cubicalCross f x z + cubicalCross f y z
    rw [cubicalCross_comm f (x + y) z, cubicalCross_add_right f hCube,
      cubicalCross_comm f z x, cubicalCross_comm f z y]

private theorem cubicalCross_self (f : A → B) (hZero : f 0 = 0) (hEven : ∀ x, f (-x) = f x)
    (hCube : ∀ x y z, f (x + y + z) + (f x + f y + f z) =
      f (x + y) + f (x + z) + f (y + z))
    (x : A) :
    cubicalCross f x x = 2 • f x := by
  have hx := hCube x x (-x)
  rw [add_neg_cancel_right, add_neg_cancel, hEven, hZero, add_zero, add_zero] at hx
  rw [cubicalCross, ← hx]
  abel

private theorem map_add_cubicalCross (f : A → B) (x y : A) :
    f (x + y) = f x + f y + cubicalCross f x y := by
  unfold cubicalCross
  abel

/-- A symmetric map satisfying the normalized cubical identity scales by
the square of an integer on nonnegative multiples. -/
theorem cubical_map_nsmul (f : A → B) (hZero : f 0 = 0) (hEven : ∀ x, f (-x) = f x)
    (hCube : ∀ x y z, f (x + y + z) + (f x + f y + f z) =
      f (x + y) + f (x + z) + f (y + z))
    (m : ℕ) (x : A) :
    f (m • x) = m ^ 2 • f x := by
  let C := cubicalCrossAddHom f hZero hCube
  induction m with
  | zero => simp [hZero]
  | succ m ih =>
    rw [show m.succ • x = m • x + x from succ_nsmul _ _, map_add_cubicalCross f (m • x) x, ih]
    change m ^ 2 • f x + f x + C (m • x) x = (m + 1) ^ 2 • f x
    rw [map_nsmul, AddMonoidHom.nsmul_apply]
    change m ^ 2 • f x + f x + m • cubicalCross f x x = _
    rw [cubicalCross_self f hZero hEven hCube, smul_smul]
    calc
      _ = m ^ 2 • f x + (1 : ℕ) • f x + (m * 2) • f x := by rw [one_nsmul]
      _ = (m ^ 2 + 1 + m * 2) • f x := by rw [add_nsmul, add_nsmul]
      _ = _ := by congr 1; ring

/-- The cubic identity and symmetry give the full weighted difference
formula in an arbitrary additive target group. -/
theorem cubical_map_weighted_difference (f : A → B) (hZero : f 0 = 0) (hEven : ∀ x, f (-x) = f x)
    (hCube : ∀ x y z, f (x + y + z) + (f x + f y + f z) =
      f (x + y) + f (x + z) + f (y + z))
    (m n : ℕ) (x y : A) :
    f (m • x - n • y) = m ^ 2 • f x + n ^ 2 • f y - (m * n) • cubicalCross f x y := by
  let C := cubicalCrossAddHom f hZero hCube
  rw [sub_eq_add_neg (m • x) (n • y), map_add_cubicalCross f (m • x) (-(n • y)), hEven,
    cubical_map_nsmul f hZero hEven hCube, cubical_map_nsmul f hZero hEven hCube]
  change m ^ 2 • f x + n ^ 2 • f y + C (m • x) (-(n • y)) =
    m ^ 2 • f x + n ^ 2 • f y - (m * n) • cubicalCross f x y
  rw [map_nsmul, AddMonoidHom.nsmul_apply, map_neg, map_nsmul, smul_neg, smul_smul,
    ← sub_eq_add_neg]
  rfl

end Cubical
end GonalityDensity

#print axioms GonalityDensity.cubical_map_nsmul
#print axioms GonalityDensity.cubical_map_weighted_difference
