import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Euler factors in the local parameter exp(2πiτ/191). -/
namespace X1191.SiegelEulerTaylor
noncomputable section

def half (k : ℕ) (z : ℂ) : ℂ := ∏' n : ℕ, (1 - z ^ (191*n+k))

def factorAt (k : ℕ) (z : ℂ) : ℂ := half k z * half (191-k) z

def reduced (a : Fin 95 → ℤ) (z : ℂ) : ℂ := ∏ i, factorAt (i.val+1) z ^ a i

end
end X1191.SiegelEulerTaylor
