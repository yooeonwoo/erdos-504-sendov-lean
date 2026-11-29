module

public import Erdos504Sendov.Endpoint
public import Erdos504Sendov.OddConstruction
public import Erdos504Sendov.SmallAngles
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real

theorem odd_upper {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ (n-1) + 2 ^ (n-3)) ≤ (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h₁ : 3+k-1 = k+2 := by omega
  have h₃ : 3+k-3 = k := by omega
  rw [h₁,h₃,Nat.cast_add,Nat.cast_ofNat,add_comm (3 : ℝ)]
  exact OddConstruction.minimaxAngle_le

/-- The upper half of Sendov's formula for every admissible cardinality. -/
theorem sendov_upper {n N : ℕ} (hn : 3 ≤ n) (h₁ : 2 ^ (n - 1) < N) (h₂ : N ≤ 2 ^ n) :
    minimaxAngle N ≤
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  have hpow : (2 : ℕ)^2 ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hN : 3 ≤ N := by omega
  split
  · exact (minimaxAngle_mono hN h₂).trans (dyadic_upper hn)
  · rename_i h
    exact (minimaxAngle_mono hN (le_of_not_gt h)).trans (odd_upper hn)

/-- The full formula on the first interval, including both sides of the breakpoint at five. -/
theorem sendov_three {N : ℕ} (h₁ : 4 < N) (h₂ : N ≤ 8) :
    minimaxAngle N = if 5 < N then 2*π/3 else 3*π/5 := by
  have upper := sendov_upper (n := 3) (N := N) (by decide) (by simpa using h₁) (by simpa using h₂)
  norm_num at upper
  by_cases h : 5 < N
  · rw [ite_eq_left h] at *
    have low := (small_polygon_lower (m := 6) (by decide) (by decide)).trans
      (minimaxAngle_mono (by decide) h)
    apply le_antisymm <;> linarith
  · rw [ite_eq_right h] at *
    have e : N = 5 := by omega
    subst N
    have low := small_polygon_lower (m := 5) (by decide) (by decide)
    norm_num at low
    apply le_antisymm <;> linarith

/-- To finish all intervals it suffices to prove the two sharp geometric lower bounds. -/
theorem sendov_of_lower_bounds {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (lo₁ : (1 - 2 / (2 * (n : ℝ) - 1)) * π ≤ minimaxAngle (2 ^ (n - 1) + 1))
    (lo₂ : (1 - 1 / (n : ℝ)) * π ≤ minimaxAngle (2 ^ (n - 1) + 2 ^ (n - 3) + 1)) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_threshold_bounds hn h1 h2 lo₁ (odd_upper hn) lo₂ (dyadic_upper hn)

end Erdos504
