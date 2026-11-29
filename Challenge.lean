/-
Copyright 2026 The Formal Conjectures Authors.
The minimaxAngle definition and the two Erdős–Szekeres signatures originate in
google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/504.lean.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.Complex.Angle

@[expose] public section

open Real EuclideanGeometry

namespace Erdos504

noncomputable def minimaxAngle (N : ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc 0 π ∧
    ∀ S : Finset ℂ, S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        α ≤ EuclideanGeometry.angle x z y}

theorem erdos_504 {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n) = (1 - 1 / (n : ℝ)) * π := by
  sorry

theorem erdos_504.variants.endpoint {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n - 1) = (1 - 1 / (n : ℝ)) * π := by
  sorry

theorem sendov_upper {n N : ℕ} (hn : 3 ≤ n) (h₁ : 2 ^ (n - 1) < N) (h₂ : N ≤ 2 ^ n) :
    minimaxAngle N ≤
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  sorry

theorem sendov_three {N : ℕ} (h₁ : 4 < N) (h₂ : N ≤ 8) :
    minimaxAngle N = if 5 < N then 2*π/3 else 3*π/5 := by
  sorry

theorem sendov_s2_five :
    ∃ (S : Finset ℂ) (A u : ℝ), S.card = 5 ∧ u = 11 / 2 ∧ 5 ≤ u ∧ u < 6 ∧
      A = (1 - 2 / u) * π ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y ≤ A) ∧
      (∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ angle x z y = A) ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → ¬Collinear ℝ ({x, z, y} : Set ℂ)) ∧
      ¬((S.card : ℝ) ≤ (2 : ℝ) ^ 2 + (2 : ℝ) ^ (2 - (S.card : ℤ) + 1)) := by
  sorry

theorem sendov_s2_ten :
    ∃ (S : Finset ℂ) (A u : ℝ), S.card = 10 ∧ u = 15 / 2 ∧ 7 ≤ u ∧ u < 8 ∧
      A = (1 - 2 / u) * π ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y ≤ A) ∧
      (∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ angle x z y = A) ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → ¬Collinear ℝ ({x, z, y} : Set ℂ)) ∧
      ¬((S.card : ℝ) ≤ (2 : ℝ) ^ 3 + (2 : ℝ) ^ (3 - (S.card : ℤ) + 1)) := by
  sorry

end Erdos504
