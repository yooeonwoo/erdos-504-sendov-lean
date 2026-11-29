module

public import Erdos504Sendov.Defs
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real EuclideanGeometry

/-- A threshold is admissible if every configuration has a witnessing ordered triple. -/
def Admissible (N : ℕ) (a : ℝ) : Prop :=
  a ∈ Set.Icc 0 π ∧ ∀ S : Finset ℂ, S.card = N →
    ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ a ≤ angle x z y

theorem zero_admissible {N : ℕ} (h : 3 ≤ N) : Admissible N 0 := by
  refine ⟨⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
  intro S hS
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card.mp (show 2 < S.card by omega)
  exact ⟨x, hx, z, hz, y, hy, hxz, hyz, hxy, angle_nonneg ..⟩

theorem Admissible.le_minimaxAngle {N : ℕ} {a : ℝ} (ha : Admissible N a) :
    a ≤ minimaxAngle N :=
  le_csSup (show BddAbove {b | Admissible N b} from ⟨π, fun _ hb ↦ hb.1.2⟩) ha

theorem minimaxAngle_mono {M N : ℕ} (hM : 3 ≤ M) (hMN : M ≤ N) :
    minimaxAngle M ≤ minimaxAngle N := by
  refine csSup_le ⟨0, zero_admissible hM⟩ ?_
  intro a ha
  apply Admissible.le_minimaxAngle
  refine ⟨ha.1, fun S hS ↦ ?_⟩
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (s := S) (hS ▸ hMN)
  obtain ⟨x, hx, z, hz, y, hy, h⟩ := ha.2 T hcard
  exact ⟨x, hT hx, z, hT hz, y, hT hy, h⟩

theorem minimaxAngle_le_of_examples {N : ℕ} (hN : 3 ≤ N) {b : ℝ}
    (examples : ∀ a > b, ∃ S : Finset ℂ, S.card = N ∧
      ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y < a) :
    minimaxAngle N ≤ b := by
  refine csSup_le ⟨0, zero_admissible hN⟩ ?_
  intro a ha
  by_contra! h
  obtain ⟨S, hc, hS⟩ := examples a h
  obtain ⟨x, hx, z, hz, y, hy, h1, h2, h3, h4⟩ := ha.2 S hc
  exact (hS x hx z hz y hy h1 h2 h3).not_ge h4

/-- The two sharp lower thresholds and two upper endpoints suffice for the whole interval. -/
theorem sendov_of_threshold_bounds {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (lo₁ : (1 - 2 / (2 * (n : ℝ) - 1)) * π ≤ minimaxAngle (2 ^ (n - 1) + 1))
    (hi₁ : minimaxAngle (2 ^ (n - 1) + 2 ^ (n - 3)) ≤ (1 - 2 / (2 * (n : ℝ) - 1)) * π)
    (lo₂ : (1 - 1 / (n : ℝ)) * π ≤ minimaxAngle (2 ^ (n - 1) + 2 ^ (n - 3) + 1))
    (hi₂ : minimaxAngle (2 ^ n) ≤ (1 - 1 / (n : ℝ)) * π) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  have hfour : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnonneg : 0 ≤ ((2 : ℕ) ^ (n - 3) : ℤ) := by positivity
  split
  · rename_i h
    exact le_antisymm ((minimaxAngle_mono (by omega) h2).trans hi₂)
      (lo₂.trans (minimaxAngle_mono (by omega) (by omega)))
  · rename_i h
    exact le_antisymm ((minimaxAngle_mono (by omega) (by omega)).trans hi₁)
      (lo₁.trans (minimaxAngle_mono (by omega) (by omega)))

end Erdos504
