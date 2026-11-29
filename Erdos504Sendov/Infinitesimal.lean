module

public import Erdos504Sendov.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Finset Filter Topology
open scoped BigOperators

/-- A finite sequence of complex coefficients represents a point at scale `t`. -/
private noncomputable def evaluate {d : ℕ} (c : Fin d → ℂ) (t : ℝ) : ℂ :=
  ∑ j, t ^ j.val • c j

/-- Remove the common initial digits and divide the difference by the leading power of `t`. -/
private noncomputable def tailDifference {d : ℕ} (v w : Fin d → ℂ) (k : Fin d) (t : ℝ) : ℂ :=
  ∑ j : Fin d, t ^ (j.val - k.val) • (v j - w j)

private theorem factor_difference {d : ℕ} {v w : Fin d → ℂ} {k : Fin d}
    (before : ∀ j < k, v j = w j) (t : ℝ) :
    evaluate v t - evaluate w t = t ^ k.val • tailDifference v w k t := by
  rw [evaluate, evaluate, ← sum_sub_distrib, tailDifference, Finset.smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← smul_sub, smul_smul]
  by_cases h : j < k
  · simp [before j h]
  · congr 1
    rw [← pow_add, Nat.add_sub_of_le (show k.val ≤ j.val by omega)]

private theorem tailDifference_zero {d : ℕ} {v w : Fin d → ℂ} {k : Fin d}
    (before : ∀ j < k, v j = w j) : tailDifference v w k 0 = v k - w k := by
  unfold tailDifference
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [before j h]
    · have hpos : j.val - k.val ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt h)
      simp [zero_pow hpos]
  · simp

private theorem tail_tendsto {d : ℕ} {v w : Fin d → ℂ} {k : Fin d}
    (before : ∀ j < k, v j = w j) :
    Tendsto (tailDifference v w k) (𝓝[>] 0) (𝓝 (v k - w k)) := by
  rw [← tailDifference_zero before]
  apply Continuous.continuousWithinAt
  unfold tailDifference
  fun_prop

/-- The first digit at which two coefficient vectors differ. -/
private theorem first_difference {d : ℕ} {v w : Fin d → ℂ} (h : v ≠ w) :
    ∃ k, v k ≠ w k ∧ ∀ j < k, v j = w j := by
  classical
  let s := univ.filter (fun j ↦ v j ≠ w j)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact ⟨j, by simpa [s] using hj⟩
  refine ⟨s.min' hs, (mem_filter.mp (min'_mem s hs)).2, ?_⟩
  intro j hj
  by_contra hne
  exact hj.not_ge (min'_le s j (mem_filter.mpr ⟨mem_univ _, hne⟩))

/-- An angle bound for all pairs of first unequal digits is realized, with arbitrary
positive slack, by an ordinary finite configuration. -/
theorem minimaxAngle_le_of_digits {X : Type*} [Fintype X] {d : ℕ}
    (v : X → Fin d → ℂ) (inj : Function.Injective v) (hcard : 3 ≤ Fintype.card X)
    (b : ℝ) (bound : ∀ x z y : X, x ≠ z → y ≠ z → x ≠ y →
      ∀ k l : Fin d, v x k ≠ v z k → (∀ j < k, v x j = v z j) →
        v y l ≠ v z l → (∀ j < l, v y j = v z j) →
        InnerProductGeometry.angle (v x k - v z k) (v y l - v z l) ≤ b) :
    minimaxAngle (Fintype.card X) ≤ b := by
  classical
  apply minimaxAngle_le_of_examples hcard
  intro a ha
  let f := fun (t : ℝ) (x : X) ↦ evaluate (v x) t
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (f t) := by
    suffices ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x z : X, x ≠ z → f t x ≠ f t z by
      exact this.mono fun _ h _ _ ↦ not_imp_not.mp (h _ _)
    simp only [Filter.eventually_all]
    intro x z e
    obtain ⟨k, hk, hb⟩ := first_difference (inj.ne e)
    filter_upwards [(tail_tendsto hb).eventually (eventually_ne_nhds (sub_ne_zero.mpr hk)),
      self_mem_nhdsWithin] with t h ht
    apply sub_ne_zero.mp
    change evaluate _ _ - evaluate _ _ ≠ 0
    rw [factor_difference hb]
    exact smul_ne_zero (pow_ne_zero _ (ne_of_gt ht)) h
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x z y : X, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle (f t x) (f t z) (f t y) < a := by
    simp only [Filter.eventually_all]
    intro x z y e e' e''
    obtain ⟨k, hk, hb⟩ := first_difference (inj.ne e)
    obtain ⟨l, hl, hc⟩ := first_difference (inj.ne e')
    have hcvg := (InnerProductGeometry.continuousAt_angle
      (x := (v x k - v z k, v y l - v z l)) (sub_ne_zero.mpr hk) (sub_ne_zero.mpr hl)).tendsto.comp
      ((tail_tendsto hb).prodMk_nhds (tail_tendsto hc))
    have hlt := hcvg.eventually (gt_mem_nhds ((bound x z y e e' e'' k l hk hb hl hc).trans_lt ha))
    filter_upwards [hlt, self_mem_nhdsWithin] with t h hp
    change InnerProductGeometry.angle (evaluate _ t - evaluate _ t) (evaluate _ t - evaluate _ t) < a
    rw [factor_difference hb, factor_difference hc,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (pow_pos hp k.val),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (pow_pos hp l.val)]
    exact h
  obtain ⟨t, hi, ht⟩ := (hi.and ht).exists
  refine ⟨univ.image (f t), by rw [card_image_of_injective _ hi, card_univ], ?_⟩
  intro x hx z hz y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  obtain ⟨k, _, rfl⟩ := mem_image.mp hy
  exact fun hij hkj hik ↦ ht i j k (ne_of_apply_ne _ hij) (ne_of_apply_ne _ hkj) (ne_of_apply_ne _ hik)

end Erdos504
