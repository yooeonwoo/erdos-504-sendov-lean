module

public import Erdos504Sendov.Infinitesimal
public import Erdos504Sendov.Directions
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real InnerProductGeometry

private def digit (b : Bool) (u : ℂ) := if b then u else 0

private theorem digit_sub {b c : Bool} {u : ℂ} (h : digit b u ≠ digit c u) :
    digit b u - digit c u = signRay c u := by
  cases b <;> cases c <;> simp_all [digit, signRay]

theorem dyadic_upper {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n) ≤ (1 - 1 / (n : ℝ)) * π := by
  let δ := π / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by positivity
  have hδ : 0 < δ := div_pos Real.pi_pos hn'
  have hπ : (n : ℝ) * δ = π := by dsimp [δ]; field_simp
  let u (j : Fin n) := ray ((j.val : ℝ) * δ)
  let v (x : Fin n → Bool) (j : Fin n) := digit (x j) (u j)
  have hc : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hN : 3 ≤ Fintype.card (Fin n → Bool) := by
    rw [hc]
    exact (by decide : 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hn)
  have hinj : Function.Injective v := by
    intro x z e
    funext j
    have he := congrFun e j
    have hz : u j ≠ 0 := ray_ne_zero _
    cases hx : x j <;> cases h : z j <;> simp_all [v, digit]
  rw [← hc]
  apply minimaxAngle_le_of_digits v hinj hN
  intro x z y _ _ _ k l hk _ hl _
  have htarget : (1 - 1 / (n : ℝ)) * π = π - δ := by dsimp [δ]; ring
  rw [htarget, show v x k - v z k = signRay (z k) (u k) from digit_sub hk,
    show v y l - v z l = signRay (z l) (u l) from digit_sub hl]
  rcases eq_or_ne k l with rfl | hne
  · have h0 : signRay (z k) (u k) ≠ 0 := by cases z k <;> simp [signRay, u, ray_ne_zero]
    rw [angle_self h0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  · have hk' : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hl' : (l.val : ℝ) + 1 ≤ n := by exact_mod_cast l.isLt
    have hk0 : (0 : ℝ) ≤ k.val := by positivity
    have hl0 : (0 : ℝ) ≤ l.val := by positivity
    apply angle_signRay_le hδ.le
    · rcases lt_or_gt_of_ne hne with h | h
      · have hk₁ : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
        exact le_trans (by nlinarith : δ ≤ -((k.val : ℝ) * δ - (l.val : ℝ) * δ))
          (neg_le_abs _)
      · have hl₁ : (l.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
        exact le_trans (by nlinarith : δ ≤ (k.val : ℝ) * δ - (l.val : ℝ) * δ) (le_abs_self _)
    · apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hk0 hδ.le, mul_nonneg hl0 hδ.le,
        mul_nonneg (sub_nonneg.mpr hk') hδ.le, mul_nonneg (sub_nonneg.mpr hl') hδ.le]

end Erdos504
