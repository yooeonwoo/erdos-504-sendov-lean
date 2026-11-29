module

public import Erdos504Sendov.Infinitesimal
public import Erdos504Sendov.Directions
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
namespace OddConstruction
open Real InnerProductGeometry

inductive Corner | left | right | apex
  deriving DecidableEq

open Corner

instance : Fintype Corner := ⟨{left, right, apex}, by intro c; cases c <;> simp⟩

def denominator (k : ℕ) := 2 * k + 5

def levels (k : ℕ) : Corner → ℕ
  | left | right => k + 1
  | apex => k

abbrev Label (k : ℕ) := (c : Corner) × (Fin (levels k c) → Bool)

noncomputable def center (t : ℝ) : Corner → ℂ
  | left => -((cos t : ℝ) : ℂ)
  | right => ((cos t : ℝ) : ℂ)
  | apex => (sin t : ℂ) * Complex.I

/-- The two directions leaving a base corner of the triangle differ by just one grid step. -/
def spoke (m : ℕ) : Corner → Corner → ℕ
  | left, apex | apex, left => 1
  | right, apex | apex, right => m - 1
  | right, left => m
  | _, _ => 0

def axis (m : ℕ) (c : Corner) (j : ℕ) : ℕ :=
  if c = right then m - (3 + 2 * j) else 3 + 2 * j

def reversed : Corner → Bool
  | apex => true
  | _ => false

private theorem coordinates (s : ℝ) :
    ray s = ((cos s : ℝ) : ℂ) + ((sin s : ℝ) : ℂ) * Complex.I := by
  simp [ray, Complex.exp_mul_I]

theorem spoke_vector {k : ℕ} {t : ℝ} (ht : 0 < t)
    (hm : (denominator k : ℝ) * t = π) {i j : Corner} (hne : j ≠ i) :
    ∃ r : ℝ, 0 < r ∧ center t j - center t i =
      r • signRay (reversed i) (ray ((spoke (denominator k) i j : ℝ) * t)) := by
  have hm₀ : 5 ≤ denominator k := by unfold denominator; omega
  have h5 : (5 : ℝ) ≤ denominator k := by exact_mod_cast hm₀
  have hcos : 0 < cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by nlinarith [mul_nonneg (sub_nonneg.mpr h5) ht.le]⟩
  have hpred : (((denominator k - 1 : ℕ) : ℝ) * t) = π - t := by
    rw [Nat.cast_sub (by omega : 1 ≤ denominator k), Nat.cast_one, sub_mul, one_mul, hm]
  cases i <;> cases j <;> simp_all only [ne_eq, not_true_eq_false, not_false_eq_true,
    reduceCtorEq, spoke, center, reversed, signRay, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
  all_goals first
    | (refine ⟨1, one_pos, ?_⟩; simp [coordinates, Real.cos_pi_sub, Real.sin_pi_sub]; ring1)
    | (refine ⟨2 * cos t, by positivity, ?_⟩; simp [coordinates, Complex.real_smul]; ring1)

theorem center_injective {k : ℕ} {t : ℝ} (ht : 0 < t) (hm : (denominator k : ℝ) * t = π) :
    Function.Injective (center t) := by
  intro i j e
  by_contra h
  obtain ⟨r, hr, he⟩ := spoke_vector ht hm h
  have hv : signRay (reversed j) (ray ((spoke (denominator k) j i : ℝ) * t)) ≠ 0 := by
    cases reversed j <;> simp [signRay, ray_ne_zero]
  exact smul_ne_zero hr.ne' hv (he.symm.trans (sub_eq_zero.mpr e))

private theorem separated_angle {m i j : ℕ} {t : ℝ} (ht : 0 < t)
    (hm : (m : ℝ) * t = π)
    (h : (i + 2 ≤ j ∧ j + 2 ≤ m + i) ∨ (j + 2 ≤ i ∧ i + 2 ≤ m + j))
    (e f : Bool) :
    angle (signRay e (ray ((i : ℝ) * t))) (signRay f (ray ((j : ℝ) * t))) ≤ π - 2 * t := by
  apply angle_signRay_le (by positivity)
  · rw [← sub_mul, abs_mul, abs_of_pos ht]
    apply mul_le_mul_of_nonneg_right _ ht.le
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · have h' : (i : ℝ) + 2 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith : (2 : ℝ) ≤ -((i : ℝ) - j)) (neg_le_abs _)
    · have h' : (j : ℝ) + 2 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith : (2 : ℝ) ≤ (i : ℝ) - j) (le_abs_self _)
  · rw [← sub_mul, abs_mul, abs_of_pos ht, ← hm, ← sub_mul]
    apply mul_le_mul_of_nonneg_right _ ht.le
    apply abs_le.mpr
    have h₁ : i + 2 ≤ m + j := by omega
    have h₂ : j + 2 ≤ m + i := by omega
    have h₁' : (i : ℝ) + 2 ≤ m + (j : ℝ) := by exact_mod_cast h₁
    have h₂' : (j : ℝ) + 2 ≤ m + (i : ℝ) := by exact_mod_cast h₂
    constructor <;> linarith

inductive Source (k : ℕ) (c : Corner)
  | outer (i : Corner) (h : i ≠ c)
  | inner (j : Fin (levels k c))

def phase {k : ℕ} {c : Corner} : Source k c → ℕ
  | .outer i _ => spoke (denominator k) c i
  | .inner j => axis (denominator k) c j.val

def negative {k : ℕ} (z : Label k) : Source k z.1 → Bool
  | .outer _ _ => reversed z.1
  | .inner j => z.2 j

private theorem angle_top {k : ℕ} {t : ℝ} (ht : 0 < t)
    (hm : (denominator k : ℝ) * t = π) {c i j : Corner} (hi : i ≠ c) (hj : j ≠ c) :
    angle (signRay (reversed c) (ray ((spoke (denominator k) c i : ℝ) * t)))
        (signRay (reversed c) (ray ((spoke (denominator k) c j : ℝ) * t))) ≤ π - 2 * t := by
  set m := denominator k
  set a := spoke m c i
  set b := spoke m c j
  have h₁ : a + 2 ≤ m + b := by
    cases c <;> cases i <;> cases j <;> simp_all [a, b, m, spoke, denominator] <;> omega
  have h₂ : b + 2 ≤ m + a := by
    cases c <;> cases i <;> cases j <;> simp_all [a, b, m, spoke, denominator] <;> omega
  have h₁' : (a : ℝ) + 2 ≤ m + (b : ℝ) := by exact_mod_cast h₁
  have h₂' : (b : ℝ) + 2 ≤ m + (a : ℝ) := by exact_mod_cast h₂
  have hb : |(a : ℝ) * t - (b : ℝ) * t| ≤ π - 2*t := by
    rw [← hm, ← sub_mul, ← sub_mul, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) ht.le
  cases reversed c <;> simp only [signRay, Bool.false_eq_true, ite_false, ite_true, angle_neg_neg,
    angle_ray_eq_abs (hb.trans (by linarith))] <;> exact hb

private theorem separated_spoke {k : ℕ} {c i : Corner} (hi : i ≠ c)
    (j : Fin (levels k c)) :
    let m := denominator k; let a := spoke m c i; let b := axis m c j.val
    (a + 2 ≤ b ∧ b + 2 ≤ m + a) ∨ (b + 2 ≤ a ∧ a + 2 ≤ m + b) := by
  have hj := j.isLt
  cases c <;> cases i <;> simp_all [levels, denominator, spoke, axis] <;> omega

private theorem separated_axes {k : ℕ} {c : Corner} {i j : Fin (levels k c)} (h : i ≠ j) :
    let m := denominator k; let a := axis m c i.val; let b := axis m c j.val
    (a + 2 ≤ b ∧ b + 2 ≤ m + a) ∨ (b + 2 ≤ a ∧ a + 2 ≤ m + b) := by
  have hi := i.isLt
  have hj := j.isLt
  have hh : i.val ≠ j.val := fun he ↦ h (Fin.ext he)
  cases c <;> simp_all [levels, denominator, axis] <;> omega

theorem source_bound {k : ℕ} {t : ℝ} (ht : 0 < t) (hm : (denominator k : ℝ) * t = π)
    (z : Label k) (s u : Source k z.1) :
    angle (signRay (negative z s) (ray ((phase s : ℝ) * t)))
        (signRay (negative z u) (ray ((phase u : ℝ) * t))) ≤ π - 2 * t := by
  cases s with
  | outer i hi =>
    cases u with
    | outer j hj => exact angle_top ht hm hi hj
    | inner j => exact separated_angle ht hm (separated_spoke hi j) ..
  | inner i =>
    cases u with
    | outer j hj =>
      rw [angle_comm]
      exact separated_angle ht hm (separated_spoke hj i) ..
    | inner j =>
      rcases eq_or_ne i j with rfl | h
      · have h₀ : signRay (negative z (.inner i)) (ray ((phase (.inner i) : ℝ) * t)) ≠ 0 := by
          cases negative z (.inner i) <;> simp [signRay, ray_ne_zero]
        rw [angle_self h₀]
        have h₂ : (2 : ℝ) ≤ denominator k := by exact_mod_cast (show 2 ≤ denominator k by unfold denominator; omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h₂) ht.le]
      · exact separated_angle ht hm (separated_axes h) ..

private noncomputable def binaryDigit {k : ℕ} (t : ℝ) (z : Label k) (j : Fin (k+1)) : ℂ :=
  if h : j.val < levels k z.1 then
    if z.2 ⟨j.val,h⟩ then ray ((axis (denominator k) z.1 j.val : ℝ) * t) else 0
  else 0

private noncomputable def digits {k : ℕ} (t : ℝ) (z : Label k) : Fin (k+2) → ℂ :=
  Fin.cons (center t z.1) (binaryDigit t z)

private theorem levels_le (k : ℕ) (c : Corner) : levels k c ≤ k+1 := by
  cases c <;> simp [levels]

private theorem digits_injective {k : ℕ} {t : ℝ} (ht : 0 < t) (hm : (denominator k : ℝ) * t = π) :
    Function.Injective (digits (k := k) t) := by
  rintro ⟨c,x⟩ ⟨c',y⟩ e
  have he : center t c = center t c' := congrFun e 0
  obtain rfl := center_injective ht hm he
  congr 1
  funext j
  let l : Fin (k+1) := ⟨j.val, j.isLt.trans_le (levels_le k c)⟩
  have eq := congrFun e l.succ
  change binaryDigit t ⟨c,x⟩ l = binaryDigit t ⟨c,y⟩ l at eq
  cases hx : x j <;> cases hy : y j <;> simp_all [binaryDigit, l, j.isLt, ray_ne_zero, (ray_ne_zero _).symm]

private theorem leading_ray {k : ℕ} {t : ℝ} (ht : 0 < t) (hm : (denominator k : ℝ) * t = π)
    (x z : Label k) (l : Fin (k+2)) (h : digits t x l ≠ digits t z l)
    (prev : ∀ i < l, digits t x i = digits t z i) :
    ∃ s : Source k z.1, ∃ r : ℝ, 0 < r ∧ digits t x l - digits t z l =
      r • signRay (negative z s) (ray ((phase s : ℝ) * t)) := by
  refine Fin.cases ?_ (fun j ↦ ?_) l h prev
  · intro h _
    have hc : x.1 ≠ z.1 := fun e ↦ h (congrArg (center t) e)
    exact ⟨.outer x.1 hc, spoke_vector ht hm hc⟩
  · intro h prev
    obtain ⟨c,x⟩ := x
    obtain ⟨e,z⟩ := z
    have he : center t c = center t e := prev 0 (Fin.succ_pos _)
    obtain rfl := center_injective ht hm he
    change binaryDigit t ⟨c,x⟩ j ≠ binaryDigit t ⟨c,z⟩ j at h
    by_cases hj : j.val < levels k c
    · let i : Fin (levels k c) := ⟨j.val,hj⟩
      refine ⟨.inner i, 1, one_pos, ?_⟩
      change binaryDigit t ⟨c,x⟩ j - binaryDigit t ⟨c,z⟩ j =
        (1 : ℝ) • signRay (z i) (ray ((axis (denominator k) c j.val : ℝ) * t))
      cases hx : x i <;> cases hz : z i <;> simp_all [binaryDigit, i, signRay]
    · simp [binaryDigit, hj] at h

theorem minimaxAngle_le {k : ℕ} :
    minimaxAngle (2 ^ (k+2) + 2 ^ k) ≤ (1 - 2 / (2 * ((k : ℝ) + 3) - 1)) * π := by
  let t := π / denominator k
  have hm₀ : 0 < denominator k := by unfold denominator; omega
  have ht : 0 < t := div_pos Real.pi_pos (by exact_mod_cast hm₀)
  have hm : (denominator k : ℝ) * t = π := by dsimp [t]; field_simp
  have hc : Fintype.card (Label k) = 2 ^ (k+2) + 2 ^ k := by
    rw [Fintype.card_sigma]
    change (∑ i ∈ ({left, right, apex} : Finset Corner), Fintype.card (Fin (levels k i) → Bool)) = _
    have hbits (a : ℕ) : Fintype.card (Fin a → Bool) = 2 ^ a := by simp
    simp [levels]
    erw [hbits (k+1), hbits k]
    ring_nf
  have hN : 3 ≤ Fintype.card (Label k) := by
    rw [hc, pow_succ, pow_succ]
    have : 0 < 2^k := Nat.two_pow_pos k
    omega
  rw [← hc]
  apply minimaxAngle_le_of_digits (digits t) (digits_injective ht hm) hN
  intro x z y _ _ _ j l hj hbefore hl hbefore'
  obtain ⟨s, r, hr, he⟩ := leading_ray ht hm x z j hj hbefore
  obtain ⟨u, q, hq, hf⟩ := leading_ray ht hm y z l hl hbefore'
  rw [he, hf, angle_smul_left_of_pos _ _ hr, angle_smul_right_of_pos _ _ hq]
  convert source_bound ht hm z s u using 1
  dsimp [t, denominator]
  push_cast
  ring_nf


end OddConstruction
end Erdos504
