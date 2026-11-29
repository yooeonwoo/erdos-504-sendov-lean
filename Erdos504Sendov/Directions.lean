module

public import Erdos504Sendov.Defs
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real InnerProductGeometry

noncomputable def ray (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

theorem ray_ne_zero (s : ℝ) : ray s ≠ 0 := Complex.exp_ne_zero _

theorem angle_ray_of_le {s t : ℝ} (h : t ≤ s) (hπ : s - t ≤ π) :
    angle (ray s) (ray t) = s - t := by
  rw [ray, ray, Complex.angle_exp_exp, (toIocMod_eq_self _).2,
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

theorem angle_ray_eq_abs {s t : ℝ} (h : |s - t| ≤ π) :
    angle (ray s) (ray t) = |s - t| := by
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at h ⊢
    exact angle_ray_of_le hts h
  · rw [angle_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at *
    exact angle_ray_of_le hst h

def signRay (negative : Bool) (v : ℂ) : ℂ := if negative then -v else v

theorem angle_signRay_le {s t δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : δ ≤ |s - t|) (hhi : |s - t| ≤ π - δ) (e f : Bool) :
    angle (signRay e (ray s)) (signRay f (ray t)) ≤ π - δ := by
  have huv := angle_ray_eq_abs (s := s) (t := t) (show |s - t| ≤ π by linarith)
  cases e <;> cases f <;> simp only [signRay, Bool.false_eq_true, ite_false, ite_true,
    angle_neg_left, angle_neg_right, huv] <;> linarith

end Erdos504
