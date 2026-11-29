module

public import Erdos504Sendov.Directions
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real InnerProductGeometry

/-- Rays from a half-open interval of directions, with arbitrary positive lengths. -/
def InSector (a δ : ℝ) (v : ℂ) : Prop :=
  ∃ t ∈ Set.Ico a (a + δ), ∃ r : ℝ, 0 < r ∧ v = r • ray t

theorem InSector.nonzero {a δ v} (h : InSector a δ v) : v ≠ 0 := by
  obtain ⟨t, _, r, hr, rfl⟩ := h
  exact smul_ne_zero hr.ne' (ray_ne_zero _)

/-- Oppositely oriented rays in one sector give a large angle. -/
theorem angle_gt_of_opposite {a δ : ℝ} {v w : ℂ} (hδ : δ ≤ π)
    (hv : InSector a δ v) (hw : InSector a δ (-w)) : π - δ < angle v w := by
  obtain ⟨s, ⟨hs, hs'⟩, r, hr, rfl⟩ := hv
  obtain ⟨t, ⟨ht, ht'⟩, q, hq, eq⟩ := hw
  have e : w = -(q • ray t) := by rw [← eq, neg_neg]
  have hst : |s - t| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [e, angle_neg_right, angle_smul_left_of_pos _ _ hr, angle_smul_right_of_pos _ _ hq,
    angle_ray_eq_abs (hst.le.trans hδ)]
  linarith

theorem polar (v : ℂ) : v = ‖v‖ • ray v.arg :=
  (Complex.norm_mul_exp_arg_mul_I v).symm

theorem ray_add_pi (s : ℝ) : ray (s + π) = -ray s := by
  simp [ray, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

private theorem ray_periodic : Function.Periodic ray (2 * π) := by
  intro s
  rw [show s + 2 * π = s + π + π by ring, ray_add_pi, ray_add_pi, neg_neg]

private theorem halfturn_cover (v : ℂ) (a : ℝ) :
    ∃ t ∈ Set.Ico a (a + π), v = ‖v‖ • ray t ∨ -v = ‖v‖ • ray t := by
  let s := toIcoMod Real.two_pi_pos a v.arg
  let k := toIcoDiv Real.two_pi_pos a v.arg
  have hs : s ∈ Set.Ico a (a + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hsum : s + k • (2 * π) = v.arg := toIcoMod_add_toIcoDiv_zsmul _ _ _
  have hrep : v = ‖v‖ • ray s := by
    conv_lhs => rw [polar v]
    rw [← hsum, (ray_periodic.zsmul k) s]
  by_cases h : s < a + π
  · exact ⟨s, ⟨hs.1, h⟩, Or.inl hrep⟩
  · refine ⟨s - π, ⟨by linarith, by linarith [hs.2]⟩, Or.inr ?_⟩
    have e := ray_add_pi (s - π)
    rw [sub_add_cancel] at e
    calc
      -v = -(‖v‖ • ray s) := congrArg Neg.neg hrep
      _ = _ := by rw [e, smul_neg, neg_neg]

/-- Locate a direction among a consecutive sequence of equal-width sectors. -/
theorem sector_index {m : ℕ} {a δ t : ℝ} (hδ : 0 < δ) (ht : a ≤ t)
    (hend : t < a + (m : ℝ) * δ) :
    ∃ i : Fin m, t ∈ Set.Ico (a + i.val * δ) (a + i.val * δ + δ) := by
  let q := (t - a) / δ
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht) hδ.le
  have hqm : q < m := (div_lt_iff₀ hδ).2 (by linarith)
  refine ⟨⟨⌊q⌋₊, (Nat.floor_lt hq).2 hqm⟩, ?_⟩
  have hlo := (le_div_iff₀ hδ).1 (Nat.floor_le hq)
  have hhi := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one q)
  exact ⟨by dsimp; linarith, by dsimp; linarith⟩

theorem sector_cover {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hπ : (n : ℝ) * δ = π)
    (a : ℝ) {v : ℂ} (hv : v ≠ 0) :
    ∃ k : Fin n, InSector (a + k.val * δ) δ v ∨ InSector (a + k.val * δ) δ (-v) := by
  obtain ⟨t, ht, he⟩ := halfturn_cover v a
  obtain ⟨k, hk⟩ := sector_index hδ ht.1 (hπ ▸ ht.2)
  exact ⟨k, he.imp (fun e ↦ ⟨t, hk, _, norm_pos_iff.mpr hv, e⟩)
    (fun e ↦ ⟨t, hk, _, norm_pos_iff.mpr hv, e⟩)⟩

end Erdos504
