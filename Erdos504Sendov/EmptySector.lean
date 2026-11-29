module

public import Erdos504Sendov.Support
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real Finset

private noncomputable def phaseFrom (a : ℝ) (v : ℂ) :=
  toIcoMod Real.two_pi_pos a v.arg

private theorem phase_mem (a : ℝ) (v : ℂ) : phaseFrom a v ∈ Set.Ico a (a+2*π) :=
  toIcoMod_mem_Ico _ _ _

private theorem phase_polar (a : ℝ) (v : ℂ) : v = ‖v‖ • ray (phaseFrom a v) := by
  have per : Function.Periodic ray (2*π) := ray_add_turn
  convert polar v using 2
  symm
  convert (per.zsmul (toIcoDiv Real.two_pi_pos a v.arg)) (phaseFrom a v) using 1
  unfold phaseFrom; rw [toIcoMod_add_toIcoDiv_zsmul]

private theorem phase_unique {a s : ℝ} {v : ℂ} (hs : s ∈ Set.Ico a (a+2*π))
    {r : ℝ} (hr : 0 < r) (he : v = r • ray s) : phaseFrom a v = s := by
  have hn : ‖v‖ = r := by rw [he, norm_smul, Real.norm_of_nonneg hr.le, ray,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hrep := phase_polar a v
  rw [hn, he] at hrep
  have hray : ray s = ray (phaseFrom a (r • ray s)) := (smul_right_injective _ hr.ne') hrep
  apply Circle.exp_injOn_Ico (by linarith : a + 2*π - a ≤ 2*π) (phase_mem a v) hs
  apply Subtype.ext
  rw [he]
  exact hray.symm

/-- Every vertex admits a double sector of width `δ` containing none of its incident lines. -/
theorem empty_sector {S : Finset ℂ} (hcard : 1 < S.card) {δ : ℝ}
    (hδπ : δ ≤ π)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < π - δ)
    (p : S) :
    ∃ b : ℝ, ∀ q : S, q ≠ p → ¬ InSector b δ (q.val-p.val) ∧ ¬ InSector b δ (p.val-q.val) := by
  classical
  let T := S.erase p.val
  have hT : T.Nonempty := by
    apply card_pos.mp
    simp only [T, card_erase_of_mem p.2]
    omega
  obtain ⟨o, ho⟩ := hT.exists_mem
  let a := (o-p.val).arg
  let pos (q : ℂ) := phaseFrom a (q-p.val)
  let neg (q : ℂ) := phaseFrom a (p.val-q)
  have ho' : pos o = a := toIcoMod_apply_left _ _
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image neg hT
  let U := T.filter fun q ↦ pos q ≤ neg r
  have hoU : o ∈ U := mem_filter.mpr ⟨ho, ho' ▸ (phase_mem a _).1⟩
  obtain ⟨l, hl, hmax⟩ := U.exists_max_image pos ⟨o,hoU⟩
  have hlT := (mem_filter.mp hl).1
  have hlr := (mem_filter.mp hl).2
  have gap : δ < neg r - pos l := by
    by_contra! h
    have he := hs l (mem_erase.mp hlT).2 p p.2 r (mem_erase.mp hr).2
      (mem_erase.mp hlT).1 (mem_erase.mp hr).1
    change InnerProductGeometry.angle (l-p.val) (r-p.val) < π-δ at he
    have e₁ := phase_polar a (l-p.val)
    have e₂ : r-p.val = -(‖p.val-r‖ • ray (neg r)) := by
      rw [← phase_polar a (p.val-r), neg_sub]
    rw [e₁, e₂, InnerProductGeometry.angle_neg_right,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (norm_pos_iff.mpr
        (sub_ne_zero.mpr (mem_erase.mp hlT).1)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (norm_pos_iff.mpr
        (sub_ne_zero.mpr (mem_erase.mp hr).1.symm)), InnerProductGeometry.angle_comm] at he
    change π - InnerProductGeometry.angle (ray (neg r)) (ray (pos l)) < π-δ at he
    rw [angle_ray_of_le hlr (h.trans hδπ)] at he
    linarith
  let b := (pos l + neg r - δ)/2
  have hblo : pos l < b := by dsimp [b]; linarith
  have hbhi : b + δ < neg r := by dsimp [b]; linarith
  have range (s : ℝ) (hh : s ∈ Set.Ico b (b+δ)) : s ∈ Set.Ico a (a+2*π) :=
    ⟨((phase_mem a (l-p.val)).1.trans hblo.le).trans hh.1,
      hh.2.trans (hbhi.trans (phase_mem a (p.val-r)).2)⟩
  refine ⟨b, fun q hqp ↦ ?_⟩
  have hq : q.val ∈ T := mem_erase.mpr ⟨fun e ↦ hqp (Subtype.ext e),q.2⟩
  constructor <;> rintro ⟨s, hh, R, hR, eq⟩
  · have e : pos q.val = s := phase_unique (range s hh) hR eq
    have hqU : q.val ∈ U := mem_filter.mpr ⟨hq, by rw [e]; exact (hh.2.trans hbhi).le⟩
    have := hmax q.val hqU
    linarith [hh.1]
  · have e : neg q.val = s := phase_unique (range s hh) hR eq
    have := hmin q.val hq
    linarith [hh.2]

end Erdos504
