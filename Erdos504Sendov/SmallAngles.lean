module

public import Erdos504Sendov.Support
public import Erdos504Sendov.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real Finset

/-- Below 120 degrees, all rays at a vertex lie in a common semicircle. -/
private theorem support_of_small_angles {S : Finset ℂ} (hsize : 1 < S.card)
    {A : ℝ} (hA : 3*A ≤ 2*π)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < A)
    (p : S) : ∃ a, Supports S p a := by
  classical
  let T := S.erase p.val
  have Tne : T.Nonempty := by
    apply card_pos.mp
    simp only [T, card_erase_of_mem p.2]; omega
  obtain ⟨o,ho⟩ := Tne.exists_mem
  let d := o - p.val
  have hd : d ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ho).1
  let w (x : ℂ) := (x-p.val)/d
  let ang (x : ℂ) := (w x).arg
  have hw (x : ℂ) (hx : x ∈ T) : w x ≠ 0 := div_ne_zero (sub_ne_zero.mpr (mem_erase.mp hx).1) hd
  have each (x : ℂ) (hx : x ∈ T) : |ang x| < A := by
    have h := hs x (mem_erase.mp hx).2 p p.2 o (mem_erase.mp ho).2 (mem_erase.mp hx).1 (mem_erase.mp ho).1
    change InnerProductGeometry.angle (x-p.val) d < A at h
    rwa [Complex.angle_eq_abs_arg (sub_ne_zero.mpr (mem_erase.mp hx).1) hd] at h
  obtain ⟨b,hb,hmax⟩ := T.exists_max_image ang Tne
  obtain ⟨l,hl,hmin⟩ := T.exists_min_image ang Tne
  have hbl : ang l ≤ ang b := hmin b hb
  have pair : InnerProductGeometry.angle (ray (ang b)) (ray (ang l)) < A := by
    have h := hs b (mem_erase.mp hb).2 p p.2 l (mem_erase.mp hl).2 (mem_erase.mp hb).1 (mem_erase.mp hl).1
    change InnerProductGeometry.angle (b-p.val) (l-p.val) < A at h
    have e : InnerProductGeometry.angle (w b) (w l) < A := by
      simpa [w, div_eq_mul_inv, Complex.angle_mul_right (inv_ne_zero hd)] using h
    conv at e => lhs; arg 1; rw [polar (w b)]
    conv at e => lhs; arg 2; rw [polar (w l)]
    rwa [InnerProductGeometry.angle_smul_left_of_pos _ _ (norm_pos_iff.mpr (hw b hb)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (norm_pos_iff.mpr (hw l hl))] at e
  have span : ang b - ang l < π := by
    by_contra! h
    have hu : ang b - ang l < 2*A := by
      linarith [(abs_lt.mp (each b hb)).2,(abs_lt.mp (each l hl)).1]
    have hle : ang b ≤ ang l + 2*π := by linarith [Real.pi_pos]
    rw [← ray_add_turn (ang l), InnerProductGeometry.angle_comm,
      angle_ray_of_le hle (by linarith)] at pair
    linarith
  refine ⟨d.arg + ang l, fun q hq ↦ ?_⟩
  have hqT : q.val ∈ T := mem_erase.mpr ⟨fun e ↦ hq (Subtype.ext e),q.2⟩
  refine ⟨d.arg + ang q.val, ⟨by linarith [hmin q.val hqT], by linarith [hmax q.val hqT]⟩,
    ‖d‖ * ‖w q.val‖, mul_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr (hw q.val hqT)), ?_⟩
  have e₁ := Complex.norm_mul_exp_arg_mul_I d
  have e₂ := Complex.norm_mul_exp_arg_mul_I (w q.val)
  have e₃ : w q.val * d = q.val-p.val := div_mul_cancel₀ _ hd
  change q.val-p.val = ((‖d‖ * ‖w q.val‖ : ℝ) : ℂ) * ray (d.arg + (w q.val).arg)
  simp only [ray, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  calc
    q.val - p.val = w q.val * d := e₃.symm
    _ = _ := by conv_lhs => rw [← e₂, ← e₁]
                ring

/-- Convexity forces the sharp polygonal lower bound for at most six points. -/
theorem small_polygon_lower {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 6) :
    π - 2*π/(m : ℝ) ≤ minimaxAngle m := by
  classical
  let δ := 2*π/(m : ℝ)
  have hpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hturn : (m : ℝ)*δ = 2*π := by dsimp [δ]; field_simp
  have hδπ : δ < π := by
    have h : 2 < (m : ℝ) := by exact_mod_cast hm
    nlinarith [mul_pos (sub_pos.mpr h) hδ]
  apply Admissible.le_minimaxAngle
  refine ⟨⟨by change 0 ≤ π-δ; linarith, by change π-δ ≤ π; linarith⟩,?_⟩
  intro S hS
  by_contra! bad
  have hs (x : ℂ) (hx : x ∈ S) (z : ℂ) (hz : z ∈ S) (y : ℂ) (hy : y ∈ S)
      (hxz : x ≠ z) (hyz : y ≠ z) : EuclideanGeometry.angle x z y < π-δ := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [EuclideanGeometry.angle_self_of_ne hxz]; linarith
    · exact bad x hx z hz y hy hxz hyz hxy
  have hsize : 1 < S.card := by omega
  have hA : 3*(π-δ) ≤ 2*π := by
    have h : (m : ℝ) ≤ 6 := by exact_mod_cast hm'
    nlinarith [mul_le_mul_of_nonneg_right h hδ.le]
  let E := {p : S // ∃ a, Supports S p a}
  let f (p : S) : E := ⟨p, support_of_small_angles hsize hA hs p⟩
  have hle := Fintype.card_le_of_injective f (show Function.Injective f from fun _ _ e ↦ congrArg Subtype.val e)
  have hlt := card_supporting_lt hsize (show 1 < m by omega) hδ hturn hs
  rw [Nat.card_eq_fintype_card] at hlt
  rw [Fintype.card_coe] at hle
  exact Nat.not_lt_of_ge (hS ▸ hle) hlt

end Erdos504
