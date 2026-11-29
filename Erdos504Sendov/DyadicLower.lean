module

public import Erdos504Sendov.Sectors
public import Erdos504Sendov.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real

/-- Encode each vertex by which of the positive sectors have outgoing rays. -/
noncomputable def sectorCode {n : ℕ} (a δ : ℝ) (S : Finset ℂ) (x : S) (k : Fin n) : Bool := by
  classical
  exact decide (∃ y ∈ S, InSector (a + k.val * δ) δ (y - x.val))

theorem sectorCode_diff {n : ℕ} {δ a : ℝ} {S : Finset ℂ} (hδ : δ ≤ π)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < π - δ)
    {x z : S} {k : Fin n} (edge : InSector (a + k.val * δ) δ (x.val - z.val)) :
    sectorCode a δ S x k ≠ sectorCode a δ S z k := by
  classical
  have hz : sectorCode a δ S z k = true := decide_eq_true ⟨_, x.2, edge⟩
  rw [hz, Ne, sectorCode, decide_eq_true_eq]
  rintro ⟨y, hy, he⟩
  have hl := angle_gt_of_opposite hδ he
    (show InSector (a + k.val * δ) δ (-(z.val - x.val)) by simpa using edge)
  exact hl.not_gt (hs y hy x.val x.2 z.val z.2 (sub_ne_zero.mp he.nonzero)
    (sub_ne_zero.mp edge.nonzero).symm)

theorem sectorCode_injective {n : ℕ} {δ : ℝ} (a : ℝ) {S : Finset ℂ} (hδ : 0 < δ)
    (hδπ : δ ≤ π) (hπ : (n : ℝ) * δ = π)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < π - δ) :
    Function.Injective (sectorCode (n := n) a δ S) := by
  intro x z eq
  by_contra h
  have hxz : x.val ≠ z.val := fun e ↦ h (Subtype.ext e)
  obtain ⟨k, h | h⟩ := sector_cover hδ hπ a (sub_ne_zero.mpr hxz)
  · exact sectorCode_diff hδπ hs h (congrFun eq k)
  · have e : InSector (a + k.val * δ) δ (z.val - x.val) := by simpa using h
    exact sectorCode_diff hδπ hs e (congrFun eq.symm k)

/-- At a leftmost vertex all outgoing arguments lie in a semicircle. Their full
spread is the angle between the two extreme rays. -/
private theorem extreme_fan {δ : ℝ} {S : Finset ℂ} (hsize : 1 < S.card)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < π - δ) :
    ∃ p ∈ S, ∃ a : ℝ, ∀ q ∈ S, q ≠ p →
      (q - p).arg ∈ Set.Ico a (a + (π - δ)) := by
  classical
  obtain ⟨p, hp, hm⟩ := S.exists_min_image Complex.re (Finset.card_pos.mp (by omega))
  let T := S.erase p
  have ht : T.Nonempty := by
    apply Finset.card_pos.mp
    simp only [T, Finset.card_erase_of_mem hp]
    omega
  obtain ⟨l, hl, hmin⟩ := T.exists_min_image (fun q ↦ (q - p).arg) ht
  obtain ⟨r, hr, hmax⟩ := T.exists_max_image (fun q ↦ (q - p).arg) ht
  have hbound (q : ℂ) (hq : q ∈ T) : |(q - p).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (sub_nonneg.mpr (hm _ (Finset.mem_erase.mp hq).2))
  have hle := hmin r hr
  have hgap : (r - p).arg - (l - p).arg < π - δ := by
    have h := hs r (Finset.mem_erase.mp hr).2 p hp l (Finset.mem_erase.mp hl).2
      (Finset.mem_erase.mp hr).1 (Finset.mem_erase.mp hl).1
    change InnerProductGeometry.angle (r - p) (l - p) < π - δ at h
    conv at h => lhs; arg 1; rw [polar (r - p)]
    conv at h => lhs; arg 2; rw [polar (l - p)]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (norm_pos_iff.mpr
      (sub_ne_zero.mpr (Finset.mem_erase.mp hr).1)), InnerProductGeometry.angle_smul_right_of_pos _ _
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hl).1)), angle_ray_of_le hle
        (by linarith [(abs_le.mp (hbound r hr)).2, (abs_le.mp (hbound l hl)).1])] at h
    exact h
  refine ⟨p, hp, (l - p).arg, fun q hq hne ↦ ?_⟩
  have hq' : q ∈ T := Finset.mem_erase.mpr ⟨hne, hq⟩
  exact ⟨hmin q hq', by linarith [show (q - p).arg ≤ (r - p).arg from hmax q hq']⟩

theorem dyadic_lower {n : ℕ} (hn : 3 ≤ n) :
    (1 - 1 / (n : ℝ)) * π ≤ minimaxAngle (2 ^ n) := by
  classical
  let δ := π / (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ : 0 < δ := div_pos Real.pi_pos hn'
  have hπ : (n : ℝ) * δ = π := by dsimp [δ]; field_simp
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hδπ : δ < π := by nlinarith [mul_pos (sub_pos.mpr hn₁) hδ]
  have heq : (1 - 1 / (n : ℝ)) * π = π - δ := by dsimp [δ]; ring
  rw [heq]
  apply Admissible.le_minimaxAngle
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro S hS
  by_contra! h
  have hs (x : ℂ) (hx : x ∈ S) (z : ℂ) (hz : z ∈ S) (y : ℂ) (hy : y ∈ S)
      (hxz : x ≠ z) (hyz : y ≠ z) : EuclideanGeometry.angle x z y < π - δ := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [EuclideanGeometry.angle_self_of_ne hxz]
      linarith
    · exact h x hx z hz y hy hxz hyz hxy
  have hsize : 1 < S.card := by
    rw [hS]
    exact one_lt_pow₀ (by decide) (by omega)
  obtain ⟨p, hp, a, hfan⟩ := extreme_fan hsize hs
  let p' : S := ⟨p, hp⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let c := sectorCode (n := n) a δ S
  have bij := (Fintype.bijective_iff_injective_and_card c).2
    ⟨sectorCode_injective a hδ hδπ.le hπ hs, by simpa using hS⟩
  let ghost (k : Fin n) := if k = last then !(c p' k) else c p' k
  obtain ⟨q, hq⟩ := bij.surjective ghost
  have hne : q.val ≠ p := by
    intro e
    have e' : q = p' := Subtype.ext e
    have eq := congrFun hq last
    simp [ghost, e'] at eq
  have hf := hfan q.val q.2 hne
  have hncast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨j, hj⟩ := sector_index (m := n - 1) hδ hf.1
    (show (q.val - p).arg < a + ((n - 1 : ℕ) : ℝ) * δ by rw [hncast]; nlinarith [hf.2])
  let k : Fin n := ⟨j.val, by omega⟩
  have hk : k ≠ last := by
    intro e
    have eq := congrArg Fin.val e
    change j.val = n - 1 at eq
    omega
  have hsec : InSector (a + k.val * δ) δ (q.val - p'.val) :=
    ⟨_, hj, _, norm_pos_iff.mpr (sub_ne_zero.mpr hne), polar _⟩
  exact sectorCode_diff hδπ.le hs hsec (by simpa [ghost, hk, c] using congrFun hq k)

end Erdos504
