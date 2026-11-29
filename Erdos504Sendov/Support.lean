module

public import Erdos504Sendov.Sectors
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real Finset

/-- All rays to the other vertices lie in one prescribed half-open semicircle. -/
def Supports (S : Finset ℂ) (p : S) (a : ℝ) : Prop :=
  ∀ q : S, q ≠ p → InSector a π (q.val - p.val)

theorem supports_unique {S : Finset ℂ} {p q : S} {a : ℝ} (hp : Supports S p a)
    (hq : Supports S q a) : p = q := by
  by_contra h
  have hf := hq p h
  have hr := hp q (Ne.symm h)
  have e := angle_gt_of_opposite (le_refl π) hf (by simpa using hr :
    InSector a π (-(p.val-q.val)))
  rw [sub_self, InnerProductGeometry.angle_self hf.nonzero] at e
  exact (lt_irrefl _) e

theorem ray_add_turn (s : ℝ) : ray (s + 2 * π) = ray s := by
  rw [show s + 2 * π = s + π + π by ring, ray_add_pi, ray_add_pi, neg_neg]

theorem sector_period (δ : ℝ) (v : ℂ) : Function.Periodic (fun a ↦ InSector a δ v) (2*π) := by
  intro a
  apply propext
  constructor
  · rintro ⟨s, ⟨h, h'⟩, r, hr, e⟩
    refine ⟨s - 2*π, ⟨by linarith, by linarith⟩, r, hr, ?_⟩
    rw [← ray_add_turn (s - 2*π), sub_add_cancel]
    exact e
  · rintro ⟨s, ⟨h,h'⟩, r, hr, e⟩
    exact ⟨s + 2*π, ⟨by linarith, by linarith⟩, r, hr, by rwa [ray_add_turn]⟩

theorem supports_period {S : Finset ℂ} (p : S) :
    Function.Periodic (Supports S p) (2 * π) := by
  intro a
  unfold Supports
  simp_rw [show ∀ v, InSector (a + 2 * π) π v = InSector a π v from fun v ↦ sector_period π v a]

/-- If the angle cap is strict then a supporting semicircle can rotate through an interval
strictly longer than the complementary angle. -/
theorem support_interval {S : Finset ℂ} (hcard : 1 < S.card) {δ : ℝ}
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < π - δ)
    {p : S} {a : ℝ} (h : Supports S p a) :
    ∃ u v : ℝ, δ < v-u ∧ ∀ t ∈ Set.Ioo u v, Supports S p t := by
  classical
  let T := S.erase p.val
  have hT : T.Nonempty := by
    apply card_pos.mp
    simp only [T, card_erase_of_mem p.2]
    omega
  have data (q : T) : InSector a π (q.val - p.val) := by
    have hq := mem_erase.mp q.2
    exact h ⟨_,hq.2⟩ (fun e ↦ hq.1 (congrArg Subtype.val e))
  choose ang hang r hr eq using data
  have hU : (univ : Finset T).Nonempty := by
    obtain ⟨q,hq⟩ := hT
    exact ⟨⟨q,hq⟩,mem_univ _⟩
  obtain ⟨l, _, hmin⟩ := univ.exists_min_image ang hU
  obtain ⟨b, _, hmax⟩ := univ.exists_max_image ang hU
  have hl := mem_erase.mp l.2
  have hb := mem_erase.mp b.2
  have hab := hs b.val hb.2 p.val p.2 l.val hl.2 hb.1 hl.1
  change InnerProductGeometry.angle (b.val - p.val) (l.val - p.val) < π - δ at hab
  rw [eq b, eq l, InnerProductGeometry.angle_smul_left_of_pos _ _ (hr b),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (hr l),
    angle_ray_of_le (hmin b (mem_univ _)) (by linarith [(hang b).2, (hang l).1])] at hab
  refine ⟨ang b - π, ang l, by linarith, fun t ht q hqp ↦ ?_⟩
  let q' : T := ⟨q.val, mem_erase.mpr ⟨fun e ↦ hqp (Subtype.ext e), q.2⟩⟩
  exact ⟨ang q', ⟨by linarith [ht.2, hmin q' (mem_univ _)], by linarith [ht.1, hmax q' (mem_univ _)]⟩,
    r q', hr q', eq q'⟩

/-- Every open interval longer than a grid step contains a representative of the periodic grid. -/
private theorem grid_hits {P : ℝ → Prop} {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ)
    (per : Function.Periodic P ((m : ℝ) * δ)) {u v : ℝ} (h : δ < v - u)
    (hp : ∀ t ∈ Set.Ioo u v, P t) (a : ℝ) :
    ∃ k : Fin m, P (a + k.val * δ) := by
  let l : ℤ := ⌊(u-a)/δ⌋ + 1
  have hl : u < a + (l : ℝ) * δ ∧ a + (l : ℝ) * δ < v := by
    have h₁ := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((u-a)/δ))
    have h₂ := (le_div_iff₀ hδ).1 (Int.floor_le ((u-a)/δ))
    dsimp [l]; push_cast
    constructor <;> linarith
  let rem := l % (m : ℤ)
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  have hr : 0 ≤ rem := Int.emod_nonneg _ hm'.ne'
  have hr' : rem < m := Int.emod_lt_of_pos _ hm'
  let k : Fin m := ⟨rem.toNat, by omega⟩
  refine ⟨k, ?_⟩
  have he : (l : ℝ) = (k.val : ℝ) + ((l / m : ℤ) : ℝ) * (m : ℝ) := by
    exact_mod_cast (show l = (k.val : ℤ) + (l / m) * m by
      have := Int.emod_add_mul_ediv l m
      dsimp [k]; rw [Int.toNat_of_nonneg hr]; simpa [rem, mul_comm] using this.symm)
  have e := hp _ hl
  rw [he, add_mul, ← add_assoc, mul_assoc, ← zsmul_eq_mul, (per.zsmul (l / m))] at e
  exact e

/-- Strict caps allow fewer than `m` supporting vertices when `m` grid steps fill a turn. -/
theorem card_supporting_lt {S : Finset ℂ} (hcard : 1 < S.card) {m : ℕ} (hm : 1 < m)
    {δ : ℝ} (hδ : 0 < δ) (hturn : (m : ℝ) * δ = 2*π)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < π - δ) :
    Nat.card {p : S // ∃ a, Supports S p a} < m := by
  classical
  let E := {p : S // ∃ a, Supports S p a}
  change Nat.card E < m
  by_cases hE : Nonempty E
  · obtain ⟨p⟩ := hE
    have intervals (q : E) := support_interval hcard hs q.2.choose_spec
    obtain ⟨u,v,hu,hp⟩ := intervals p
    let a := (u + v - δ)/2
    have ha : Supports S p.val a := hp _ ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have ha' : Supports S p.val (a + δ) := hp _ ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have exists_index (q : E) : ∃ i : Fin m, Supports S q.val (a + i.val * δ) := by
      obtain ⟨u',v',h',hq⟩ := intervals q
      exact grid_hits (by omega) hδ (hturn ▸ supports_period q.val) h' hq a
    let f (q : E) : Fin m := if q = p then ⟨0,by omega⟩ else (exists_index q).choose
    have hf (q : E) : Supports S q.val (a + (f q).val * δ) := by
      by_cases eq : q = p
      · subst q; simpa [f] using ha
      · simpa [f,eq] using (exists_index q).choose_spec
    have hinj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (supports_unique (hf x) (e ▸ hf y))
    have hnotsur : ¬Function.Surjective f := by
      intro sur
      let one : Fin m := ⟨1,hm⟩
      obtain ⟨q, eq⟩ := sur one
      have he := hf q
      rw [eq] at he
      have hq : q = p := Subtype.ext (supports_unique he (by simpa [one] using ha'))
      subst q
      have hval := congrArg Fin.val eq
      simp [f,one] at hval
    simpa [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f hinj hnotsur
  · let : IsEmpty E := not_nonempty_iff.mp hE
    simpa using (show 0 < m by omega)

end Erdos504
