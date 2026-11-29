module

public import Erdos504Sendov.SendovBounds
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real EuclideanGeometry Finset

/-- Choose a linear projection with distinct values on the given finite point set. -/
private theorem projection_injective (S : Finset ℂ) :
    ∃ c : ℝ, Set.InjOn (fun z : ℂ ↦ z.re + c * z.im) S := by
  classical
  let forbidden := (S ×ˢ S).image fun (p : ℂ × ℂ) ↦ (p.2.re - p.1.re) / (p.1.im - p.2.im)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset forbidden
  refine ⟨c, fun x hx y hy eq ↦ ?_⟩
  by_cases hi : x.im = y.im
  · apply Complex.ext _ hi
    simp only [hi, add_left_inj] at eq
    exact eq
  · exfalso
    apply hc
    exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩,
      (div_eq_iff (sub_ne_zero.mpr hi)).2 (by dsimp at eq ⊢; linarith)⟩

/-- Tilt the projection as the imaginary coordinate contracts to zero. -/
private noncomputable def flatten (c t : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re + t * c * z.im, (1 - t) * z.im⟩

private theorem flatten_injective {c : ℝ} {S : Finset ℂ}
    (hc : Set.InjOn (fun z : ℂ ↦ z.re + c * z.im) S) (t : ℝ) :
    Set.InjOn (flatten c t) S := by
  intro x hx y hy h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  change x.re + t * c * x.im = y.re + t * c * y.im at hre
  change (1-t) * x.im = (1-t) * y.im at him
  by_cases ht : t = 1
  · subst t
    exact hc hx hy (by simpa using hre)
  · have hi := mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht)) him
    exact Complex.ext (by simpa [hi] using hre) hi

private theorem no_collinear_triples {S : Finset ℂ} {A : ℝ} (hA : A < π)
    (cap : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y ≤ A) :
    ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → ¬Collinear ℝ ({x,z,y} : Set ℂ) := by
  intro x hx z hz y hy hxz hyz hxy col
  rcases col.wbtw_or_wbtw_or_wbtw with h | h | h
  · have b : Sbtw ℝ x z y := ⟨h, hxz.symm, hyz.symm⟩
    linarith [b.angle₁₂₃_eq_pi, cap x hx z hz y hy hxz hyz hxy]
  · have b : Sbtw ℝ z y x := ⟨h, hyz, hxy.symm⟩
    linarith [b.angle₁₂₃_eq_pi, cap z hz y hy x hx hyz.symm hxy hxz.symm]
  · have b : Sbtw ℝ y x z := ⟨h, hxy, hxz⟩
    linarith [b.angle₁₂₃_eq_pi, cap y hy x hx z hz hxy.symm hxz.symm hyz]

/-- Deform a configuration with smaller angles to a straight line. Along this path the finite
maximum varies continuously, so any intermediate value is attained by a configuration. -/
private theorem configuration_at_angle {N : ℕ} (hN : 3 ≤ N) {A : ℝ}
    (hA : A ∈ Set.Ico 0 π) (hmin : minimaxAngle N < A) :
    ∃ S : Finset ℂ, S.card = N ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y ≤ A) ∧
      (∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ angle x z y = A) ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → ¬Collinear ℝ ({x,z,y} : Set ℂ)) := by
  classical
  obtain ⟨S, hS, small⟩ : ∃ S : Finset ℂ, S.card = N ∧
      ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y < A := by
    by_contra! no
    exact hmin.not_ge (Admissible.le_minimaxAngle ⟨⟨hA.1, hA.2.le⟩, no⟩)
  obtain ⟨c, hc⟩ := projection_injective S
  let f := flatten c
  have inj (t : ℝ) : Set.InjOn (f t) S := flatten_injective hc t
  let T := (S ×ˢ (S ×ˢ S)).filter fun p ↦ p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.2.1 ∧ p.1 ≠ p.2.2
  have memT {x z y : ℂ} : (x,z,y) ∈ T ↔
      (x ∈ S ∧ z ∈ S ∧ y ∈ S) ∧ x ≠ z ∧ y ≠ z ∧ x ≠ y := by simp [T]
  have hT : T.Nonempty := by
    obtain ⟨x,hx,z,hz,y,hy,hxz,hyz,hxy,_⟩ := (zero_admissible hN).2 S hS
    exact ⟨(x,z,y), memT.mpr ⟨⟨hx,hz,hy⟩,hxz,hyz,hxy⟩⟩
  let g (p : ℂ × ℂ × ℂ) (t : ℝ) := angle (f t p.1) (f t p.2.1) (f t p.2.2)
  let M (t : ℝ) := T.sup' hT fun p ↦ g p t
  have cap (t : ℝ) : ∀ x ∈ S.image (f t), ∀ z ∈ S.image (f t), ∀ y ∈ S.image (f t),
      x ≠ z → y ≠ z → x ≠ y → angle x z y ≤ M t := by
    intro x hx z hz y hy h1 h2 h3
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact le_sup' (fun p ↦ g p t) (memT.mpr ⟨⟨hi,hj,hk⟩,ne_of_apply_ne _ h1,
      ne_of_apply_ne _ h2,ne_of_apply_ne _ h3⟩)
  have hcont : ContinuousOn M (Set.Icc 0 1) := by
    apply ContinuousOn.finset_sup'_apply hT
    rintro ⟨x,z,y⟩ hp t _
    obtain ⟨⟨hx,hz,hy⟩,hxz,hyz,_⟩ := memT.mp hp
    apply (EuclideanGeometry.continuousAt_angle (x := (f t x, f t z, f t y))
      (fun h ↦ hxz (inj t hx hz h)) (fun h ↦ hyz (inj t hy hz h))).comp_continuousWithinAt
      (f := fun s ↦ (f s x, f s z, f s y))
    apply Continuous.continuousWithinAt
    simp only [f, flatten, Complex.mk_eq_add_mul_I]
    fun_prop
  have hstart : M 0 < A := by
    unfold M
    rw [Finset.sup'_lt_iff]
    rintro ⟨x,z,y⟩ hp
    obtain ⟨⟨hx,hz,hy⟩,hxz,hyz,hxy⟩ := memT.mp hp
    simpa [g,f,flatten] using small x hx z hz y hy hxz hyz hxy
  have hend : π ≤ M 1 := by
    by_contra! h
    obtain ⟨⟨x,z,y⟩,hp⟩ := hT
    obtain ⟨⟨hx,hz,hy⟩,hxz,hyz,hxy⟩ := memT.mp hp
    apply no_collinear_triples h (cap 1) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hz)
      _ (mem_image_of_mem _ hy) (fun e ↦ hxz (inj 1 hx hz e)) (fun e ↦ hyz (inj 1 hy hz e))
      (fun e ↦ hxy (inj 1 hx hy e))
    apply (collinear_iff_exists_forall_eq_smul_vadd _).2
    refine ⟨0, 1, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    refine ⟨p.re, ?_⟩
    rcases hp with rfl | rfl | rfl <;> apply Complex.ext <;> simp [f, flatten, Complex.real_smul]
  obtain ⟨t, _, et⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
    (show A ∈ Set.Icc (M 0) (M 1) from ⟨hstart.le,hA.2.le.trans hend⟩)
  have bound := cap t
  rw [et] at bound
  refine ⟨S.image (f t), (card_image_of_injOn (inj t)).trans hS, bound, ?_, no_collinear_triples hA.2 bound⟩
  obtain ⟨⟨x,z,y⟩, hp, heq⟩ := exists_mem_eq_sup' hT (fun p ↦ g p t)
  obtain ⟨⟨hx,hz,hy⟩,hxz,hyz,hxy⟩ := memT.mp hp
  exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hz,_,mem_image_of_mem _ hy,
    fun e ↦ hxz (inj t hx hz e),fun e ↦ hyz (inj t hy hz e),fun e ↦ hxy (inj t hx hy e),heq.symm.trans et⟩

/-- In the paper's case s.2, 5 primitive circles violate the fixed-s maximum in the induction. -/
theorem sendov_s2_five :
    ∃ (S : Finset ℂ) (A u : ℝ), S.card = 5 ∧ u = 11 / 2 ∧ 5 ≤ u ∧ u < 6 ∧
      A = (1 - 2 / u) * π ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y ≤ A) ∧
      (∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ angle x z y = A) ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → ¬Collinear ℝ ({x, z, y} : Set ℂ)) ∧
      ¬((S.card : ℝ) ≤ (2 : ℝ) ^ 2 + (2 : ℝ) ^ (2 - (S.card : ℤ) + 1)) := by
  let u : ℝ := 11 / 2
  let A := (1 - 2 / u) * π
  have hA : A ∈ Set.Ico 0 π := by
    dsimp [A, u]; norm_num; constructor <;> linarith [Real.pi_pos]
  have hmin : minimaxAngle 5 < A := by
    dsimp [A, u]
    have e := sendov_three (N := 5) (by decide) (by decide)
    norm_num at e ⊢
    linarith [Real.pi_pos]
  obtain ⟨S, hS, cap, attained, normal⟩ := configuration_at_angle (by decide : 3 ≤ 5) hA hmin
  refine ⟨S, A, u, hS, rfl, by norm_num [u], by norm_num [u], rfl, cap, attained, normal, ?_⟩
  rw [hS]; norm_num

/-- In the paper's case s.2, 10 primitive circles violate the fixed-s maximum in the induction. -/
theorem sendov_s2_ten :
    ∃ (S : Finset ℂ) (A u : ℝ), S.card = 10 ∧ u = 15 / 2 ∧ 7 ≤ u ∧ u < 8 ∧
      A = (1 - 2 / u) * π ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → angle x z y ≤ A) ∧
      (∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ angle x z y = A) ∧
      (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y → ¬Collinear ℝ ({x, z, y} : Set ℂ)) ∧
      ¬((S.card : ℝ) ≤ (2 : ℝ) ^ 3 + (2 : ℝ) ^ (3 - (S.card : ℤ) + 1)) := by
  let u : ℝ := 15 / 2
  let A := (1 - 2 / u) * π
  have hA : A ∈ Set.Ico 0 π := by
    dsimp [A, u]; norm_num; constructor <;> linarith [Real.pi_pos]
  have hmin : minimaxAngle 10 < A := by
    dsimp [A, u]
    have h := sendov_upper (n := 4) (N := 10) (by decide) (by decide) (by decide)
    norm_num at h ⊢
    linarith [Real.pi_pos]
  obtain ⟨S, hS, cap, attained, normal⟩ := configuration_at_angle (by decide : 3 ≤ 10) hA hmin
  refine ⟨S, A, u, hS, rfl, by norm_num [u], by norm_num [u], rfl, cap, attained, normal, ?_⟩
  rw [hS]; norm_num

end Erdos504
