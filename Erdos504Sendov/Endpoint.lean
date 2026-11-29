module

public import Erdos504Sendov.ErdosSzekeres
public import Erdos504Sendov.EmptySector
import Mathlib.Tactic

@[expose] public section

namespace Erdos504
open Real

/-- An absent line direction imposes no restriction on its assigned bit. -/
private def Fits {n : ℕ} (a δ : ℝ) (S : Finset ℂ) (x : S) (word : Fin n → Bool) : Prop :=
  ∀ y : S, y ≠ x → ∃ k : Fin n, InSector (a + k.val * δ) δ
    (if word k then y.val - x.val else x.val - y.val)

private theorem actual_bits {n : ℕ} {a δ : ℝ} {S : Finset ℂ} (hδ : 0 < δ)
    (hδπ : δ ≤ π) (hπ : (n : ℝ) * δ = π)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → EuclideanGeometry.angle x z y < π - δ)
    (x : S) : Fits a δ S x (sectorCode (n := n) a δ S x) := by
  classical
  intro y h
  have he : y.val ≠ x.val := fun e ↦ h (Subtype.ext e)
  obtain ⟨k, pos | neg⟩ := sector_cover hδ hπ a (sub_ne_zero.mpr he)
  · refine ⟨k, ?_⟩
    have bit : sectorCode a δ S x k = true := decide_eq_true ⟨y.val,y.2,pos⟩
    simpa [bit] using pos
  · have neg' : InSector (a + k.val * δ) δ (x.val - y.val) := by simpa using neg
    have bit : sectorCode a δ S y k = true := decide_eq_true ⟨x.val,x.2,neg'⟩
    have hdiff := sectorCode_diff hδπ hs neg'
    rw [bit] at hdiff
    refine ⟨k, ?_⟩
    cases e : sectorCode a δ S x k <;> simp_all


private def pattern {n : ℕ} (i : Fin n × Bool) (k : Fin n) : Bool :=
  if i.1 ≤ k then i.2 else !i.2

private theorem pattern_injective {n : ℕ} (hn : 0 < n) : Function.Injective (@pattern n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  let last : Fin n := ⟨n-1, by omega⟩
  have hl (k : Fin n) : k ≤ last := by change k.val ≤ n-1; omega
  have hb := congrFun eq last
  simp [pattern, hl] at hb
  subst c
  suffices i = j by simp [this]
  rcases lt_trichotomy i j with hij | hij | hij
  · have e := congrFun eq i
    simp [pattern, not_le.mpr hij] at e
  · exact hij
  · have e := congrFun eq j
    simp [pattern, not_le.mpr hij] at e

private theorem sector_flip {b δ : ℝ} {v : ℂ} (h : InSector b δ v) :
    InSector (b+π) δ (-v) := by
  obtain ⟨s,⟨hs,hs'⟩,r,hr,rfl⟩ := h
  exact ⟨s+π, ⟨by linarith,by linarith⟩, r,hr,by rw [ray_add_pi,smul_neg]⟩

private theorem fit_half {n : ℕ} {a δ : ℝ} (hδ : 0 < δ) (hπ : (n : ℝ) * δ = π)
    (i k : Fin n) {v : ℂ}
    (h : InSector (a + k.val * δ) δ (if i ≤ k then v else -v)) :
    InSector (a + i.val * δ) π v := by
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hi : 0 ≤ (i.val : ℝ) := by positivity
  have hk₀ : 0 ≤ (k.val : ℝ) := by positivity
  by_cases hle : i ≤ k
  · rw [ite_eq_left hle] at h
    obtain ⟨s,⟨hs,hs'⟩,r,hr,e⟩ := h
    have hi' : (i.val : ℝ) ≤ k.val := by exact_mod_cast hle
    refine ⟨s, ⟨by linarith [mul_le_mul_of_nonneg_right hi' hδ.le],
      by nlinarith [mul_nonneg hi hδ.le, mul_nonneg (sub_nonneg.mpr hk) hδ.le]⟩,r,hr,e⟩
  · rw [ite_eq_right hle] at h
    have hf := sector_flip h
    rw [neg_neg] at hf
    obtain ⟨s,⟨hs,hs'⟩,r,hr,e⟩ := hf
    have hk' : (k.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (lt_of_not_ge hle)
    have hi' : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    refine ⟨s, ⟨by nlinarith [mul_nonneg hk₀ hδ.le, mul_le_mul_of_nonneg_right hi' hδ.le],
      by nlinarith [mul_le_mul_of_nonneg_right hk' hδ.le]⟩,r,hr,e⟩

private theorem supports_of_pattern {n : ℕ} {S : Finset ℂ} {a δ : ℝ}
    (hδ : 0 < δ) (hπ : (n : ℝ) * δ = π) {x : S} {i : Fin n × Bool}
    (h : Fits a δ S x (pattern i)) : ∃ b, Supports S x b := by
  rcases i with ⟨i,b⟩
  cases b
  · refine ⟨a + i.val * δ + π, fun y hy ↦ ?_⟩
    obtain ⟨k,hk⟩ := h y hy
    have hh : InSector (a + k.val * δ) δ (if i ≤ k then x.val-y.val else -(x.val-y.val)) := by
      by_cases he : i ≤ k <;> simpa [pattern,he] using hk
    simpa using sector_flip (fit_half hδ hπ i k hh)
  · refine ⟨a + i.val * δ, fun y hy ↦ ?_⟩
    obtain ⟨k,hk⟩ := h y hy
    apply fit_half hδ hπ i k
    by_cases he : i ≤ k <;> simpa [pattern,he] using hk

private theorem two_mul_le_power_sub_one {n : ℕ} (hn : 3 ≤ n) : 2*n ≤ 2^n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    omega

theorem endpoint_lower {n : ℕ} (hn : 3 ≤ n) :
    (1 - 1 / (n : ℝ)) * π ≤ minimaxAngle (2^n-1) := by
  classical
  let δ := π / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδ : 0 < δ := div_pos Real.pi_pos hn'
  have hπ : (n : ℝ)*δ = π := by dsimp [δ]; field_simp
  have hturn : ((2*n : ℕ) : ℝ)*δ = 2*π := by push_cast; linarith
  have hδπ : δ < π := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    nlinarith [mul_pos (sub_pos.mpr h) hδ]
  have eq : (1 - 1 / (n : ℝ)) * π = π-δ := by dsimp [δ]; ring
  rw [eq]
  apply Admissible.le_minimaxAngle
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  intro S hS
  by_contra! bad
  have hs (x : ℂ) (hx : x ∈ S) (z : ℂ) (hz : z ∈ S) (y : ℂ) (hy : y ∈ S)
      (hxz : x ≠ z) (hyz : y ≠ z) : EuclideanGeometry.angle x z y < π-δ := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [EuclideanGeometry.angle_self_of_ne hxz]; linarith
    · exact bad x hx z hz y hy hxz hyz hxy
  have hcap := two_mul_le_power_sub_one hn
  have hsize : 1 < S.card := by omega
  let E := {p : S // ∃ b, Supports S p b}
  have hsmall : Fintype.card E < 2*n := by
    simpa [E, Nat.card_eq_fintype_card] using card_supporting_lt hsize (show 1 < 2*n by omega) hδ hturn hs
  obtain ⟨p,hp⟩ : ∃ p : S, ¬∃ b, Supports S p b := by
    by_contra! every
    let f (p : S) : E := ⟨p,every p⟩
    have hinj : Function.Injective f := fun _ _ e ↦ congrArg Subtype.val e
    have h := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_coe] at h
    omega
  obtain ⟨a,empty⟩ := empty_sector hsize hδπ.le hs p
  let c := sectorCode (n := n) a δ S
  let zero : Fin n := ⟨0,by omega⟩
  let ghost (k : Fin n) := if k = zero then !(c p k) else c p k
  have hexcl {q : S} (hne : q ≠ p) {k : Fin n}
      (h : InSector (a + k.val*δ) δ (q.val-p.val) ∨ InSector (a + k.val*δ) δ (p.val-q.val)) :
      k ≠ zero := by
    rintro rfl
    simp only [zero,Nat.cast_zero,zero_mul,add_zero] at h
    exact h.elim (empty q hne).1 (empty q hne).2
  have fitsGhost : Fits a δ S p ghost := by
    intro q hne
    obtain ⟨k,h⟩ := actual_bits (n := n) (a := a) hδ hδπ.le hπ hs p q hne
    have hk : k ≠ zero := hexcl hne (by cases e : c p k
                                         <;> simp [c] at e <;> simp [e] at h <;> tauto)
    exact ⟨k,by simpa [ghost,hk,c] using h⟩
  have hdiff (q : S) : c q ≠ ghost := by
    intro eq
    by_cases hqp : q = p
    · subst q; have := congrFun eq zero; simp [ghost] at this
    · obtain ⟨k,h | h⟩ := sector_cover hδ hπ a
          (sub_ne_zero.mpr (show q.val ≠ p.val from fun e ↦ hqp (Subtype.ext e)))
      · have hk := hexcl hqp (Or.inl h)
        exact sectorCode_diff hδπ.le hs h (by simpa [ghost,hk,c] using congrFun eq k)
      · have h' : InSector (a + k.val * δ) δ (p.val-q.val) := by simpa using h
        have hk := hexcl hqp (Or.inr h')
        exact sectorCode_diff hδπ.le hs h' (by simpa [ghost,hk,c] using (congrFun eq k).symm)
  let f : Option S → Fin n → Bool := Option.elim' ghost c
  have hinj : Function.Injective f := by
    rintro (_ | x) (_ | y) e
    · rfl
    · exact False.elim (hdiff y e.symm)
    · exact False.elim (hdiff x e)
    · exact congrArg some (sectorCode_injective a hδ hδπ.le hπ hs e)
  have hbij := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj,by simp [hS]; have hpow := Nat.two_pow_pos n; omega⟩
  have sur (i : Fin n × Bool) : ∃ q : E, c q.val = pattern i := by
    obtain ⟨q,eq⟩ := hbij.surjective (pattern i)
    cases q with
    | none =>
      change ghost = pattern i at eq
      exact False.elim (hp (supports_of_pattern hδ hπ (eq ▸ fitsGhost)))
    | some q =>
      change c q = pattern i at eq
      have hf : Fits a δ S q (pattern i) := eq ▸ actual_bits hδ hδπ.le hπ hs q
      exact ⟨⟨q,supports_of_pattern hδ hπ hf⟩,eq⟩
  let g (i : Fin n × Bool) : E := (sur i).choose
  have hg : Function.Injective g := by
    intro i j e
    apply pattern_injective (by omega : 0 < n)
    calc
      pattern i = c (g i).val := (sur i).choose_spec.symm
      _ = c (g j).val := by rw [e]
      _ = pattern j := (sur j).choose_spec
  have hlarge := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hlarge
  omega

theorem erdos_504.variants.endpoint {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n - 1) = (1 - 1 / (n : ℝ)) * π := by
  apply le_antisymm _ (endpoint_lower hn)
  exact (minimaxAngle_mono (by have := two_mul_le_power_sub_one hn; omega) (Nat.sub_le _ 1)).trans
    (dyadic_upper hn)

end Erdos504
