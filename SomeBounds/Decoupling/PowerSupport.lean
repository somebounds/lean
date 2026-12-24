import Mathlib

/-! The derivative of the difference of powers is either convex or concave. -/
noncomputable section
open Real Set
namespace SomeBounds.Decoupling.Burkholder

variable {p c x : ℝ}

def pivot (c : ℝ) := c / (1+c)
def gain (p c x : ℝ) := x ^ p - c ^ p * (1-x) ^ p
def rate (p c x : ℝ) := x ^ (p-1) + c ^ p * (1-x) ^ (p-1)

lemma pivot_pos (hc : 0 < c) : 0 < pivot c := by unfold pivot; positivity

lemma pivot_lt (hc : 0 < c) : pivot c < 1 := by
  unfold pivot
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma at_pivot (hc : 0 < c) (p : ℝ) :
    gain p c (pivot c) = 0 ∧ rate p c (pivot c) = (1+c) * pivot c ^ (p-1) := by
  have he : c * (1 - pivot c) = pivot c := by
    unfold pivot
    field_simp
    ring
  have h := sub_nonneg.mpr (pivot_lt hc).le
  constructor
  · unfold gain
    rw [← Real.mul_rpow hc.le h,he,sub_self]
  · unfold rate
    calc
      _ = pivot c ^ (p-1) + c * (c ^ (p-1) * (1-pivot c) ^ (p-1)) := by
        rw [Real.rpow_sub_one hc.ne']
        field_simp
      _ = _ := by rw [← Real.mul_rpow hc.le h, he]; ring

lemma endpoint (hc : 1 ≤ c) : 1/(1+c) ≤ pivot c ^ c := by
  have h : 0 < c := by linarith
  have h₁ : -1 ≤ -(1/(1+c)) := by
    have : 1/(1+c) ≤ 1 := (div_le_one (by positivity : 0 < 1+c)).mpr (by linarith)
    linarith
  have g := one_add_mul_self_le_rpow_one_add h₁ hc
  rwa [show 1 + c * -(1/(1+c)) = 1/(1+c) by field_simp; ring,
    show 1 + -(1/(1+c)) = pivot c by unfold pivot; field_simp; ring] at g

lemma left_endpoint (hc : 1 ≤ c) (hp : 1 < p) (he : c = (p-1)⁻¹) :
    rate p c (pivot c) ≤ rate p c 0 := by
  have h : 0 < c := by linarith
  have hq := sub_pos.mpr hp
  rw [(at_pivot h p).2]
  have hb := Real.rpow_le_rpow (by positivity) (endpoint hc) hq.le
  have hd : (pivot c ^ c) ^ (p-1) = pivot c := by
    rw [← Real.rpow_mul (pivot_pos h).le, show c * (p-1) = 1 by rw [he,inv_mul_cancel₀ hq.ne'],
      Real.rpow_one]
  rw [hd] at hb
  have eq : rate p c 0 = c ^ (p-1) * c := by
    simp only [rate, Real.zero_rpow hq.ne',sub_zero,Real.one_rpow, mul_one,zero_add,
      Real.rpow_sub_one h.ne',div_mul_cancel₀ _ h.ne']
  rw [eq]
  calc
    _ = (1+c) * (c^(p-1) * (1/(1+c))^(p-1)) := by
      rw [← Real.mul_rpow h.le (by positivity), ← mul_div_assoc,mul_one]; rfl
    _ ≤ (1+c) * (c^(p-1) * pivot c) := by gcongr
    _ = _ := by unfold pivot; field_simp

lemma right_endpoint (hc : 1 ≤ c) (hp : 1 < p) (he : c = p-1) :
    rate p c 1 ≤ rate p c (pivot c) := by
  have h : 0 < c := by linarith
  rw [(at_pivot h p).2]
  simp only [rate, Real.one_rpow, sub_self, Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero,add_zero]
  rw [← he, mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (endpoint hc)

lemma rate_convex (hp : 2 ≤ p) (hc : 0 < c) :
    ConvexOn ℝ (Icc 0 1) (rate p c) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have H := convexOn_rpow (show 1 ≤ p-1 by linarith)
  have f := H.2 hx.1 hy.1 ha hb hab
  have g := H.2 (show 1-x ∈ Ici (0:ℝ) from sub_nonneg.mpr hx.2)
    (show 1-y ∈ Ici (0:ℝ) from sub_nonneg.mpr hy.2) ha hb hab
  simp only [smul_eq_mul, rate] at f g ⊢
  rw [show a * (1-x) + b * (1-y) = 1 - (a*x+b*y) by nlinarith] at g
  linarith [mul_le_mul_of_nonneg_left g (Real.rpow_nonneg hc.le p)]

lemma rate_concave (hp : 1 < p) (ht : p ≤ 2) (hc : 0 < c) :
    ConcaveOn ℝ (Icc 0 1) (rate p c) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have H := Real.concaveOn_rpow (sub_pos.mpr hp).le (show p-1 ≤ 1 by linarith)
  have f := H.2 hx.1 hy.1 ha hb hab
  have g := H.2 (show 1-x ∈ Ici (0:ℝ) from sub_nonneg.mpr hx.2)
    (show 1-y ∈ Ici (0:ℝ) from sub_nonneg.mpr hy.2) ha hb hab
  simp only [smul_eq_mul, rate] at f g ⊢
  rw [show a * (1-x) + b * (1-y) = 1 - (a*x+b*y) by nlinarith] at g
  linarith [mul_le_mul_of_nonneg_left g (Real.rpow_nonneg hc.le p)]

lemma rate_order (hp : 1 < p) (hc : 1 ≤ c)
    (h : (2 ≤ p ∧ c = p-1) ∨ (p ≤ 2 ∧ c = (p-1)⁻¹)) (hx : x ∈ Icc 0 1) :
    (x ≤ pivot c → rate p c (pivot c) ≤ rate p c x) ∧
    (pivot c ≤ x → rate p c x ≤ rate p c (pivot c)) := by
  have h₀ : 0 < c := by linarith
  have hm : pivot c ∈ Icc (0:ℝ) 1 := ⟨(pivot_pos h₀).le,(pivot_lt h₀).le⟩
  rcases h with ⟨ht,he⟩|⟨ht,he⟩
  · have H := rate_convex ht h₀
    have D := right_endpoint hc hp he
    have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    exact ⟨fun t ↦ H.le_left_of_right_le'' hx h₁ t (pivot_lt h₀) D,
      fun t ↦ (H.le_max_of_mem_Icc hm h₁ ⟨t,hx.2⟩).trans (max_le le_rfl D)⟩
  · have H := rate_concave hp ht h₀
    have D := left_endpoint hc hp he
    have hz : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    exact ⟨fun t ↦ (le_min D le_rfl).trans (H.min_le_of_mem_Icc hz hm ⟨hx.1,t⟩),
      fun t ↦ H.right_le_of_le_left'' hz hx (pivot_pos h₀) t D⟩

end SomeBounds.Decoupling.Burkholder
end
