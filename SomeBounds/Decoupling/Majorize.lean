import SomeBounds.Decoupling.PowerSupport
import SomeBounds.Decoupling.HilbertLine

noncomputable section
open Real Set
namespace SomeBounds.Decoupling.Burkholder

variable {p c a b x : ℝ}

lemma gain_deriv (hp : 1 < p) (c x : ℝ) :
    HasDerivAt (gain p c) (p * rate p c x) x := by
  have d := (Real.hasDerivAt_rpow_const (x := x) (p := p) (.inr hp.le)).sub
    ((((hasDerivAt_id' x).const_sub 1).rpow_const (p := p) (.inr hp.le)).const_mul (c^p))
  convert d using 1
  · rfl
  unfold rate
  ring

lemma tangent (hp : 1 < p) (hc : 1 ≤ c)
    (h : (2 ≤ p ∧ c = p-1) ∨ (p ≤ 2 ∧ c = (p-1)⁻¹)) (hx : x ∈ Icc 0 1) :
    gain p c x ≤ p * pivot c ^ (p-1) * (x - c*(1-x)) := by
  have h₀ : 0 < c := by linarith
  have H := at_pivot h₀ p
  have hm : pivot c ∈ Icc (0:ℝ) 1 := ⟨(pivot_pos h₀).le,(pivot_lt h₀).le⟩
  have he : p * pivot c ^ (p-1) * (x - c*(1-x)) =
      p * rate p c (pivot c) * (x - pivot c) := by
    rw [H.2]
    have hi : (1+c) * pivot c = c := by unfold pivot; field_simp
    linear_combination p * pivot c ^ (p-1) * hi
  rw [he]
  have d := gain_deriv hp c
  have pp : 0 < p := by linarith
  rcases lt_trichotomy x (pivot c) with hlt|hxy|hgt
  · obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope (gain p c) (fun t ↦ p * rate p c t)
      hlt (fun t _ ↦ (d t).continuousAt.continuousWithinAt) (fun t _ ↦ d t)
    have hb := (rate_order hp hc h ⟨hx.1.trans hu.1.le,hu.2.le.trans hm.2⟩).1 hu.2.le
    have ht := (le_div_iff₀ (sub_pos.mpr hlt)).mp
      ((mul_le_mul_of_nonneg_left hb pp.le).trans_eq eq)
    rw [H.1] at ht
    linarith
  · rw [hxy,H.1,sub_self,mul_zero]
  · obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope (gain p c) (fun t ↦ p * rate p c t)
      hgt (fun t _ ↦ (d t).continuousAt.continuousWithinAt) (fun t _ ↦ d t)
    have hb := (rate_order hp hc h ⟨hm.1.trans hu.1.le,hu.2.le.trans hx.2⟩).2 hu.1.le
    have ht := (div_le_iff₀ (sub_pos.mpr hgt)).mp
      (eq.ge.trans (mul_le_mul_of_nonneg_left hb pp.le))
    rwa [H.1,sub_zero] at ht

def scale (p : ℝ) := p * pivot (ratio p) ^ (p-1)

lemma scale_pos (hp : 1 < p) : 0 < scale p :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos (pivot_pos (zero_lt_one.trans_le (ratio_ge hp))) _)

lemma majorize (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ p - (ratio p * a) ^ p ≤ scale p * potential p a b := by
  have pp : 0 < p := by linarith
  have hc := ratio_ge hp
  have pc : 0 < ratio p := by linarith
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have he : a = 0 := by linarith
    have hf : b = 0 := by linarith
    simp [he,hf,Real.zero_rpow pp.ne',potential]
  have hd : (2 ≤ p ∧ ratio p = p-1) ∨ (p ≤ 2 ∧ ratio p = (p-1)⁻¹) :=
    (le_total 2 p).imp (fun u ↦ ⟨u,ratio_high u⟩) (fun u ↦ ⟨u,ratio_low hp u⟩)
  have hx : b/(a+b) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one h).mpr (by linarith)⟩
  have ht := tangent hp hc hd hx
  have he : 1-b/(a+b) = a/(a+b) := by field_simp; ring
  unfold gain at ht
  rw [he,Real.div_rpow hb h.le,Real.div_rpow ha h.le,← mul_div_assoc,← sub_div,
    ← Real.mul_rpow pc.le ha] at ht
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos h p)).mp ht
  refine hh.trans_eq ?_
  unfold scale potential
  rw [Real.rpow_sub_one h.ne' p]
  ring

end SomeBounds.Decoupling.Burkholder
end
