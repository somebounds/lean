import SomeBounds.Decoupling.Bellman
import SomeBounds.Decoupling.SmoothNorm

/-! Apply the supporting line estimate to a pair of Hilbert space increments. -/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SomeBounds.Decoupling.Burkholder

def orient (p : ℝ) : ℝ := if 2 ≤ p then 1 else -1
def pick (p a b : ℝ) := if 2 ≤ p then b else a
def ratio (p : ℝ) := max (p-1) (p-1)⁻¹
def factor (p : ℝ) := p * max (p-1) 1
def potential (p a b : ℝ) := (b - ratio p * a) * (a + b) ^ (p-1)

variable {p ε : ℝ}

lemma ratio_ge (hp : 1 < p) : 1 ≤ ratio p := by
  have hq := sub_pos.mpr hp
  rcases le_total 1 (p-1) with h|h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (one_le_inv₀ hq |>.mpr h)

lemma ratio_high (h : 2 ≤ p) : ratio p = p-1 := by
  have hq : 1 ≤ p-1 := by linarith
  exact max_eq_left ((inv_le_one_of_one_le₀ hq).trans hq)

lemma ratio_low (hp : 1 < p) (h : p ≤ 2) : ratio p = (p-1)⁻¹ := by
  have hq : p-1 ≤ 1 := by linarith
  exact max_eq_right (hq.trans ((one_le_inv₀ (sub_pos.mpr hp)).mpr hq))

lemma factor_pos (hp : 1 < p) : 0 < factor p :=
  mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

lemma to_potential (hp : 1 < p) {a b : ℝ} (hs : 0 < a+b) :
    factor p * value p (orient p) (a+b) (pick p a b) = potential p a b := by
  have hq := sub_pos.mpr hp
  have pp : 0 < p := by linarith
  unfold potential factor value pick orient
  rw [Real.rpow_sub_one hs.ne']
  by_cases h : 2 ≤ p
  · rw [ite_eq_left h, ite_eq_left h, ratio_high h, max_eq_left (by linarith : 1 ≤ p-1)]
    field_simp
    ring
  · rw [ite_eq_right h, ite_eq_right h, ratio_low hp (lt_of_not_ge h).le, max_eq_right (by linarith : p-1 ≤ 1)]
    field_simp
    ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x h : E) (y k : F)

lemma z_eq (p : ℝ) (he : 0 < ε) :
    ⟪x,h⟫ - ⟪y,k⟫ = orient p *
      (((radius ε x + radius ε y) - pick p (radius ε x) (radius ε y)) *
        (velocity ε x h + velocity ε y k) -
       (radius ε x + radius ε y) * pick p (velocity ε x h) (velocity ε y k)) := by
  rw [← radius_velocity x h he, ← radius_velocity y k he]
  unfold orient pick
  split <;> ring

theorem smooth_support (hp : 1 < p) (he : 0 < ε) (hk : ‖k‖ ≤ ‖h‖) :
    potential p (radius ε (x+h)) (radius ε (y+k)) ≤
    potential p (radius ε x) (radius ε y) + factor p *
      slope p (orient p) (radius ε x + radius ε y) (⟪x,h⟫ - ⟪y,k⟫)
        (pick p (velocity ε x h) (velocity ε y k)) := by
  let X (t : ℝ) := x + t • h
  let Y (t : ℝ) := y + t • k
  let s (t : ℝ) := radius ε (X t) + radius ε (Y t)
  let w (t : ℝ) := pick p (radius ε (X t)) (radius ε (Y t))
  let z (t : ℝ) := ⟪X t,h⟫ - ⟪Y t,k⟫
  let u (t : ℝ) := velocity ε (X t) h + velocity ε (Y t) k
  let v (t : ℝ) := pick p (velocity ε (X t) h) (velocity ε (Y t) k)
  have hs (t) : 0 < s t := add_pos (radius_pos _ he) (radius_pos _ he)
  have hm : value p (orient p) (s 1) (w 1) ≤
      value p (orient p) (s 0) (w 0) + slope p (orient p) (s 0) (z 0) (v 0) := by
    refine support (s := s) (w := w) (z := z) (u := u) (v := v) hp ?_ hs ?_
      (fun t ↦ (radial_deriv x h he t).add (radial_deriv y k he t)) ?_
      (fun t ↦ z_eq _ _ _ _ p he) ?_ ?_
    · unfold orient
      split <;> linarith
    · intro t
      have a := radius_pos (X t) he
      have b := radius_pos (Y t) he
      dsimp [w, pick, s]
      split <;> linarith
    · intro t
      by_cases hp' : 2 ≤ p
      · simpa only [w,v,pick,ite_eq_left hp',Y] using radial_deriv y k he t
      · simpa only [w,v,pick,ite_eq_right hp',X] using radial_deriv x h he t
    · exact fun t ↦ ⟨_, (projection_deriv x h t).sub (projection_deriv y k t),
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hk 2)⟩
    · intro t
      by_cases hp' : 2 ≤ p
      · simpa only [v,pick,ite_eq_left hp',Y] using velocity_deriv y k he t
      · simpa only [v,pick,ite_eq_right hp',X] using velocity_deriv x h he t
  have h' := mul_le_mul_of_nonneg_left hm (factor_pos hp).le
  rw [mul_add] at h'
  dsimp only [s,w] at h'
  rw [to_potential hp (hs 1), to_potential hp (hs 0)] at h'
  simpa only [X,Y,z,v,s,one_smul,zero_smul,add_zero] using h'

end SomeBounds.Decoupling.Burkholder
end
