import Mathlib

/-!
# Coloring costs over shrinking supports

At chaining level `j` a link of scale `L` costs at most `L √(2^j)` per unit of
threshold, and at most `L √r` when the support has `r` live coordinates. The
threshold for the support event pays the logarithm of a binomial coefficient,
and `log (k choose r) ≤ r (1 + log (k / r))`. So the cost at one level is at
most `3 (1 + √s) √(2^j) A_r`, where `A_r = √(r (1 + log (k / r)))`.

When the support shrinks by the factor `3/4` at each step, `A_r` decays
geometrically. The sum of the rates is at most `24` times the first rate,
for every `k` and every number of steps.
-/

noncomputable section
open Finset Real

namespace SupportCosts

/-! ## The binomial coefficient -/

/-- The standard bound `log (k choose r) ≤ r (1 + log (k / r))`: divide the
bound `k^r / r!` by the bound `r^r / r! ≤ e^r`. -/
theorem log_choose_le {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    log (k.choose r : ℝ) ≤ r * (1 + log ((k : ℝ) / r)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : (0 : ℝ) < k.choose r := by exact_mod_cast Nat.choose_pos hrk
  have hchoose : (k.choose r : ℝ) ≤ (k : ℝ) ^ r / (r.factorial : ℝ) := by
    exact_mod_cast Nat.choose_le_pow_div (α := ℝ) r k
  have hexp : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ exp r := pow_div_factorial_le_exp (r : ℝ) hr0.le r
  have hbound : (k.choose r : ℝ) ≤ ((k : ℝ) / r) ^ r * exp r := by
    calc (k.choose r : ℝ) ≤ (k : ℝ) ^ r / (r.factorial : ℝ) := hchoose
      _ = ((k : ℝ) / r) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
          rw [div_pow, div_mul_div_comm, mul_comm ((r : ℝ) ^ r) _,
            mul_div_mul_right _ _ (pow_ne_zero r hr0.ne')]
      _ ≤ ((k : ℝ) / r) ^ r * exp r := by gcongr
  calc log (k.choose r : ℝ) ≤ log (((k : ℝ) / r) ^ r * exp r) := log_le_log hc hbound
    _ = r * (1 + log ((k : ℝ) / r)) := by
        rw [log_mul (pow_pos (div_pos hk0 hr0) r).ne' (exp_pos _).ne', log_pow, log_exp]
        ring

/-! ## One level -/

private lemma succ_succ_le_two_pow (j : ℕ) : j + 2 ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

/-- Each term of the squared threshold is at most `2^j A_r^2`, or that times `s`. -/
private lemma level_cost_sq {μ w r F c l s j p : ℝ} (hμw : μ ^ 2 ≤ w) (hμr : μ ^ 2 ≤ r)
    (hr : 0 ≤ r) (hrF : r ≤ F) (hF1 : 1 ≤ F) (hc0 : 0 ≤ c) (hcF : c ≤ F)
    (hl1 : l ≤ 1) (hs : 0 ≤ s) (hw : 0 ≤ w) (hj : 0 ≤ j) (hp : 0 ≤ p)
    (hjp : j + 2 + p ≤ 4 * w) :
    μ ^ 2 * (r * l + c + s + (r + j + 2 + p) * l) ≤ 9 * (1 + √s) ^ 2 * w * F := by
  have hG : 0 ≤ w * F := mul_nonneg hw (by linarith)
  have h1 : μ ^ 2 * r ≤ w * F := mul_le_mul hμw hrF hr hw
  have h2 : μ ^ 2 * c ≤ w * F := mul_le_mul hμw hcF hc0 hw
  have h3 : μ ^ 2 * s ≤ w * F * s :=
    mul_le_mul_of_nonneg_right (hμw.trans (le_mul_of_one_le_right hw hF1)) hs
  have h4 : μ ^ 2 * (j + 2 + p) ≤ 4 * (w * F) := by
    calc μ ^ 2 * (j + 2 + p) ≤ μ ^ 2 * (4 * w) := mul_le_mul_of_nonneg_left hjp (sq_nonneg μ)
      _ = 4 * (w * μ ^ 2) := by ring
      _ ≤ 4 * (w * F) := by
          have : w * μ ^ 2 ≤ w * F := mul_le_mul_of_nonneg_left (hμr.trans hrF) hw
          linarith
  have a1 : l * (μ ^ 2 * r) ≤ 1 * (w * F) :=
    mul_le_mul hl1 h1 (mul_nonneg (sq_nonneg μ) hr) zero_le_one
  have a4 : l * (μ ^ 2 * (j + 2 + p)) ≤ 1 * (4 * (w * F)) :=
    mul_le_mul hl1 h4 (mul_nonneg (sq_nonneg μ) (by linarith)) zero_le_one
  have h79 : 7 + s ≤ 9 * (1 + √s) ^ 2 := by
    nlinarith [sqrt_nonneg s, sq_sqrt hs]
  calc μ ^ 2 * (r * l + c + s + (r + j + 2 + p) * l)
        = l * (μ ^ 2 * r) * 2 + μ ^ 2 * c + μ ^ 2 * s + l * (μ ^ 2 * (j + 2 + p)) := by ring
    _ ≤ (w * F) * 2 + w * F + w * F * s + 4 * (w * F) := by
        have e1 : l * (μ ^ 2 * r) * 2 ≤ (w * F) * 2 := by linarith
        have e4 : l * (μ ^ 2 * (j + 2 + p)) ≤ 4 * (w * F) := by linarith
        exact add_le_add (add_le_add (add_le_add e1 h2) h3) e4
    _ = (w * F) * (7 + s) := by ring
    _ ≤ (w * F) * (9 * (1 + √s) ^ 2) := mul_le_mul_of_nonneg_left h79 hG
    _ = 9 * (1 + √s) ^ 2 * w * F := by ring

/-- Undo the squares. -/
private lemma level_cost_core {μ w F T s : ℝ} (hw : 0 ≤ w) (hF : 0 ≤ F)
    (hT : 0 ≤ T) (h : μ ^ 2 * T ≤ 9 * (1 + √s) ^ 2 * w * F) :
    μ * √T ≤ 3 * (1 + √s) * √w * √F := by
  have hl : (μ * √T) ^ 2 = μ ^ 2 * T := by rw [mul_pow, sq_sqrt hT]
  have hr : (3 * (1 + √s) * √w * √F) ^ 2 = 9 * (1 + √s) ^ 2 * w * F := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hw, sq_sqrt hF]
    norm_num
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hl, hr]
  exact h

/-- **The cost of one level.** For `1 ≤ r ≤ k`, `j ≥ 0` and `s ≥ 0`, with
`w_j = √(2^j)` and `A_r = √(r (1 + log (k / r)))`,
`min(w_j, √r) √(r log 2 + log (k choose r) + s + (r + j + 2 + 2^(j+1)) log 2)`
is at most `3 (1 + √s) w_j A_r`. -/
theorem level_cost_le {k r j : ℕ} {s : ℝ} (hr : 1 ≤ r) (hrk : r ≤ k) (hs : 0 ≤ s) :
    min (√(2 ^ j)) (√r) *
        √(r * log 2 + log (k.choose r) + s + (r + j + 2 + 2 ^ (j + 1)) * log 2) ≤
      3 * (1 + √s) * √(2 ^ j) * √(r * (1 + log (k / r))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkr : 1 ≤ (k : ℝ) / r := by
    rw [le_div_iff₀ hr0, one_mul]
    exact_mod_cast hrk
  have hL : 0 ≤ log ((k : ℝ) / r) := log_nonneg hkr
  have hrF : (r : ℝ) ≤ r * (1 + log ((k : ℝ) / r)) :=
    le_mul_of_one_le_right hr0.le (by linarith)
  have hl0 : 0 ≤ log (2 : ℝ) := log_nonneg one_le_two
  have hl1 : log (2 : ℝ) ≤ 1 := by
    have := log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hw : (0 : ℝ) ≤ 2 ^ j := by positivity
  have hμ0 : 0 ≤ min (√((2 : ℝ) ^ j)) (√(r : ℝ)) := le_min (sqrt_nonneg _) (sqrt_nonneg _)
  have hμw : min (√((2 : ℝ) ^ j)) (√(r : ℝ)) ^ 2 ≤ 2 ^ j :=
    (pow_le_pow_left₀ hμ0 (min_le_left _ _) 2).trans_eq (sq_sqrt hw)
  have hμr : min (√((2 : ℝ) ^ j)) (√(r : ℝ)) ^ 2 ≤ r :=
    (pow_le_pow_left₀ hμ0 (min_le_right _ _) 2).trans_eq (sq_sqrt hr0.le)
  have hjp : (j : ℝ) + 2 + 2 ^ (j + 1) ≤ 4 * 2 ^ j := by
    have h' : (j : ℝ) + 2 ≤ 2 ^ (j + 1) := by exact_mod_cast succ_succ_le_two_pow j
    rw [pow_succ] at h' ⊢
    linarith
  have hc0 : 0 ≤ log (k.choose r : ℝ) := log_natCast_nonneg _
  refine level_cost_core hw (hr0.le.trans hrF) ?_
    (level_cost_sq hμw hμr hr0.le hrF (hr1.trans hrF) hc0 (log_choose_le hr hrk) hl1 hs hw
      (Nat.cast_nonneg j) (by positivity) hjp)
  have e1 := mul_nonneg hr0.le hl0
  have e2 : 0 ≤ ((r : ℝ) + j + 2 + 2 ^ (j + 1)) * log 2 := mul_nonneg (by positivity) hl0
  linarith

/-! ## Shrinking supports -/

private lemma one_add_log_sq_le {t : ℝ} (ht : 1 ≤ t) : (1 + log t) ^ 2 ≤ 4 * t := by
  have ht0 : 0 < t := by linarith
  have h1 : log (√t) ≤ √t - 1 := log_le_sub_one_of_pos (sqrt_pos.mpr ht0)
  rw [log_sqrt ht0.le] at h1
  have h2 : 0 ≤ 1 + log t := by
    have := log_nonneg ht
    linarith
  calc (1 + log t) ^ 2 ≤ (2 * √t) ^ 2 := pow_le_pow_left₀ h2 (by linarith) 2
    _ = 4 * t := by
        rw [mul_pow, sq_sqrt ht0.le]
        norm_num

/-- Comparing a smaller support `a` with a larger one `b`, both at most `k`:
`(a (1 + log (k / a)))^2 ≤ 4 (b (1 + log (k / b)))^2 (a / b)`. -/
private lemma rate_sq_le {k a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbk : b ≤ k) :
    (a * (1 + log (k / a))) ^ 2 ≤ 4 * (b * (1 + log (k / b))) ^ 2 * (a / b) := by
  have hb : 0 < b := ha.trans_le hab
  have hk : 0 < k := hb.trans_le hbk
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have ht : 1 ≤ b / a := by
    rw [le_div_iff₀ ha, one_mul]
    exact hab
  have hL0 : 0 ≤ log (k / b) := log_nonneg (by rw [le_div_iff₀ hb, one_mul]; exact hbk)
  have hLt : 0 ≤ log (b / a) := log_nonneg ht
  have hsplit : log (k / a) = log (k / b) + log (b / a) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    rw [div_mul_div_comm, mul_comm k b, mul_div_mul_left k a hb']
  have hP : 0 ≤ a * (1 + log (k / a)) := by
    rw [hsplit]
    exact mul_nonneg ha.le (by linarith)
  have hfac : a * (1 + log (k / a)) ≤ a * ((1 + log (k / b)) * (1 + log (b / a))) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hL0 hLt]) ha.le
  have hq := one_add_log_sq_le ht
  calc (a * (1 + log (k / a))) ^ 2
        ≤ (a * ((1 + log (k / b)) * (1 + log (b / a)))) ^ 2 := pow_le_pow_left₀ hP hfac 2
    _ = a ^ 2 * (1 + log (k / b)) ^ 2 * (1 + log (b / a)) ^ 2 := by ring
    _ ≤ a ^ 2 * (1 + log (k / b)) ^ 2 * (4 * (b / a)) := by gcongr
    _ = 4 * (b * (1 + log (k / b))) ^ 2 * (a / b) := by
        field_simp

private lemma sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : √x ^ 4 = x ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt hx]

private lemma four_pow_eq {x c : ℝ} (hx : 0 ≤ x) : (√2 * √x * c) ^ 4 = 4 * x ^ 2 * c ^ 4 := by
  rw [mul_pow, mul_pow, sqrt_pow_four (by norm_num : (0 : ℝ) ≤ 2), sqrt_pow_four hx]
  norm_num

private lemma geom_sum_le_sixteen (n : ℕ) : ∑ i ∈ range n, (15 / 16 : ℝ) ^ i ≤ 16 := by
  rw [geom_sum_eq (by norm_num) n, div_le_iff_of_neg (by norm_num)]
  have : 0 ≤ (15 / 16 : ℝ) ^ n := by positivity
  linarith

/-- **Shrinking supports.** If `0 < r_i`, `r_0 ≤ k` and `4 r_(i+1) ≤ 3 r_i`, then
`∑ A_(r_i) ≤ 24 A_(r_0)` with `A_r = √(r (1 + log (k / r)))`, for every `k`
and every number of steps `n`. -/
theorem sum_rate_le {k : ℝ} {r : ℕ → ℝ} {n : ℕ} (hpos : ∀ i < n, 0 < r i) (hk : r 0 ≤ k)
    (hdec : ∀ i, i + 1 < n → 4 * r (i + 1) ≤ 3 * r i) :
    ∑ i ∈ range n, √(r i * (1 + log (k / r i))) ≤ 24 * √(r 0 * (1 + log (k / r 0))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [sum_range_zero]
    positivity
  have h0 : 0 < r 0 := hpos 0 hn
  have hL0 : 0 ≤ log (k / r 0) := log_nonneg (by rw [le_div_iff₀ h0, one_mul]; exact hk)
  have hF0 : 0 ≤ r 0 * (1 + log (k / r 0)) := mul_nonneg h0.le (by linarith)
  have hgeom : ∀ i < n, r i ≤ (3 / 4 : ℝ) ^ i * r 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hd := hdec i hi
      have hi' := ih (by omega)
      calc r (i + 1) ≤ 3 / 4 * ((3 / 4 : ℝ) ^ i * r 0) := by linarith
        _ = (3 / 4 : ℝ) ^ (i + 1) * r 0 := by ring
  have hterm : ∀ i ∈ range n, √(r i * (1 + log (k / r i))) ≤
      √2 * √(r 0 * (1 + log (k / r 0))) * (15 / 16 : ℝ) ^ i := by
    intro i hi
    rw [mem_range] at hi
    have hi0 : 0 < r i := hpos i hi
    have hgi := hgeom i hi
    have hle : r i ≤ r 0 :=
      hgi.trans (mul_le_of_le_one_left h0.le (pow_le_one₀ (by norm_num) (by norm_num)))
    have hratio : r i / r 0 ≤ ((15 / 16 : ℝ) ^ i) ^ 4 := by
      rw [div_le_iff₀ h0]
      refine hgi.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
      rw [← pow_mul, mul_comm i 4, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have hFi : 0 ≤ r i * (1 + log (k / r i)) := by
      have : 0 ≤ log (k / r i) :=
        log_nonneg (by rw [le_div_iff₀ hi0, one_mul]; exact hle.trans hk)
      exact mul_nonneg hi0.le (by linarith)
    have hsq : (r i * (1 + log (k / r i))) ^ 2 ≤
        4 * (r 0 * (1 + log (k / r 0))) ^ 2 * ((15 / 16 : ℝ) ^ i) ^ 4 :=
      (rate_sq_le hi0 hle hk).trans (mul_le_mul_of_nonneg_left hratio (by positivity))
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
    rw [sqrt_pow_four hFi]
    exact hsq.trans_eq (four_pow_eq hF0).symm
  have h32 : √2 ≤ (3 / 2 : ℝ) := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc ∑ i ∈ range n, √(r i * (1 + log (k / r i)))
        ≤ ∑ i ∈ range n, √2 * √(r 0 * (1 + log (k / r 0))) * (15 / 16 : ℝ) ^ i :=
          sum_le_sum hterm
    _ = √2 * √(r 0 * (1 + log (k / r 0))) * ∑ i ∈ range n, (15 / 16 : ℝ) ^ i := by
          rw [mul_sum]
    _ ≤ √2 * √(r 0 * (1 + log (k / r 0))) * 16 := by
          gcongr
          exact geom_sum_le_sixteen n
    _ ≤ 3 / 2 * √(r 0 * (1 + log (k / r 0))) * 16 := by gcongr
    _ = 24 * √(r 0 * (1 + log (k / r 0))) := by ring

/-- `sum_rate_le` for supports given as natural numbers `1 ≤ r_i`. -/
theorem sum_rate_le_nat {k n : ℕ} {r : ℕ → ℕ} (hpos : ∀ i < n, 1 ≤ r i) (hk : r 0 ≤ k)
    (hdec : ∀ i, i + 1 < n → 4 * r (i + 1) ≤ 3 * r i) :
    ∑ i ∈ range n, √(r i * (1 + log (k / r i))) ≤ 24 * √(r 0 * (1 + log (k / r 0))) :=
  sum_rate_le (k := (k : ℝ)) (r := fun i => (r i : ℝ))
    (fun i hi => Nat.cast_pos.mpr (by have := hpos i hi; omega))
    (by exact_mod_cast hk)
    (fun i hi => by
      show (4 : ℝ) * (r (i + 1) : ℝ) ≤ 3 * (r i : ℝ)
      exact_mod_cast hdec i hi)

end SupportCosts
