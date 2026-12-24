import SomeBounds.Decoupling.ScalarTangent.RareEvent

/-!
# A copied crossing needs two nonzero signs

Only the original +1 outcome allows a second step. Given that outcome,
either the first fresh draw is nonzero, or the remaining copied sum must
itself cross one.
-/
noncomputable section
namespace SomeBounds.Decoupling.Rare

variable {ε : ℝ}

lemma only_one (t : Letter) : indicator 1 (value t) = 0 := by
  cases t with
  | none => norm_num [indicator,value]
  | some b => cases b <;> norm_num [indicator,value]

def rest (ε : ℝ) (k : ℕ) (t : Letter) :=
  mean ε k fun w => indicator 1 (value t + sum true k w)

lemma tail_step (ε : ℝ) (k : ℕ) :
    tail ε (k+1) true 1 = rate ε k * mix (rate ε k) (rest ε k) := by
  rw [tail,mean]
  have drop (s : Letter) (h : s ≠ some true) :
      (fun t => mean ε k fun w => indicator 1 (sum true (k+1) (s,t,w))) =
      (fun _ : Letter => (0:ℝ)) := by
    funext t
    simp [sum,h,only_one,mean_const]
  have keep : (fun t => mean ε k fun w =>
      indicator 1 (sum true (k+1) (some true,t,w))) = rest ε k := by
    funext t
    simp [sum,rest]
  let f (s : Letter) := mix (rate ε k) fun t =>
    mean ε k fun w => indicator 1 (sum true (k+1) (s,t,w))
  change mix (rate ε k) f = _
  have hp : f (some true) = mix (rate ε k) (rest ε k) := by unfold f; rw [keep]
  have hz (s : Letter) (h : s ≠ some true) : f s = 0 := by unfold f; rw [drop s h,mix_const]
  rw [mix,hp,hz (some false) (by decide),hz none (by decide)]
  ring

lemma fresh_bound (h : Valid ε) (k : ℕ) :
    mix (rate ε k) (rest ε k) ≤ 2 * rate ε k + tail ε k true 1 := by
  have hz : rest ε k none = tail ε k true 1 := by simp [rest,value,tail]
  have hu (t) : rest ε k t ≤ 1 := within_one h k (value t)
  have hp := (rate_bounds h k).1.le
  rw [mix,hz]
  linarith only [mul_le_mul_of_nonneg_left (hu (some true)) hp,
    mul_le_mul_of_nonneg_left (hu (some false)) hp,
    mul_nonneg hp (tail_nn h k)]

lemma copied_tail (h : Valid ε) (n : ℕ) :
    tail ε n true 1 ≤ (2 * n * ε) * mass ε n := by
  induction n with
  | zero => norm_num [tail,mean,sum,indicator]
  | succ n ih =>
    rw [tail_step]
    refine (mul_le_mul_of_nonneg_left ((fresh_bound h n).trans
      (add_le_add le_rfl ih)) (rate_bounds h n).1.le).trans ?_
    rw [mass]
    unfold rate
    push_cast
    exact le_of_eq (by ring)

end SomeBounds.Decoupling.Rare
end
