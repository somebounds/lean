import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite experiment with increasingly likely signs

With k steps left after the current step, the probabilities of +1
and -1 are each ε times the chance of an all-positive suffix of
length k. All remaining mass is at zero. Draw a fresh copy of the
sign at each step, independently of the original signs.
-/
noncomputable section
namespace SomeBounds.Decoupling.Rare

abbrev Letter := Option Bool

def value : Letter → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def mass (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ε * mass ε k * mass ε k

def rate (ε : ℝ) (k : ℕ) := ε * mass ε k

def Valid (ε : ℝ) := 0 < ε ∧ 2 * ε ≤ 1

variable {ε : ℝ}

lemma unit_product {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb).trans ((one_mul b).le.trans hb')

lemma mass_bounds (h : Valid ε) (k : ℕ) : 0 < mass ε k ∧ mass ε k ≤ 1 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass]
    exact ⟨mul_pos (mul_pos h.1 ih.1) ih.1, unit_product
      (unit_product (by linarith [h.2]) ih.1.le ih.2) ih.1.le ih.2⟩

lemma rate_bounds (h : Valid ε) (k : ℕ) : 0 < rate ε k ∧ 2 * rate ε k ≤ 1 := by
  obtain ⟨a,b⟩ := mass_bounds h k
  unfold rate
  exact ⟨mul_pos h.1 a,by rw [← mul_assoc]; exact unit_product h.2 a.le b⟩

def mix (p : ℝ) (f : Letter → ℝ) :=
  p * f (some true) + p * f (some false) + (1-2*p) * f none

lemma mix_const (p c : ℝ) : mix p (fun _ => c) = c := by unfold mix; ring

lemma mix_mono (h : Valid ε) (k : ℕ) {f g : Letter → ℝ} (hf : ∀ b, f b ≤ g b) :
    mix (rate ε k) f ≤ mix (rate ε k) g := by
  obtain ⟨hp,hq⟩ := rate_bounds h k
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hf _) hp.le)
    (mul_le_mul_of_nonneg_left (hf _) hp.le))
    (mul_le_mul_of_nonneg_left (hf _) (sub_nonneg.mpr hq))

def Word : ℕ → Type
  | 0 => Unit
  | k+1 => Letter × Letter × Word k

def mean (ε : ℝ) : (k : ℕ) → (Word k → ℝ) → ℝ
  | 0, f => f ()
  | k+1, f => mix (rate ε k) fun s => mix (rate ε k) fun t =>
      mean ε k fun w => f (s,t,w)

lemma mean_const (ε : ℝ) (n : ℕ) (c : ℝ) : mean ε n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mean,ih,mix_const]

lemma mean_mono (h : Valid ε) (n : ℕ) {f g : Word n → ℝ} (hf : ∀ w, f w ≤ g w) :
    mean ε n f ≤ mean ε n g := by
  induction n with
  | zero => exact hf _
  | succ n ih =>
    rw [mean,mean]
    exact mix_mono h n fun s => mix_mono h n fun t => ih fun w => hf (s,t,w)

end SomeBounds.Decoupling.Rare
end
