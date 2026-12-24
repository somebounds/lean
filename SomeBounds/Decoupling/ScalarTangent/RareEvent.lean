import SomeBounds.Decoupling.ScalarTangent.RareSteps

/-!
# Only a positive original sign keeps the path alive

The two sums have exactly the same activity decisions. In the copy
we replace the sign paid out at each active step by the fresh sign.
-/
noncomputable section
namespace SomeBounds.Decoupling.Rare

def sum (copy : Bool) : (k : ℕ) → Word k → ℝ
  | 0, _ => 0
  | k+1, (s,t,w) =>
    value (if copy then t else s) + if s = some true then sum copy k w else 0

def allPlus : (k : ℕ) → Word k → ℝ
  | 0, _ => 1
  | k+1, (s,_,w) => if s = some true then allPlus k w else 0

lemma plus_mean (ε : ℝ) (n : ℕ) : mean ε n (allPlus n) = mass ε n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean]
    simp only [allPlus,mix_const]
    simp [mix,ih,mean_const,rate,mass]

def indicator (r x : ℝ) : ℝ := if r < |x| then 1 else 0

lemma ind_bound (r x : ℝ) : 0 ≤ indicator r x ∧ indicator r x ≤ 1 := by
  unfold indicator
  split <;> norm_num

def tail (ε : ℝ) (n : ℕ) (copy : Bool) (r : ℝ) :=
  mean ε n fun w => indicator r (sum copy n w)

lemma plus_path (n : ℕ) (w : Word n) :
    allPlus n w = 0 ∨ (allPlus n w = 1 ∧ sum false n w = (n:ℝ)) := by
  induction n with
  | zero => exact Or.inr ⟨rfl,by simp [sum]⟩
  | succ n ih =>
    change Letter × Letter × Word n at w
    obtain ⟨s,t,w⟩ := w
    by_cases hs : s = some true
    · subst s
      rcases ih w with h|⟨h,h'⟩
      · exact Or.inl (by simp [allPlus,h])
      exact Or.inr (by simp [allPlus,h,sum,value,h',add_comm])
    exact Or.inl (by simp [allPlus,hs])

variable {ε : ℝ}

lemma original_tail (h : Valid ε) (n : ℕ) {C : ℝ} (hc : C < (n:ℝ)) :
    mass ε n ≤ tail ε n false C := by
  rw [← plus_mean,tail]
  apply mean_mono h
  intro w
  rcases plus_path n w with h|⟨h,h'⟩
  · rw [h]
    exact (ind_bound _ _).1
  simp [h,h',indicator,hc]

lemma within_one (h : Valid ε) (n : ℕ) (x : ℝ) :
    mean ε n (fun w => indicator 1 (x + sum true n w)) ≤ 1 :=
  (mean_mono h n (g := fun _ => 1) fun _ => (ind_bound _ _).2).trans (mean_const _ _ _).le

lemma tail_nn (h : Valid ε) (n : ℕ) : 0 ≤ tail ε n true 1 :=
  (mean_const ε n 0).symm.le.trans
    (mean_mono h n fun _ => (ind_bound _ _).1)

end SomeBounds.Decoupling.Rare
end
