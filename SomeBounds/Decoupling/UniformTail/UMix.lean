import SomeBounds.Decoupling.UniformTail.UAvg

/-!
# A binomial average of the level means
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {j k b m N : ℕ}

def mass (N i : ℕ) := C N i * 127^(N-i) / 128^N

def mix (N : ℕ) (g : ℕ → ℝ) := ∑ i ∈ range (N+1), mass N i * g i

lemma mass_nn (N i : ℕ) : 0 ≤ mass N i := by
  have := Cnonneg N i
  unfold mass
  positivity

lemma mass_sum (N : ℕ) : (∑ i ∈ range (N+1), mass N i) = 1 := by
  have h := add_pow (1:ℝ) 127 N
  simp only [one_pow,one_mul,mul_comm _ (Nat.cast (_:ℕ)),show (1:ℝ)+127=128 by norm_num] at h
  unfold mass C
  rw [← Finset.sum_div,← h,div_self (by positivity : (128:ℝ)^N ≠ 0)]

lemma mix_const (N : ℕ) (v : ℝ) : mix N (fun _ => v) = v := by
  rw [mix,← sum_mul,mass_sum,one_mul]

lemma mix_le {f g : ℕ → ℝ} (h : ∀ i ≤ N, f i ≤ g i) : mix N f ≤ mix N g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (mass_nn _ _)

lemma mix_nn {g : ℕ → ℝ} (h : ∀ i ≤ N, 0 ≤ g i) : 0 ≤ mix N g :=
  sum_nonneg fun i hi => mul_nonneg (mass_nn _ _) (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma mix_mul (N : ℕ) (g : ℕ → ℝ) (v : ℝ) :
    mix N (fun i => g i * v) = mix N g * v := by simp only [mix,Finset.sum_mul,mul_assoc]

lemma mix_add (N : ℕ) (g h : ℕ → ℝ) :
    mix N (fun i => g i + h i) = mix N g + mix N h := by simp only [mix,mul_add,sum_add_distrib]

end SomeBounds.Decoupling.UniformTail
end
