import SomeBounds.Decoupling.Adjacent.NearMoment

/-!
# A lower bound for both closed sides of a central level
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {I : Type*} [Fintype I] {j k b m N : ℕ}

lemma first_abs {f : Finset I → ℝ} (h : moment j 4 f ≤ factor m * (moment j 2 f)^2) :
    moment j 2 f ≤ factor m * (avg j (fun A => |f A|))^2 := by
  have hp := moment_nn (show Even 2 by decide) j f
  rcases hp.eq_or_lt with hz|hp
  · rw [← hz]
    exact mul_nonneg (factor_pos m).le (sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_left h hp.le
  have hi := avg_interp j f
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  linarith only [hi,mul_le_mul_of_nonneg_left hu (sq_nonneg (avg j (fun A => |f A|)))]

def fraction (m : ℕ) := 1/(4*factor m)

lemma fraction_pos (m : ℕ) : 0 < fraction m := by have := factor_pos m; unfold fraction; positivity

lemma factor_ge (m : ℕ) : 1 ≤ factor m := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
lemma fraction_le (m : ℕ) : fraction m ≤ 1 :=
  (div_le_iff₀ (mul_pos (by norm_num) (factor_pos m))).mpr (by linarith [factor_ge m])

lemma nonnegative_fraction {f : Finset I → ℝ} (h : moment j 4 f ≤ factor m * (moment j 2 f)^2)
    (ha : 0 ≤ avg j f) (hj : j ≤ Fintype.card I) :
    fraction m ≤ freq j (fun A => 0 ≤ f A) := by
  let P := fun A => 0 ≤ f A
  let g := fun A => if P A then f A else 0
  have h₀ : 0 ≤ avg j (fun A => |f A|) := avg_nn fun A _ => abs_nonneg _
  have h₁ : avg j (fun A => |f A|) ≤ 2*avg j g := by
    have he : avg j (fun A => |f A|) = avg j (fun A => 2*g A - f A) := by
      refine avg_congr fun A _ => ?_
      by_cases h' : 0 ≤ f A
      · rw [abs_of_nonneg h',show g A = f A from ite_eq_left h']
        ring
      rw [abs_of_neg (lt_of_not_ge h'),show g A = 0 from ite_eq_right h']
      ring
    rw [he,avg_sub,avg_mul]
    exact sub_le_self _ ha
  have hp := moment_nn (show Even 2 by decide) j f
  rcases hp.eq_or_lt with hz|hp
  · have he : ∀ A ∈ level I j, f A = 0 := by
      intro A ha'
      have hu : (f A)^2 ≤ energy j f :=
        single_le_sum (f := fun A => f A^2) (fun _ _ => sq_nonneg _) ha'
      rw [second_eq] at hz
      have hv := (div_eq_zero_iff.mp hz.symm).resolve_right (Cpos hj).ne'
      nlinarith
    refine (fraction_le m).trans_eq ?_
    rw [← avg_const hj 1]
    exact avg_congr fun A ha' => by simp [he A ha']
  have h₂ : (avg j (fun A => |f A|))^2 ≤ 4*(freq j P*moment j 2 f) := by
    have eu := pow_le_pow_left₀ h₀ h₁ 2
    rw [mul_pow] at eu
    rw [show (2:ℝ)^2 = 4 by norm_num] at eu
    exact eu.trans (mul_le_mul_of_nonneg_left (freq_CS j P f) (by norm_num : (0:ℝ) ≤ 4))
  rw [fraction,div_le_iff₀ (by have := factor_pos m; positivity)]
  apply le_of_mul_le_mul_right _ hp
  have he := (first_abs h).trans (mul_le_mul_of_nonneg_left h₂ (factor_pos m).le)
  change _ ≤ freq j P * _ * _
  linarith only [he]

variable [DecidableEq I]

theorem middle_centered (w : (Fin m ↪ I) → ℝ) (hm : 2 ≤ m) (hk : m ≤ k)
    (hn : 2*k ≤ Fintype.card I + 1) (hx : Fintype.card I ≤ 2*k+1) (a : ℝ) :
    moment k 4 (fun A => ordinary A w - a) ≤ factor m * (moment k 2 (fun A => ordinary A w - a))^2 := by
  obtain ⟨v,hv⟩ := shift w hk a
  have he (p : ℕ) : moment k p (fun A => ordinary A w - a) = moment k p (fun A => ordinary A v) :=
    avg_congr fun A ha => by simp only [hv A ha]
  rw [he,he]
  exact middle_fourth v hm hk hn hx

theorem closed_sides (w : (Fin m ↪ I) → ℝ) (hm : 2 ≤ m) (hk : m ≤ k)
    (hn : 2*k ≤ Fintype.card I + 1) (hx : Fintype.card I ≤ 2*k+1) :
    let f := fun A => ordinary A w
    fraction m ≤ freq k (fun A => avg k f ≤ f A) ∧ fraction m ≤ freq k (fun A => f A ≤ avg k f) := by
  intro f
  let g := fun A => f A - avg k f
  have hj : k ≤ Fintype.card I := by omega
  have he : avg k g = 0 := by unfold g; rw [avg_sub,avg_const hj,sub_self]
  have h : moment k 4 g ≤ factor m * (moment k 2 g)^2 := middle_centered w hm hk hn hx _
  have h' : moment k 4 (fun A => -g A) ≤ factor m * (moment k 2 (fun A => -g A))^2 := by
    simpa only [moment,show ∀ a : ℝ, (-a)^4 = a^4 from fun a => by ring,neg_sq] using h
  constructor
  · exact (nonnegative_fraction h he.ge hj).trans (freq_mono fun _ _ h₀ => sub_nonneg.mp h₀)
  have hu := nonnegative_fraction h' (by rw [avg_neg,he,neg_zero]) hj
  exact hu.trans (freq_mono fun _ _ h₀ => sub_nonpos.mp (neg_nonneg.mp h₀))

end SomeBounds.Decoupling.Adjacent
end
