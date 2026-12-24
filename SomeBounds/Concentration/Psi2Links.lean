import SomeBounds.Concentration.Psi2Restriction

/-!
# One event for all links, chain levels and support sizes

Each link at level `j` is a family of `k` independent variables with a
common psi-two scale. Different links need not be independent. For a link
`h` at level `j` and a support size `r`, the uniform restricted bound with
slack `s + (r + j + 2 + 2 ^ (j + 1)) log 2` fails with probability at most
`e^{-s} 2^{-r} 2^{-(j+2)} 2^{-2^{j+1}}`. A countable union bound over
support sizes `r ≥ 0` costs a factor `2`. The at most `2 ^ 2 ^ (j + 1)`
links at level `j` cancel the last factor. The levels `j ≥ 0` then sum to
`e^{-s}`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real

namespace GenericChaining

/-- A countable union bound with summable real bounds. -/
private theorem measureReal_iUnion_le_of_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Summable a) (hA : ∀ n, P.real (A n) ≤ a n) : P.real (⋃ n, A n) ≤ ∑' n, a n := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg ha) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg ha hsum]
  exact (measure_iUnion_le A).trans (tsum_le_tsum fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (ha n)).mpr (hA n))

private theorem exp_neg_add_nat_mul_log_two (s : ℝ) (n : ℕ) :
    exp (-(s + n * log 2)) = exp (-s) * (1 / 2) ^ n := by
  rw [neg_add, exp_add, exp_neg (↑n * log 2), exp_nat_mul, exp_log two_pos, one_div, inv_pow]

/-- Except on an event of probability at most `e^{-s}`, every link `h` at
every level `j` and every support `I` satisfy the restricted bound with
slack `s + (|I| + j + 2 + 2 ^ (j + 1)) log 2`. -/
theorem psi2_links_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (H : ℕ → Type*) [∀ j, Fintype (H j)]
    (X : ∀ j, H j → Fin k → Ω → ℝ) (L : ∀ j, H j → ℝ) {s : ℝ}
    (hH : ∀ j, Fintype.card (H j) ≤ 2 ^ (2 ^ (j + 1) : ℕ))
    (hind : ∀ j h, iIndepFun (X j h) P) (hX : ∀ j h i, Measurable (X j h i))
    (hpsi : ∀ j h i, HasPsi2Bound P (X j h i) (L j h)) (hs : 0 ≤ s) :
    P.real {ω | ∃ (j : ℕ) (h : H j) (I : Finset (Fin k)),
      (L j h) ^ 2 * ((I.card : ℝ) * log 2 + log (Nat.choose k I.card : ℝ) +
        s + ((I.card : ℝ) + j + 2 + (2 : ℝ) ^ (j + 1)) * log 2) < ∑ i ∈ I, (X j h i ω) ^ 2} ≤
      exp (-s) := by
  -- The slack at level `j` and support size `r`, and the corresponding event.
  let t : ℕ → ℕ → ℝ := fun j r => s + ((r : ℝ) + j + 2 + (2 : ℝ) ^ (j + 1)) * log 2
  let E : ∀ j, H j → ℕ → Set Ω := fun j h r => {ω | ∃ I : Finset (Fin k), I.card = r ∧
    L j h ^ 2 * ((r : ℝ) * log 2 + log (k.choose r) + t j r) < ∑ i ∈ I, X j h i ω ^ 2}
  have hsub : {ω | ∃ (j : ℕ) (h : H j) (I : Finset (Fin k)),
      (L j h) ^ 2 * ((I.card : ℝ) * log 2 + log (Nat.choose k I.card : ℝ) +
        s + ((I.card : ℝ) + j + 2 + (2 : ℝ) ^ (j + 1)) * log 2) < ∑ i ∈ I, (X j h i ω) ^ 2} ⊆
      ⋃ j, ⋃ h : H j, ⋃ r, E j h r := by
    rintro ω ⟨j, h, I, hlt⟩
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨I.card, I, rfl, ?_⟩⟩⟩
    simpa only [t, add_assoc] using hlt
  -- One link at one level and one support size: the uniform restricted bound.
  have hE (j : ℕ) (h : H j) (r : ℕ) :
      P.real (E j h r) ≤ exp (-s) * (1 / 2) ^ (j + 2 + 2 ^ (j + 1)) * (1 / 2) ^ r := by
    have ht : 0 ≤ t j r := add_nonneg hs (mul_nonneg (by positivity) (log_nonneg one_le_two))
    have hcast : ((r : ℝ) + j + 2 + (2 : ℝ) ^ (j + 1)) = ((r + (j + 2 + 2 ^ (j + 1)) : ℕ) : ℝ) := by
      push_cast
      ring
    refine (psi2_restricted_sq_tail_uniform_fin (hX j h) (hind j h) (hpsi j h) r ht).trans_eq ?_
    simp only [t]
    rw [hcast, exp_neg_add_nat_mul_log_two, pow_add]
    ring
  -- Countably many support sizes cost a factor two.
  have hlink (j : ℕ) (h : H j) :
      P.real (⋃ r, E j h r) ≤ exp (-s) * (1 / 2) ^ (j + 2 + 2 ^ (j + 1)) * 2 := by
    refine (measureReal_iUnion_le_of_summable
      (a := fun r => exp (-s) * (1 / 2) ^ (j + 2 + 2 ^ (j + 1)) * (1 / 2) ^ r)
      (fun r => by positivity) (summable_geometric_two.mul_left _) (hE j h)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_two]
  -- The links at level `j` cancel the factor `2 ^ (-2 ^ (j + 1))`.
  have hlevel (j : ℕ) :
      P.real (⋃ h : H j, ⋃ r, E j h r) ≤ exp (-s) * (1 / 2) * (1 / 2) ^ j := by
    have hc : (Fintype.card (H j) : ℝ) * (1 / 2) ^ (2 ^ (j + 1)) ≤ 1 := by
      have hc : (Fintype.card (H j) : ℝ) ≤ 2 ^ (2 ^ (j + 1)) := by exact_mod_cast hH j
      calc (Fintype.card (H j) : ℝ) * (1 / 2) ^ (2 ^ (j + 1))
          ≤ (2 : ℝ) ^ (2 ^ (j + 1)) * (1 / 2) ^ (2 ^ (j + 1)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (sum_le_card_nsmul _ _ _ fun h _ => hlink j h).trans ?_
    rw [nsmul_eq_mul, card_univ]
    calc (Fintype.card (H j) : ℝ) * (exp (-s) * (1 / 2) ^ (j + 2 + 2 ^ (j + 1)) * 2)
        = ((Fintype.card (H j) : ℝ) * (1 / 2) ^ (2 ^ (j + 1))) *
            (exp (-s) * (1 / 2) * (1 / 2) ^ j) := by
          rw [pow_add (1 / 2 : ℝ) (j + 2)]
          ring
      _ ≤ 1 * (exp (-s) * (1 / 2) * (1 / 2) ^ j) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = exp (-s) * (1 / 2) * (1 / 2) ^ j := one_mul _
  -- Countably many levels sum to `e^{-s}`.
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
  refine (measureReal_iUnion_le_of_summable (a := fun j => exp (-s) * (1 / 2) * (1 / 2) ^ j)
    (fun j => by positivity) (summable_geometric_two.mul_left _) hlevel).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_two]
  ring

end GenericChaining
