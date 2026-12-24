import SomeBounds.Chaining.GenericChaining.Tail

/-!
# Restricted Euclidean norm of independent psi-two variables

The squares of independent variables with a common psi-two scale have
an exponential moment that factors, so Markov's inequality bounds the
norm over a fixed finite index set. No centering is assumed. A union
bound over the subsets of size `r` costs the logarithm of the exact
binomial coefficient.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real

namespace GenericChaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} {X : ι → Ω → ℝ} {L s : ℝ}

private theorem restricted_sq_tail_pos (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hpsi : ∀ i, HasPsi2Bound P (X i) L) (hL : 0 < L) (I : Finset ι) (s : ℝ) :
    P.real {ω | L ^ 2 * ((I.card : ℝ) * log 2 + s) < ∑ i ∈ I, X i ω ^ 2} ≤ exp (-s) := by
  let Y : ι → Ω → ℝ := fun i ω => (X i ω / L) ^ 2
  have hY (i : ι) : Measurable (Y i) := ((hX i).div_const L).pow_const 2
  have hYind : iIndepFun Y P :=
    hind.comp (fun _ x => (x / L) ^ 2) fun _ => (measurable_id.div_const L).pow_const 2
  have hint : Integrable (fun ω => exp (1 * (∑ i ∈ I, Y i) ω)) P :=
    hYind.integrable_exp_mul_sum hY fun i _ => by
      simpa only [one_mul] using ((hpsi i).2.2 hL).1
  have hmgf : mgf (∑ i ∈ I, Y i) P 1 ≤ 2 ^ I.card := by
    rw [hYind.mgf_sum hY I]
    refine (prod_le_prod₀ (fun _ _ => mgf_nonneg) (g := fun _ => (2 : ℝ)) fun i _ => ?_).trans_eq
      (prod_const _)
    simpa only [mgf, one_mul] using ((hpsi i).2.2 hL).2
  have hmarkov := measure_ge_le_exp_mul_mgf ((I.card : ℝ) * log 2 + s) zero_le_one hint
  have hsub : {ω | L ^ 2 * ((I.card : ℝ) * log 2 + s) < ∑ i ∈ I, X i ω ^ 2} ⊆
      {ω | (I.card : ℝ) * log 2 + s ≤ (∑ i ∈ I, Y i) ω} := by
    intro ω hω
    have hω' : L ^ 2 * ((I.card : ℝ) * log 2 + s) < ∑ i ∈ I, X i ω ^ 2 := hω
    have hsum : (∑ i ∈ I, Y i) ω = (∑ i ∈ I, X i ω ^ 2) / L ^ 2 := by
      simp only [Y, Finset.sum_apply, div_pow, sum_div]
    change (I.card : ℝ) * log 2 + s ≤ (∑ i ∈ I, Y i) ω
    rw [hsum, le_div_iff₀ (pow_pos hL 2), mul_comm]
    exact hω'.le
  refine (measureReal_mono hsub).trans (hmarkov.trans ?_)
  refine (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans_eq ?_
  have hpow : (2 : ℝ) ^ I.card = exp ((I.card : ℝ) * log 2) := by
    rw [exp_nat_mul, exp_log two_pos]
  rw [hpow, ← exp_add]
  congr 1
  ring

/-- The squared norm over a fixed finite index set, at the common scale
`L`, including `L = 0`. -/
theorem psi2_restricted_sq_tail (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hpsi : ∀ i, HasPsi2Bound P (X i) L) (I : Finset ι) (hs : 0 ≤ s) :
    P.real {ω | L ^ 2 * ((I.card : ℝ) * log 2 + s) < ∑ i ∈ I, X i ω ^ 2} ≤ exp (-s) := by
  have hlevel : 0 ≤ L ^ 2 * ((I.card : ℝ) * log 2 + s) := by positivity
  have null (hz : ∀ᵐ ω ∂P, ∀ i ∈ I, X i ω = 0) :
      P.real {ω | L ^ 2 * ((I.card : ℝ) * log 2 + s) < ∑ i ∈ I, X i ω ^ 2} ≤ exp (-s) := by
    refine ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      (measure_mono_null ?_ (ae_iff.mp hz))).trans_le (exp_pos _).le
    intro ω hω hall
    have hsum : ∑ i ∈ I, X i ω ^ 2 = 0 :=
      sum_eq_zero fun i hi => by rw [hall i hi, zero_pow two_ne_zero]
    exact hlevel.not_gt (hsum ▸ hω)
  rcases I.eq_empty_or_nonempty with rfl | ⟨j, _⟩
  · exact null (by simp)
  rcases (hpsi j).1.eq_or_lt with h0 | hL
  · exact null ((ae_ball_iff I.countable_toSet).mpr fun i _ => (hpsi i).2.1 h0.symm)
  · exact restricted_sq_tail_pos hX hind hpsi hL I s

/-- One event controls the squared norm over every subset of size `r`
of a finite index set `K`. The union bound uses the exact count
`K.card.choose r`. -/
theorem psi2_restricted_sq_tail_uniform (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hpsi : ∀ i, HasPsi2Bound P (X i) L) (K : Finset ι) (r : ℕ) (hs : 0 ≤ s) :
    P.real {ω | ∃ I ⊆ K, I.card = r ∧
      L ^ 2 * ((r : ℝ) * log 2 + log (K.card.choose r) + s) < ∑ i ∈ I, X i ω ^ 2} ≤
        exp (-s) := by
  let A (I : Finset ι) : Set Ω :=
    {ω | L ^ 2 * ((I.card : ℝ) * log 2 + (log (K.card.choose r) + s)) < ∑ i ∈ I, X i ω ^ 2}
  have hsub : {ω | ∃ I ⊆ K, I.card = r ∧
      L ^ 2 * ((r : ℝ) * log 2 + log (K.card.choose r) + s) < ∑ i ∈ I, X i ω ^ 2} ⊆
      ⋃ I ∈ K.powersetCard r, A I := by
    rintro ω ⟨I, hI, rfl, hlt⟩
    refine Set.mem_iUnion₂.mpr ⟨I, mem_powersetCard.mpr ⟨hI, rfl⟩, ?_⟩
    rw [add_assoc] at hlt
    exact hlt
  have hlog : 0 ≤ log (K.card.choose r : ℝ) := log_natCast_nonneg _
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ A).trans ?_)
  refine (sum_le_card_nsmul _ _ (exp (-(log (K.card.choose r) + s))) fun I _ =>
    psi2_restricted_sq_tail hX hind hpsi I (add_nonneg hlog hs)).trans ?_
  rw [card_powersetCard, nsmul_eq_mul]
  rcases (Nat.zero_le (K.card.choose r)).eq_or_lt with h0 | hpos
  · rw [← h0, Nat.cast_zero, zero_mul]
    exact (exp_pos _).le
  · have hc : (0 : ℝ) < K.card.choose r := by exact_mod_cast hpos
    rw [neg_add, exp_add, exp_neg (log _), exp_log hc, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]

/-- The uniform bound for `k` variables indexed by `Fin k`. -/
theorem psi2_restricted_sq_tail_uniform_fin {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hpsi : ∀ i, HasPsi2Bound P (X i) L) (r : ℕ) (hs : 0 ≤ s) :
    P.real {ω | ∃ I : Finset (Fin k), I.card = r ∧
      L ^ 2 * ((r : ℝ) * log 2 + log (k.choose r) + s) < ∑ i ∈ I, X i ω ^ 2} ≤ exp (-s) := by
  simpa only [subset_univ, true_and, card_univ, Fintype.card_fin] using
    psi2_restricted_sq_tail_uniform hX hind hpsi univ r hs

end GenericChaining
