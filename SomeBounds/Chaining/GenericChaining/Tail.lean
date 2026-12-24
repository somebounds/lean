import SomeBounds.Chaining.GenericChaining.AdmissibleChain

/-!
# Upper tail along an admissible chain

The Orlicz hypothesis suffices for Markov's inequality on an increment.
At each level include every edge to the next level and every edge to
the anchor. Start the path at the first level whose weight reaches u.
-/

noncomputable section
open MeasureTheory Finset
open Real (exp exp_pos exp_neg exp_le_exp exp_log exp_add log log_pow log_two_lt_d9 log_two_gt_d9)
open scoped Classical
namespace GenericChaining

/-- The zero-scale case records almost sure equality separately. -/
def HasPsi2Bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧
  (L = 0 → ∀ᵐ ω ∂P, X ω = 0) ∧
  (0 < L → Integrable (fun ω ↦ exp ((X ω / L) ^ 2)) P ∧
    ∫ ω, exp ((X ω / L) ^ 2) ∂P ≤ 2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {L u D B : ℝ}

theorem HasPsi2Bound.zero (h : HasPsi2Bound P X 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |X ω|} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  refine measure_mono_null ?_ (ae_iff.mp (h.2.1 rfl))
  intro ω hω he
  change t < |X ω| at hω
  rw [he, abs_zero] at hω
  exact ht.not_gt hω

theorem HasPsi2Bound.tail (h : HasPsi2Bound P X L) (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |X ω|} ≤ 2 * exp (-(t / L) ^ 2) := by
  obtain ⟨hi, hb⟩ := h.2.2 hL
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hi (exp ((t / L)^2))
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le) (hm.trans hb)
  intro ω hω
  change exp ((t / L) ^ 2) ≤ exp ((X ω / L) ^ 2)
  rw [exp_le_exp, ← sq_abs (X ω / L), abs_div, abs_of_pos hL]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hω.le hL.le) 2

theorem HasPsi2Bound.scaled (h : HasPsi2Bound P X L) (hu : 0 ≤ u) :
    P.real {ω | u * L < |X ω|} ≤ 2 * exp (-u ^ 2) := by
  rcases h.1.eq_or_lt with h0 | hp
  · subst L
    rw [h.zero (by simp)]
    positivity
  · simpa only [mul_div_cancel_right₀ _ hp.ne'] using h.tail hp (mul_nonneg hu hp.le)

/- Four powers of the capacity cover the edges. A fifth pays for
the summable failure probabilities across levels. -/
private theorem level_budget (n : ℕ) (hu : 0 ≤ u) :
    (capacity n : ℝ)^4 * (2 * exp (-(u + 3 * weight n)^2)) ≤
      2 * exp (-u^2) * (1/2 : ℝ)^(n+1) := by
  have hcap : 0 < (capacity n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_capacity n)
  have hle : (2 : ℝ)^(n+1) ≤ capacity n := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have he : 5 * log (capacity n) ≤ 9 * weight n ^ 2 := by
    rw [weight_sq, log_capacity]
    have hh : 0 ≤ (2 : ℝ)^n := by positivity
    linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le hh]
  have he' : (capacity n : ℝ)^5 * exp (-(u + 3 * weight n)^2) ≤ exp (-u^2) := by
    rw [← exp_log (pow_pos hcap 5), ← exp_add, log_pow, exp_le_exp]
    norm_num
    nlinarith [mul_nonneg hu (weight_pos n).le]
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (n+1))]
  refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) ?_
  linarith

theorem geometric_budget (N : ℕ) : ∑ n ∈ range N, (1/2 : ℝ)^(n+1) ≤ 1 := by
  have h (k : ℕ) : ∑ n ∈ range k, (1/2 : ℝ)^(n+1) = 1 - (1/2 : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

variable {E : Type*} [PseudoMetricSpace E] {T : Finset E} {π : ℕ → E → E}

private def edges (T : Finset E) (π : ℕ → E → E) (a : E) (n : ℕ) :=
  T.image (π n) ×ˢ insert a (T.image (π (n+1)))

private def bad (T : Finset E) (π : ℕ → E → E) (a : E) (Z : E → Ω → ℝ)
    (L u : ℝ) (n : ℕ) : Set Ω :=
  ⋃ e ∈ edges T π a n, {ω | (u + 3 * weight n) * (L * dist e.1 e.2) <
    |Z e.1 ω - Z e.2 ω|}

private theorem bad_le (hπ : Admissible T π) {a : E} (ha : a ∈ T) {Z : E → Ω → ℝ}
    (hZ : ∀ x ∈ T, ∀ y ∈ T,
      HasPsi2Bound P (fun ω => Z x ω - Z y ω) (L * dist x y))
    (hu : 0 ≤ u) (n : ℕ) :
    P.real (bad T π a Z L u n) ≤ 2 * exp (-u^2) * (1/2 : ℝ)^(n+1) := by
  have hc : (edges T π a n).card ≤ capacity n ^ 4 := by
    rw [edges, card_product]
    have h := (card_insert_le a (T.image (π (n+1)))).trans (Nat.add_le_add_right (hπ.size _) 1)
    rw [capacity_succ] at h
    refine (Nat.mul_le_mul (hπ.size _) h).trans ?_
    have hb := two_le_capacity n
    calc
      _ ≤ capacity n * (capacity n * (capacity n * capacity n)) := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.mul_le_mul_right (capacity n * capacity n) hb]
      _ = _ := by ring
  have hm {x i} (hx : x ∈ T.image (π i)) : x ∈ T := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hπ.mem i y hy
  unfold bad
  refine (measureReal_biUnion_finset_le _ _).trans (le_trans ?_ (level_budget n hu))
  refine (sum_le_card_nsmul _ _ (2 * exp (-(u + 3 * weight n)^2)) ?_).trans ?_
  · intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp he
    have hy' : e.2 ∈ T := by
      rcases mem_insert.mp hy with hy | hy
      · exact hy.symm ▸ ha
      · exact hm hy
    exact (hZ _ (hm hx) _ hy').scaled (add_nonneg hu (mul_nonneg (by norm_num) (weight_pos n).le))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem start_level (hu : 1/2 ≤ u) : ∃ k, u ≤ weight k ∧ weight k ≤ 2*u := by
  have hex : ∃ n, u ≤ weight n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (u ^ 2)
    have hpow : (n : ℝ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    exact ⟨n, by nlinarith [weight_sq n, weight_pos n]⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => rw [show weight 0 = 1 by simp [weight]]; linarith
  | succ k =>
    have h := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
    linarith [(weight_step k).2]

/- Each link costs at most the sum of the distances from its endpoints
to x. The two successive partial sums count those two contributions. -/
private theorem follow (hπ : Admissible T π) (hc : costLE T π B)
    {a : E} (hL : 0 ≤ L) (hu : 0 ≤ u)
    (hd : ∀ y ∈ T, dist y a ≤ D) (Z : E → ℝ) {x : E} (hx : x ∈ T)
    {k N : ℕ} (hk : u ≤ weight k) (hk' : weight k ≤ 2*u) (hkN : k ≤ N)
    (hend : π N x = x)
    (good : ∀ n ≤ N, ∀ e ∈ edges T π a n, |Z e.1 - Z e.2| ≤
      (u + 3 * weight n) * (L * dist e.1 e.2)) :
    |Z x - Z a| ≤ 7*u*(L*D) + 8*L*B := by
  let C (n : ℕ) := ∑ i ∈ range n, weight i * dist x (π i x)
  have cp (n : ℕ) : 0 ≤ C n :=
    sum_nonneg fun i _ => mul_nonneg (weight_pos i).le dist_nonneg
  have cs (n : ℕ) : C (n+1) = C n + weight n * dist x (π n x) := sum_range_succ _ _
  have h (n : ℕ) (hkn : k ≤ n) (hnN : n ≤ N) :
      u ≤ weight n ∧ |Z (π n x) - Z a| ≤ 7*u*(L*D) + 4*L*(C n + C (n+1)) := by
    induction n, hkn using Nat.le_induction with
    | base =>
      refine ⟨hk, ?_⟩
      have he := good k hkN (π k x, a)
        (mem_product.mpr ⟨mem_image_of_mem _ hx, mem_insert_self _ _⟩)
      refine he.trans (le_trans ?_ (le_add_of_nonneg_right
        (mul_nonneg (by positivity : 0 ≤ 4*L) (add_nonneg (cp k) (cp (k+1))))))
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hd _ (hπ.mem k x hx)) hL)
        (mul_nonneg hL dist_nonneg) (by positivity)
    | succ n _ ih =>
      obtain ⟨hun, ih'⟩ := ih (by omega)
      have hw : weight n ≤ weight (n+1) := by linarith [(weight_step n).1]
      refine ⟨hun.trans hw, ?_⟩
      have he : |Z (π n x) - Z (π (n+1) x)| ≤
          (u + 3 * weight n) * (L * dist (π n x) (π (n+1) x)) :=
        good n (by omega) (π n x, π (n+1) x)
          (mem_product.mpr ⟨mem_image_of_mem _ hx, mem_insert_of_mem (mem_image_of_mem _ hx)⟩)
      have hd' : weight n * dist (π n x) (π (n+1) x) ≤ C (n+2) - C n := by
        have ht := dist_triangle (π n x) x (π (n+1) x)
        rw [dist_comm (π n x) x] at ht
        rw [cs (n+1), cs n]
        linarith [mul_le_mul_of_nonneg_left ht (weight_pos n).le,
          mul_le_mul_of_nonneg_right hw (dist_nonneg (x := x) (y := π (n+1) x))]
      have hinc : |Z (π n x) - Z (π (n+1) x)| ≤ 4*L*(C (n+2) - C n) := by
        refine he.trans ?_
        calc
          _ ≤ 4 * weight n * (L * dist (π n x) (π (n+1) x)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL dist_nonneg)
          _ = 4 * L * (weight n * dist (π n x) (π (n+1) x)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)
      have ht := abs_sub_le (Z (π (n+1) x)) (Z (π n x)) (Z a)
      rw [abs_sub_comm (Z (π (n+1) x)) (Z (π n x))] at ht
      linarith
  have hh := (h N hkN le_rfl).2
  rw [hend] at hh
  have hb : C N + C (N+1) ≤ B+B := add_le_add (hc x hx N) (hc x hx (N+1))
  linarith [mul_le_mul_of_nonneg_left hb hL]

/-- The tail bound on a finite pseudometric space. The scale D only
needs to bound distances from the anchor. -/
theorem chaining_tail (hπ : Admissible T π) (hc : costLE T π B) {a : E} (ha : a ∈ T)
    (hL : 0 ≤ L) (hd : ∀ y ∈ T, dist y a ≤ D) (Z : E → Ω → ℝ)
    (hZ : ∀ x ∈ T, ∀ y ∈ T,
      HasPsi2Bound P (fun ω => Z x ω - Z y ω) (L * dist x y))
    (hu : 0 ≤ u) :
    P.real {ω | ∃ x ∈ T, 7*u*(L*D) + 8*L*B < |Z x ω - Z a ω|} ≤ 2 * exp (-u^2) := by
  by_cases hs : u^2 ≤ log 2
  · refine measureReal_le_one.trans ?_
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
    exact (exp_le_exp.mpr hs).trans_eq (exp_log (by norm_num : (0 : ℝ) < 2))
  obtain ⟨k, hk, hk'⟩ := start_level (u := u) (by nlinarith [log_two_gt_d9])
  obtain ⟨M, hm⟩ := hπ.exact_from
  let N := max k M
  let A := bad T π a Z L u
  have hsub : {ω | ∃ x ∈ T, 7*u*(L*D) + 8*L*B < |Z x ω - Z a ω|} ⊆
      ⋃ i ∈ range (N+1), A i := by
    rintro ω ⟨x, hx, he⟩
    by_contra hn
    refine he.not_ge (follow hπ hc hL hu hd (fun t => Z t ω) hx hk hk'
      (le_max_left _ M) (hm N (le_max_right _ _) _ hx) ?_)
    intro n hnN e hem
    exact le_of_not_gt fun ht => hn (Set.mem_iUnion₂.mpr
      ⟨n, mem_range.mpr (Nat.lt_succ_of_le hnN), Set.mem_iUnion₂.mpr ⟨e, hem, ht⟩⟩)
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ A).trans ?_)
  refine (sum_le_sum (fun n _ => bad_le hπ ha hZ hu n)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (geometric_budget _)

end GenericChaining
