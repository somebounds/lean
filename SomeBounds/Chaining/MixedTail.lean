import SomeBounds.Chaining.GenericChaining.Tail

/-!
# Mixed tails along a shared admissible chain

Increments of the process have a mixed subgaussian and subexponential
tail with respect to two pseudometrics `d₂` and `d₁`. One admissible
chain serves both metrics. Its two chaining costs carry the weights
`2^(n/2)` and `2^n`.

At level `n` we test every edge to the next level and every edge to the
anchor at the tail parameter `v + 4·2^n`. The extra `4·2^n` pays for
four powers of the capacity. A fifth power pays for the summable failure
probabilities across levels. The path starts at the first level `k`
with `v ≤ 2^k`. The edge from that level to the anchor costs the two
diameters. Each later link costs the two chaining sums.

This is the shared-chain step in the proof of Theorem 3.5 of Dirksen,
*Tail bounds via generic chaining*, Electron. J. Probab. 20 (2015).
That proof bounds `p`-th moments and starts the chain at the level
`⌊log₂ p⌋`. Here union bounds at level-dependent tail parameters replace
the moments, and the start level depends on `v`.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped Classical
namespace GenericChaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/- Four powers of the capacity cover the edges. A fifth pays for
the summable failure probabilities across levels. -/
private theorem mixed_level_budget (n : ℕ) (v : ℝ) :
    (capacity n : ℝ)^4 * (2 * exp (-(v + 4 * 2^n))) ≤
      2 * exp (-v) * (1/2 : ℝ)^(n+1) := by
  have hcap : 0 < (capacity n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_capacity n)
  have hle : (2 : ℝ)^(n+1) ≤ capacity n := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have he : (capacity n : ℝ)^5 * exp (-(v + 4 * 2^n)) ≤ exp (-v) := by
    rw [← exp_log (pow_pos hcap 5), ← exp_add, log_pow, log_capacity, exp_le_exp]
    have hh : 0 ≤ (2 : ℝ)^n := by positivity
    have hl := mul_le_mul_of_nonneg_left log_two_lt_d9.le hh
    push_cast
    linarith
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (n+1))]
  refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) ?_
  linarith

private theorem mixed_geometric_budget (N : ℕ) : ∑ n ∈ range N, (1/2 : ℝ)^(n+1) ≤ 1 := by
  have h (k : ℕ) : ∑ n ∈ range k, (1/2 : ℝ)^(n+1) = 1 - (1/2 : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

/- The first level whose size reaches v. -/
private theorem mixed_start {v : ℝ} (hv : 1 ≤ v) :
    ∃ k : ℕ, v ≤ (2 : ℝ)^k ∧ (2 : ℝ)^k ≤ 2 * v := by
  have hex : ∃ n : ℕ, v ≤ (2 : ℝ)^n := by
    obtain ⟨n, hn⟩ := exists_nat_gt v
    have hpow : (n : ℝ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    exact ⟨n, by linarith⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have h := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
    rw [pow_succ]
    linarith

variable {E : Type*} {T : Finset E} {«π» : ℕ → E → E}

private def mixedEdges (T : Finset E) («π» : ℕ → E → E) (a : E) (n : ℕ) :=
  T.image («π» n) ×ˢ insert a (T.image («π» (n+1)))

private def mixedBad (T : Finset E) («π» : ℕ → E → E) (a : E) (d₂ d₁ : E → E → ℝ)
    (Z : E → Ω → ℝ) (v : ℝ) (n : ℕ) : Set Ω :=
  ⋃ e ∈ mixedEdges T «π» a n, {ω | √(v + 4 * 2^n) * d₂ e.1 e.2 + (v + 4 * 2^n) * d₁ e.1 e.2 <
    |Z e.1 ω - Z e.2 ω|}

private theorem mixed_bad_le (hp : Admissible T «π») {a : E} (ha : a ∈ T)
    {d₂ d₁ : E → E → ℝ} {Z : E → Ω → ℝ}
    (hZ : ∀ x ∈ T, ∀ y ∈ T, ∀ s : ℝ, 0 ≤ s →
      P.real {ω | √s * d₂ x y + s * d₁ x y < |Z x ω - Z y ω|} ≤ 2 * exp (-s))
    {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    P.real (mixedBad T «π» a d₂ d₁ Z v n) ≤ 2 * exp (-v) * (1/2 : ℝ)^(n+1) := by
  have hc : (mixedEdges T «π» a n).card ≤ capacity n ^ 4 := by
    rw [mixedEdges, card_product]
    have h := (card_insert_le a (T.image («π» (n+1)))).trans (Nat.add_le_add_right (hp.size _) 1)
    rw [capacity_succ] at h
    refine (Nat.mul_le_mul (hp.size _) h).trans ?_
    have hb := two_le_capacity n
    calc
      _ ≤ capacity n * (capacity n * (capacity n * capacity n)) := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.mul_le_mul_right (capacity n * capacity n) hb]
      _ = _ := by ring
  have hm {x i} (hx : x ∈ T.image («π» i)) : x ∈ T := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hp.mem i y hy
  have hs : 0 ≤ v + 4 * 2^n := add_nonneg hv (by positivity)
  unfold mixedBad
  refine (measureReal_biUnion_finset_le _ _).trans (le_trans ?_ (mixed_level_budget n v))
  refine (sum_le_card_nsmul _ _ (2 * exp (-(v + 4 * 2^n))) ?_).trans ?_
  · intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp he
    have hy' : e.2 ∈ T := by
      rcases mem_insert.mp hy with hy | hy
      · exact hy.symm ▸ ha
      · exact hm hy
    exact hZ _ (hm hx) _ hy' _ hs
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/- Each link costs at most the sum of the distances from its endpoints
to x, in both metrics. The two successive partial sums count those two
contributions. -/
private theorem mixed_follow (hp : Admissible T «π») {d₂ d₁ : E → E → ℝ}
    (hd₂ : ∀ x y z, d₂ x z ≤ d₂ x y + d₂ y z) (hs₂ : ∀ x y, d₂ x y = d₂ y x)
    (h0₂ : ∀ x y, 0 ≤ d₂ x y)
    (hd₁ : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z) (hs₁ : ∀ x y, d₁ x y = d₁ y x)
    (h0₁ : ∀ x y, 0 ≤ d₁ x y) {B₂ B₁ D₂ D₁ v : ℝ}
    (hc₂ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, weight n * d₂ x («π» n x) ≤ B₂)
    (hc₁ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, (2 : ℝ)^n * d₁ x («π» n x) ≤ B₁)
    {a : E} (hD₂ : ∀ y ∈ T, d₂ y a ≤ D₂) (hD₁ : ∀ y ∈ T, d₁ y a ≤ D₁)
    (hv : 0 ≤ v) (Z : E → ℝ) {x : E} (hx : x ∈ T) {k N : ℕ}
    (hk : v ≤ (2 : ℝ)^k) (hk' : (2 : ℝ)^k ≤ 2 * v) (hkN : k ≤ N) (hend : «π» N x = x)
    (good : ∀ n ≤ N, ∀ e ∈ mixedEdges T «π» a n, |Z e.1 - Z e.2| ≤
      √(v + 4 * 2^n) * d₂ e.1 e.2 + (v + 4 * 2^n) * d₁ e.1 e.2) :
    |Z x - Z a| ≤ 3 * √v * D₂ + 9 * v * D₁ + 6 * B₂ + 10 * B₁ := by
  let C₂ (n : ℕ) := ∑ i ∈ range n, weight i * d₂ x («π» i x)
  let C₁ (n : ℕ) := ∑ i ∈ range n, (2 : ℝ)^i * d₁ x («π» i x)
  have cp₂ (n : ℕ) : 0 ≤ C₂ n :=
    sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (h0₂ _ _)
  have cp₁ (n : ℕ) : 0 ≤ C₁ n :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (h0₁ _ _)
  have cs₂ (n : ℕ) : C₂ (n+1) = C₂ n + weight n * d₂ x («π» n x) := sum_range_succ _ _
  have cs₁ (n : ℕ) : C₁ (n+1) = C₁ n + (2 : ℝ)^n * d₁ x («π» n x) := sum_range_succ _ _
  have h (n : ℕ) (hkn : k ≤ n) (hnN : n ≤ N) :
      |Z («π» n x) - Z a| ≤ 3 * √v * D₂ + 9 * v * D₁ +
        3 * (C₂ n + C₂ (n+1)) + 5 * (C₁ n + C₁ (n+1)) := by
    induction n, hkn using Nat.le_induction with
    | base =>
      have he : |Z («π» k x) - Z a| ≤
          √(v + 4 * 2^k) * d₂ («π» k x) a + (v + 4 * 2^k) * d₁ («π» k x) a :=
        good k hkN («π» k x, a)
          (mem_product.mpr ⟨mem_image_of_mem _ hx, mem_insert_self _ _⟩)
      have hmem := hp.mem k x hx
      have hsq : √(v + 4 * 2^k) ≤ 3 * √v := by
        calc
          √(v + 4 * 2^k) ≤ √((3 * √v) * (3 * √v)) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.mul_self_sqrt hv])
          _ = 3 * √v := Real.sqrt_mul_self (by positivity)
      have hlin : v + 4 * 2^k ≤ 9 * v := by linarith
      have h₂ : √(v + 4 * 2^k) * d₂ («π» k x) a ≤ 3 * √v * D₂ :=
        mul_le_mul hsq (hD₂ _ hmem) (h0₂ _ _) (by positivity)
      have h₁ : (v + 4 * 2^k) * d₁ («π» k x) a ≤ 9 * v * D₁ :=
        mul_le_mul hlin (hD₁ _ hmem) (h0₁ _ _) (by linarith)
      linarith [cp₂ k, cp₂ (k+1), cp₁ k, cp₁ (k+1)]
    | succ n hkn ih =>
      have ih' := ih (by omega)
      have hpow : (2 : ℝ)^k ≤ 2^n := pow_le_pow_right₀ (by norm_num) hkn
      have he : |Z («π» n x) - Z («π» (n+1) x)| ≤
          √(v + 4 * 2^n) * d₂ («π» n x) («π» (n+1) x) +
            (v + 4 * 2^n) * d₁ («π» n x) («π» (n+1) x) :=
        good n (by omega) («π» n x, «π» (n+1) x)
          (mem_product.mpr ⟨mem_image_of_mem _ hx, mem_insert_of_mem (mem_image_of_mem _ hx)⟩)
      have hsq : √(v + 4 * 2^n) ≤ 3 * weight n := by
        calc
          √(v + 4 * 2^n) ≤ √((3 * weight n) * (3 * weight n)) :=
            Real.sqrt_le_sqrt (by nlinarith [weight_sq n])
          _ = 3 * weight n := Real.sqrt_mul_self (mul_pos (by norm_num) (weight_pos n)).le
      have hlin : v + 4 * 2^n ≤ 5 * 2^n := by linarith
      have hw : weight n ≤ weight (n+1) := by linarith [(weight_step n).1, weight_pos n]
      have h2 : (2 : ℝ)^n ≤ 2^(n+1) := by
        rw [pow_succ]
        linarith [(by positivity : (0 : ℝ) < 2^n)]
      have ht₂ : d₂ («π» n x) («π» (n+1) x) ≤ d₂ x («π» n x) + d₂ x («π» (n+1) x) := by
        have ht := hd₂ («π» n x) x («π» (n+1) x)
        rwa [hs₂ («π» n x) x] at ht
      have ht₁ : d₁ («π» n x) («π» (n+1) x) ≤ d₁ x («π» n x) + d₁ x («π» (n+1) x) := by
        have ht := hd₁ («π» n x) x («π» (n+1) x)
        rwa [hs₁ («π» n x) x] at ht
      have hl₂ : weight n * d₂ («π» n x) («π» (n+1) x) ≤ C₂ (n+2) - C₂ n := by
        rw [cs₂ (n+1), cs₂ n]
        linarith [mul_le_mul_of_nonneg_left ht₂ (weight_pos n).le,
          mul_le_mul_of_nonneg_right hw (h0₂ x («π» (n+1) x))]
      have hl₁ : (2 : ℝ)^n * d₁ («π» n x) («π» (n+1) x) ≤ C₁ (n+2) - C₁ n := by
        rw [cs₁ (n+1), cs₁ n]
        linarith [mul_le_mul_of_nonneg_left ht₁ (by positivity : (0 : ℝ) ≤ 2^n),
          mul_le_mul_of_nonneg_right h2 (h0₁ x («π» (n+1) x))]
      have hinc : |Z («π» n x) - Z («π» (n+1) x)| ≤
          3 * (C₂ (n+2) - C₂ n) + 5 * (C₁ (n+2) - C₁ n) := by
        have hm₂ := mul_le_mul_of_nonneg_right hsq (h0₂ («π» n x) («π» (n+1) x))
        have hm₁ := mul_le_mul_of_nonneg_right hlin (h0₁ («π» n x) («π» (n+1) x))
        linarith
      have ht := abs_sub_le (Z («π» (n+1) x)) (Z («π» n x)) (Z a)
      rw [abs_sub_comm (Z («π» (n+1) x)) (Z («π» n x))] at ht
      linarith
  have hh := h N hkN le_rfl
  rw [hend] at hh
  have hb₂ : C₂ N + C₂ (N+1) ≤ B₂ + B₂ := add_le_add (hc₂ x hx N) (hc₂ x hx (N+1))
  have hb₁ : C₁ N + C₁ (N+1) ≤ B₁ + B₁ := add_le_add (hc₁ x hx N) (hc₁ x hx (N+1))
  linarith

/-- **Mixed tails on a shared admissible chain.** Let `d₂` and `d₁` be
nonnegative, symmetric functions satisfying the triangle inequality, for
instance two pseudometrics. Suppose every increment of `Z` on `T` has the
mixed tail `P(|Z x - Z y| > √s d₂(x,y) + s d₁(x,y)) ≤ 2e^{-s}` for
`s ≥ 0`. Let one admissible chain `π` have the costs
`∑ₙ 2^(n/2) d₂(x, πₙ x) ≤ B₂` and `∑ₙ 2^n d₁(x, πₙ x) ≤ B₁` for every
`x ∈ T`, where `weight n = √(2^n)`. Let `D₂` and `D₁` bound the
distances to the anchor `a`. Then for `v ≥ 1` the anchored supremum
exceeds `10 (B₂ + B₁ + √v D₂ + v D₁)` with probability at most
`2e^{-v}`. -/
theorem mixed_chaining_tail [IsProbabilityMeasure P] (hp : Admissible T «π»)
    {d₂ d₁ : E → E → ℝ}
    (hd₂ : ∀ x y z, d₂ x z ≤ d₂ x y + d₂ y z) (hs₂ : ∀ x y, d₂ x y = d₂ y x)
    (h0₂ : ∀ x y, 0 ≤ d₂ x y)
    (hd₁ : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z) (hs₁ : ∀ x y, d₁ x y = d₁ y x)
    (h0₁ : ∀ x y, 0 ≤ d₁ x y) {B₂ B₁ D₂ D₁ v : ℝ}
    (hc₂ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, weight n * d₂ x («π» n x) ≤ B₂)
    (hc₁ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, (2 : ℝ)^n * d₁ x («π» n x) ≤ B₁)
    {a : E} (ha : a ∈ T) (hD₂ : ∀ y ∈ T, d₂ y a ≤ D₂) (hD₁ : ∀ y ∈ T, d₁ y a ≤ D₁)
    (Z : E → Ω → ℝ)
    (hZ : ∀ x ∈ T, ∀ y ∈ T, ∀ s : ℝ, 0 ≤ s →
      P.real {ω | √s * d₂ x y + s * d₁ x y < |Z x ω - Z y ω|} ≤ 2 * exp (-s))
    (hv : 1 ≤ v) :
    P.real {ω | ∃ x ∈ T, 10 * (B₂ + B₁ + √v * D₂ + v * D₁) < |Z x ω - Z a ω|} ≤
      2 * exp (-v) := by
  have hv0 : 0 ≤ v := by linarith
  obtain ⟨k, hk, hk'⟩ := mixed_start hv
  obtain ⟨M, hm⟩ := hp.exact_from
  let N := max k M
  let A := mixedBad T «π» a d₂ d₁ Z v
  have hB₂ : 0 ≤ B₂ := by simpa using hc₂ a ha 0
  have hB₁ : 0 ≤ B₁ := by simpa using hc₁ a ha 0
  have hn₂ : 0 ≤ √v * D₂ := mul_nonneg (Real.sqrt_nonneg _) ((h0₂ a a).trans (hD₂ a ha))
  have hn₁ : 0 ≤ v * D₁ := mul_nonneg hv0 ((h0₁ a a).trans (hD₁ a ha))
  have hsub : {ω | ∃ x ∈ T, 10 * (B₂ + B₁ + √v * D₂ + v * D₁) < |Z x ω - Z a ω|} ⊆
      ⋃ i ∈ range (N+1), A i := by
    rintro ω ⟨x, hx, he⟩
    by_contra hn
    have hgood : ∀ n ≤ N, ∀ e ∈ mixedEdges T «π» a n, |Z e.1 ω - Z e.2 ω| ≤
        √(v + 4 * 2^n) * d₂ e.1 e.2 + (v + 4 * 2^n) * d₁ e.1 e.2 := by
      intro n hnN e hem
      exact le_of_not_gt fun ht => hn (Set.mem_iUnion₂.mpr
        ⟨n, mem_range.mpr (Nat.lt_succ_of_le hnN), Set.mem_iUnion₂.mpr ⟨e, hem, ht⟩⟩)
    have hf : |Z x ω - Z a ω| ≤ 3 * √v * D₂ + 9 * v * D₁ + 6 * B₂ + 10 * B₁ :=
      mixed_follow hp hd₂ hs₂ h0₂ hd₁ hs₁ h0₁ hc₂ hc₁ hD₂ hD₁ hv0 (fun t => Z t ω)
      hx hk hk' (le_max_left _ M) (hm N (le_max_right _ _) _ hx) hgood
    linarith
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ A).trans ?_)
  refine (sum_le_sum (fun n _ => mixed_bad_le hp ha hZ hv0 n)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (mixed_geometric_budget _)

/-- The same bound for two pseudometrics pulled back along maps into
pseudometric spaces. -/
theorem mixed_chaining_tail_dist [IsProbabilityMeasure P] {M₂ M₁ : Type*}
    [PseudoMetricSpace M₂] [PseudoMetricSpace M₁] (ρ₂ : E → M₂) (ρ₁ : E → M₁)
    (hp : Admissible T «π»)
    {B₂ B₁ D₂ D₁ v : ℝ}
    (hc₂ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, weight n * dist (ρ₂ x) (ρ₂ («π» n x)) ≤ B₂)
    (hc₁ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, (2 : ℝ)^n * dist (ρ₁ x) (ρ₁ («π» n x)) ≤ B₁)
    {a : E} (ha : a ∈ T) (hD₂ : ∀ y ∈ T, dist (ρ₂ y) (ρ₂ a) ≤ D₂)
    (hD₁ : ∀ y ∈ T, dist (ρ₁ y) (ρ₁ a) ≤ D₁) (Z : E → Ω → ℝ)
    (hZ : ∀ x ∈ T, ∀ y ∈ T, ∀ s : ℝ, 0 ≤ s →
      P.real {ω | √s * dist (ρ₂ x) (ρ₂ y) + s * dist (ρ₁ x) (ρ₁ y) <
        |Z x ω - Z y ω|} ≤ 2 * exp (-s))
    (hv : 1 ≤ v) :
    P.real {ω | ∃ x ∈ T, 10 * (B₂ + B₁ + √v * D₂ + v * D₁) < |Z x ω - Z a ω|} ≤
      2 * exp (-v) :=
  mixed_chaining_tail hp (d₂ := fun x y => dist (ρ₂ x) (ρ₂ y))
    (d₁ := fun x y => dist (ρ₁ x) (ρ₁ y))
    (fun _ _ _ => dist_triangle _ _ _) (fun _ _ => dist_comm _ _) (fun _ _ => dist_nonneg)
    (fun _ _ _ => dist_triangle _ _ _) (fun _ _ => dist_comm _ _) (fun _ _ => dist_nonneg)
    hc₂ hc₁ ha hD₂ hD₁ Z hZ hv

end GenericChaining
