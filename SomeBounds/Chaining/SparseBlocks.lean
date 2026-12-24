import SomeBounds.Chaining.L1Width

/-!
# Sparse blocks in decreasing order

Sort the coordinates of `x ∈ ℝ^d` by decreasing magnitude and group the
sorted positions in consecutive blocks of `k`. Block `b` holds the positions
`b k, …, b k + k - 1`. Every coordinate of block `b + 1` is at most every
coordinate of block `b`. When block `b + 1` is nonempty, block `b` is full, so
each coordinate of block `b + 1` is at most the average `S_b / k` of block `b`,
where `S_b` is its absolute sum. Hence the norm of block `b + 1` is at most
`√k · S_b / k = S_b / √k`. The first block has norm at most `‖x‖`, and the
absolute sums of the blocks add up to `∑ |x_j|`. So the norms of the blocks
sum to at most `‖x‖ + ∑ |x_j| / √k`.

This is the decreasing-order construction in the proof of the sparse-blocks
lemma of the SDID appendix. On the localized `ℓ₁` ball `S_t` with
`k = min(d, ⌈4/t²⌉)` the blocks have total norm at most `2t`.
-/

noncomputable section
open Finset Real

namespace GenericChaining

variable {d k : ℕ}

/-- The permutation listing the coordinates of `x` by decreasing magnitude. -/
def descOrder (x : V d) : Equiv.Perm (Fin d) :=
  Tuple.sortDesc fun j => |x j|

/-- The block of coordinate `i`: its position in decreasing order, divided by `k`. -/
def blockIndex (k : ℕ) (x : V d) (i : Fin d) : ℕ :=
  ((descOrder x).symm i : ℕ) / k

/-- The coordinates in block `b`. -/
def blockSupport (k : ℕ) (x : V d) (b : ℕ) : Finset (Fin d) :=
  univ.filter fun i => blockIndex k x i = b

/-- Block `b`: the restriction of `x` to the coordinates in block `b`. -/
def sparseBlock (k : ℕ) (x : V d) (b : ℕ) : V d :=
  WithLp.toLp 2 fun i => if blockIndex k x i = b then x i else 0

theorem sparseBlock_apply (x : V d) (b : ℕ) (i : Fin d) :
    sparseBlock k x b i = if blockIndex k x i = b then x i else 0 := rfl

theorem abs_sparseBlock_apply (x : V d) (b : ℕ) (i : Fin d) :
    |sparseBlock k x b i| = if blockIndex k x i = b then |x i| else 0 := by
  rw [sparseBlock_apply]
  split_ifs <;> simp

/-- A natural number lies in block `b` exactly when it is in `[b k, b k + k)`. -/
private theorem div_eq_iff_mem_Ico (hk : 0 < k) {p b : ℕ} :
    p / k = b ↔ b * k ≤ p ∧ p < b * k + k := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self p k,
      ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_add_one (p / k))).trans_eq (by ring)⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm
      (Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr (h2.trans_eq (by ring))))
      ((Nat.le_div_iff_mul_le hk).mpr h1)

theorem blockIndex_lt (x : V d) (i : Fin d) : blockIndex k x i < d :=
  (Nat.div_le_self _ k).trans_lt ((descOrder x).symm i).isLt

/-- Each block has at most `k` coordinates. -/
theorem card_blockSupport_le (hk : 0 < k) (x : V d) (b : ℕ) :
    (blockSupport k x b).card ≤ k := by
  calc (blockSupport k x b).card ≤ (Ico (b * k) (b * k + k)).card := by
        refine card_le_card_of_injOn (fun i => ((descOrder x).symm i : ℕ)) (fun i hi => ?_)
          (fun i _ j _ hij => (descOrder x).symm.injective (Fin.ext hij))
        rw [mem_coe, blockSupport, mem_filter] at hi
        rw [mem_coe, mem_Ico]
        exact (div_eq_iff_mem_Ico hk).mp hi.2
    _ = k := by simp

theorem sparseBlock_eq_zero (x : V d) {b : ℕ} {i : Fin d} (hi : i ∉ blockSupport k x b) :
    sparseBlock k x b i = 0 := by
  have h : blockIndex k x i ≠ b := by simpa [blockSupport] using hi
  simp [sparseBlock_apply, h]

/-- The blocks add up to `x`. -/
theorem sum_sparseBlock (x : V d) : ∑ b ∈ range d, sparseBlock k x b = x := by
  ext i
  simp [WithLp.ofLp_sum, sparseBlock_apply, blockIndex_lt]

theorem sum_abs_sparseBlock (x : V d) (b : ℕ) :
    ∑ i, |sparseBlock k x b i| = ∑ i ∈ blockSupport k x b, |x i| := by
  rw [blockSupport, sum_filter]
  exact sum_congr rfl fun i _ => abs_sparseBlock_apply x b i

/-- The absolute sums of the blocks add up to the absolute sum of `x`. -/
theorem sum_sum_abs_sparseBlock (x : V d) :
    ∑ b ∈ range d, ∑ i, |sparseBlock k x b i| = ∑ i, |x i| := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [abs_sparseBlock_apply, blockIndex_lt]

theorem norm_sparseBlock_sq (x : V d) (b : ℕ) :
    ‖sparseBlock k x b‖ ^ 2 = ∑ i ∈ blockSupport k x b, x i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, blockSupport, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [sparseBlock_apply]
  split_ifs <;> simp

/-- Every block, in particular the first, has norm at most `‖x‖`. -/
theorem norm_sparseBlock_le (x : V d) (b : ℕ) : ‖sparseBlock k x b‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  rw [sparseBlock_apply]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Each coordinate of block `b + 1` is at most the average absolute value
of block `b`, which is then full. -/
private theorem abs_le_of_mem_succ (hk : 0 < k) (x : V d) {b : ℕ} {i : Fin d}
    (hi : i ∈ blockSupport k x (b + 1)) :
    |x i| * k ≤ ∑ j ∈ blockSupport k x b, |x j| := by
  rw [blockSupport, mem_filter] at hi
  have hpos := (div_eq_iff_mem_Ico hk).mp hi.2
  have hlt : b * k + k < d := by
    have h1 : b * k + k ≤ ((descOrder x).symm i : ℕ) := hpos.1.trans_eq' (by ring)
    exact h1.trans_lt ((descOrder x).symm i).isLt
  let lo : Fin d := ⟨b * k, by omega⟩
  let hi' : Fin d := ⟨b * k + k, hlt⟩
  -- The positions of block `b` all come before the position of `i`.
  have hterm (p : Fin d) (hp : p ∈ Ico lo hi') : |x i| ≤ |x (descOrder x p)| := by
    rw [mem_Ico] at hp
    have hle : p ≤ (descOrder x).symm i := by
      have h2 : (p : ℕ) < b * k + k := hp.2
      have h3 : b * k + k ≤ ((descOrder x).symm i : ℕ) := hpos.1.trans_eq' (by ring)
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have h := Tuple.antitone_sortDesc (fun j => |x j|) hle
    simpa [descOrder] using h
  -- The coordinates at those positions lie in block `b`.
  have hsub : (Ico lo hi').map (descOrder x).toEmbedding ⊆ blockSupport k x b := by
    intro j hj
    rw [mem_map] at hj
    obtain ⟨p, hp, rfl⟩ := hj
    rw [mem_Ico] at hp
    rw [blockSupport, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h1 : b * k ≤ (p : ℕ) := hp.1
    have h2 : (p : ℕ) < b * k + k := hp.2
    simpa [blockIndex] using (div_eq_iff_mem_Ico hk).mpr ⟨h1, h2⟩
  have hcard : (Ico lo hi').card = k := by
    rw [Fin.card_Ico]
    show b * k + k - b * k = k
    omega
  calc |x i| * k = (Ico lo hi').card • |x i| := by rw [hcard, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ Ico lo hi', |x (descOrder x p)| := card_nsmul_le_sum _ _ _ hterm
    _ = ∑ j ∈ (Ico lo hi').map (descOrder x).toEmbedding, |x j| := by
        rw [sum_map]
        rfl
    _ ≤ ∑ j ∈ blockSupport k x b, |x j| :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Each later block has norm at most the absolute sum of the preceding block
divided by `√k`. This includes a shorter final block. -/
theorem norm_sparseBlock_succ_le (hk : 0 < k) (x : V d) (b : ℕ) :
    ‖sparseBlock k x (b + 1)‖ ≤ (∑ i, |sparseBlock k x b i|) / √k := by
  rw [sum_abs_sparseBlock]
  set S := ∑ j ∈ blockSupport k x b, |x j| with hS
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hcoord (i : Fin d) (hi : i ∈ blockSupport k x (b + 1)) : x i ^ 2 ≤ (S / k) ^ 2 := by
    have h : |x i| ≤ S / k := (le_div_iff₀ hk0).mpr (abs_le_of_mem_succ hk x hi)
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hcard : ((blockSupport k x (b + 1)).card : ℝ) ≤ k := by
    exact_mod_cast card_blockSupport_le hk x (b + 1)
  have hsq : ‖sparseBlock k x (b + 1)‖ ^ 2 ≤ (S / √k) ^ 2 := by
    calc ‖sparseBlock k x (b + 1)‖ ^ 2 = ∑ i ∈ blockSupport k x (b + 1), x i ^ 2 :=
          norm_sparseBlock_sq x (b + 1)
      _ ≤ ∑ _i ∈ blockSupport k x (b + 1), (S / k) ^ 2 := sum_le_sum hcoord
      _ = ((blockSupport k x (b + 1)).card : ℝ) * (S / k) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (S / k) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = (S / √k) ^ 2 := by
          rw [div_pow, div_pow, sq_sqrt hk0.le, pow_two (k : ℝ), mul_div_assoc',
            mul_comm (k : ℝ) (S ^ 2), mul_div_mul_right _ _ hk0.ne']
  exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg hS0 (sqrt_nonneg _)) hsq

/-- The norms of the blocks sum to at most `‖x‖ + ∑ |x_j| / √k`. -/
theorem sum_norm_sparseBlock_le (hk : 0 < k) (x : V d) :
    ∑ b ∈ range d, ‖sparseBlock k x b‖ ≤ ‖x‖ + (∑ i, |x i|) / √k := by
  have hnn (b : ℕ) : 0 ≤ (∑ i, |sparseBlock k x b i|) / √k :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [range_zero, sum_empty]
    exact add_nonneg (norm_nonneg x) (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
      (sqrt_nonneg _))
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [sum_range_succ']
  calc ∑ b ∈ range m, ‖sparseBlock k x (b + 1)‖ + ‖sparseBlock k x 0‖
      ≤ ∑ b ∈ range m, (∑ i, |sparseBlock k x b i|) / √k + ‖x‖ :=
        add_le_add (sum_le_sum fun b _ => norm_sparseBlock_succ_le hk x b)
          (norm_sparseBlock_le x 0)
    _ ≤ ∑ b ∈ range (m + 1), (∑ i, |sparseBlock k x b i|) / √k + ‖x‖ :=
        add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ m))
          fun b _ _ => hnn b) le_rfl
    _ = ‖x‖ + (∑ i, |x i|) / √k := by
        rw [← sum_div, sum_sum_abs_sparseBlock, add_comm]

/-- **Sparse blocks.** For `k ≥ 1`, `x` is a finite sum of vectors `y_b`, each
vanishing off a set of at most `k` coordinates. The first has norm at most
`‖x‖`, each later one has norm at most the absolute sum of the preceding one
divided by `√k`, the absolute sums add up to `∑ |x_j|`, and the norms sum to at
most `‖x‖ + ∑ |x_j| / √k`. -/
theorem exists_sparse_blocks (hk : 1 ≤ k) (x : V d) :
    ∃ (n : ℕ) (y : Fin n → V d), ∑ b, y b = x ∧
      (∀ b, ∃ I : Finset (Fin d), I.card ≤ k ∧ ∀ j ∉ I, y b j = 0) ∧
      (∀ hn : 0 < n, ‖y ⟨0, hn⟩‖ ≤ ‖x‖) ∧
      (∀ (b : ℕ) (hb : b + 1 < n), ‖y ⟨b + 1, hb⟩‖ ≤ (∑ j, |y ⟨b, by omega⟩ j|) / √k) ∧
      ∑ b, ∑ j, |y b j| = ∑ j, |x j| ∧
      ∑ b, ‖y b‖ ≤ ‖x‖ + (∑ j, |x j|) / √k := by
  refine ⟨d, fun b => sparseBlock k x b, ?_,
    fun b => ⟨blockSupport k x b, card_blockSupport_le hk x b, fun j hj => sparseBlock_eq_zero x hj⟩,
    fun _ => norm_sparseBlock_le x 0, fun b _ => norm_sparseBlock_succ_le hk x b, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun b => sparseBlock k x b)]
    exact sum_sparseBlock x
  · rw [Fin.sum_univ_eq_sum_range (fun b => ∑ j, |sparseBlock k x b j|)]
    exact sum_sum_abs_sparseBlock x
  · rw [Fin.sum_univ_eq_sum_range (fun b => ‖sparseBlock k x b‖)]
    exact sum_norm_sparseBlock_le hk x

/-- **Sparse blocks on the localized `ℓ₁` ball.** For `t > 0` and
`x ∈ S_t = {‖x‖₁ ≤ 2, ‖x‖ ≤ t}`, with `k = min(d, ⌈4/t²⌉)`, `x` is a finite sum
of vectors each vanishing off at most `k` coordinates, with total norm at most
`2t`. If `k = d`, one block suffices. Otherwise `√k ≥ 2/t`, so the later
blocks cost at most `∑ |x_j| / √k ≤ t` and the first at most `t`. -/
theorem sparse_blocks_localL1Ball {t : ℝ} (ht : 0 < t) {x : V d}
    (hx : x ∈ localL1Ball d t) :
    ∃ (n : ℕ) (y : Fin n → V d), ∑ b, y b = x ∧
      (∀ b, ∃ I : Finset (Fin d), I.card ≤ min d ⌈4 / t ^ 2⌉₊ ∧ ∀ j ∉ I, y b j = 0) ∧
      ∑ b, ‖y b‖ ≤ 2 * t := by
  obtain ⟨hl1, hl2⟩ := hx
  by_cases hkd : d ≤ ⌈4 / t ^ 2⌉₊
  · refine ⟨1, fun _ => x, by rw [Fin.sum_univ_one],
      fun _ => ⟨univ, (card_fin d).le.trans (le_min le_rfl hkd),
        fun j hj => absurd (mem_univ j) hj⟩, ?_⟩
    rw [Fin.sum_univ_one]
    linarith
  · rw [not_le] at hkd
    have hk1 : 1 ≤ ⌈4 / t ^ 2⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
    obtain ⟨n, y, hsum, hsupp, -, -, -, hnorm⟩ := exists_sparse_blocks hk1 x
    refine ⟨n, y, hsum, fun b => ?_, hnorm.trans ?_⟩
    · obtain ⟨I, hI, hI0⟩ := hsupp b
      exact ⟨I, hI.trans_eq (min_eq_right hkd.le).symm, hI0⟩
    · have hk0 : (0 : ℝ) < ⌈4 / t ^ 2⌉₊ := by exact_mod_cast hk1
      have h4 : 4 ≤ t ^ 2 * (⌈4 / t ^ 2⌉₊ : ℝ) := by
        have h := (div_le_iff₀ (pow_pos ht 2)).mp (Nat.le_ceil (4 / t ^ 2))
        linarith [mul_comm (t ^ 2) (⌈4 / t ^ 2⌉₊ : ℝ)]
      have h2 : 2 ≤ t * √(⌈4 / t ^ 2⌉₊ : ℝ) := by
        have h := sqrt_le_sqrt h4
        rw [sqrt_mul (sq_nonneg t), sqrt_sq ht.le] at h
        have h' : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hrest : (∑ j, |x j|) / √(⌈4 / t ^ 2⌉₊ : ℝ) ≤ t :=
        (div_le_iff₀ (sqrt_pos.mpr hk0)).mpr (hl1.trans h2)
      linarith

end GenericChaining
