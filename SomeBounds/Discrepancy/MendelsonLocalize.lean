import SomeBounds.Discrepancy.MendelsonGamma

/-!
# Localizing internal chains

Talagrand, Upper and Lower Bounds for Stochastic Processes, 2nd ed.,
Theorem 2.15.3, (2.181)–(2.183), pp. 83–84. One application of the
refinement argument suffices for each desired bound on the infimal
tails in Mendelson's Definition 2.5. At level k+1 combine the level-k
nets in the balls about a fixed net of the full class. The number of
balls is at most the capacity at k and the weight grows by at most two.
-/

noncomputable section
open Filter Topology Finset Real
open MendelsonPartialColoring.Links
open scoped Classical

namespace SomeBounds.Discrepancy.Mendelson.Local
variable {A E : Type*} [PseudoMetricSpace E] {g : A → E} {δ : ℝ}

abbrev Cell (g : A → E) (z : A) (δ : ℝ) := {a : A // dist (g a) (g z) < δ}

private lemma cover {c : Nets A} {B : ℝ} (hc : Cost g c 0 B) (hd : 0 < δ) :
    ∃ s, ∀ a, dist (g a) (g (c.p s a)) < δ := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ((B / δ)^2) (show (1 : ℝ) < 2 by norm_num)
  have h : B / δ < w s := lt_sqrt_of_sq_lt hs
  have h' := (div_lt_iff₀ hd).mp h
  refine ⟨s, fun a => ?_⟩
  have hb := hc.2 a (s+1)
  simp only [Nat.zero_add] at hb
  have hu := single_le_sum (f := fun k => w k * dist (g a) (g (c.p k a)))
    (fun k _ => mul_nonneg (w_pos k).le dist_nonneg) (mem_range.mpr (Nat.lt_succ_self s))
  exact lt_of_mul_lt_mul_left ((hu.trans hb).trans_lt h') (w_pos s).le

private lemma cap_mono : Monotone cap := by
  apply monotone_nat_of_le_succ
  intro s
  have := cap_growth s
  omega

private def merge (c : Nets A) (s : ℕ) (h : ∀ a, dist (g a) (g (c.p s a)) < δ)
    (q : ∀ z, Nets (Cell g z δ)) : Nets A where
  nodes k := if s < k then
    (c.nodes s).biUnion fun z => ((q z).nodes (k-1)).image Subtype.val
    else c.nodes k
  size k := by
    split_ifs with hk
    · refine card_biUnion_le.trans ?_
      refine (sum_le_sum (g := fun _ => cap (k-1))
        (fun z _ => card_image_le.trans ((q z).size _))).trans ?_
      rw [sum_const, smul_eq_mul]
      have hsz := (c.size s).trans (cap_mono (show s ≤ k-1 by omega))
      refine (Nat.mul_le_mul_right _ hsz).trans ?_
      rw [← cap_step, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    · exact c.size k
  root := by simp [c.root]
  p k a := if s < k then ((q (c.p s a)).p (k-1) ⟨a, h a⟩).val else c.p k a
  mem k a := by
    split_ifs
    · exact mem_biUnion.mpr ⟨_, c.mem s a, mem_image_of_mem _ ((q (c.p s a)).mem _ _)⟩
    · exact c.mem k a

private lemma merge_cost (c : Nets A) (s : ℕ)
    (h : ∀ a, dist (g a) (g (c.p s a)) < δ) (q : ∀ z, Nets (Cell g z δ))
    {b : ℝ} (hb : 0 ≤ b) (hq : ∀ z, Cost (fun a : Cell g z δ => g a.val) (q z) 0 b)
    {r : ℕ} (hr : s < r) : Cost g (merge c s h q) r (2 * b) := by
  refine ⟨by positivity, fun a N => ?_⟩
  let z := c.p s a
  let x : Cell g z δ := ⟨a, h a⟩
  let f (k : ℕ) := w k * dist (g a) (g (((q z).p k x).val))
  have hsum : ∑ i ∈ range N, f (r-1+i) ≤ b := by
    have ht := (hq z).2 x (r-1+N)
    simp only [zero_add, sum_range_add] at ht
    exact (le_add_of_nonneg_left (sum_nonneg (s := range (r-1)) (f := f)
      fun i _ => mul_nonneg (w_pos i).le dist_nonneg)).trans ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hk : s < r+i := by omega
  have hw : w (r+i) ≤ 2 * w (r-1+i) := by
    rw [show r+i = r-1+i+1 by omega]
    exact (GenericChaining.weight_step _).2
  simp only [merge, ite_eq_left hk, show r+i-1 = r-1+i by omega, f, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw dist_nonneg

/-- Uniformly small local costs imply vanishing infimal tails. Each
accuracy can use its own cover and its own family of internal nets. -/
theorem tendsto_gamma (hfin : (costs g 0).Nonempty)
    (hlocal : ∀ b > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z,
      ∃ c : Nets (Cell g z δ), Cost (fun a => g a.val) c 0 b) :
    Tendsto (gamma g) atTop (𝓝 0) := by
  obtain ⟨B, c, hc⟩ := hfin
  refine tendsto_order.mpr ⟨fun _ hl => Eventually.of_forall fun s =>
    hl.trans_le (gamma_nn g s), ?_⟩
  intro ε he
  obtain ⟨δ, hd, hq⟩ := hlocal (ε / 4) (by positivity)
  obtain ⟨s, hs⟩ := cover hc hd
  choose q hq' using hq
  filter_upwards [eventually_gt_atTop s] with r hr
  have hcost := merge_cost c s hs q (by positivity : 0 ≤ ε / 4) hq' hr
  have hl : BddBelow (costs g r) :=
    ⟨0, by rintro b ⟨_, hb⟩; exact hb.1⟩
  exact (csInf_le hl (show 2 * (ε / 4) ∈ costs g r from ⟨_, hcost⟩)).trans_lt (by linarith)

end SomeBounds.Discrepancy.Mendelson.Local
