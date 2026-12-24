import Mathlib

/-!
# From growth to admissible chains

At scale R the greedy centers are chosen in decreasing order of the
functional on balls of radius 3R/64. Covered points move to scale R/4.
For every remaining point the growth condition gives a drop between
its balls of radii 3R and 3R/64. The potential below charges both kinds
of steps, including consecutive steps spent at the same scale.
-/

noncomputable section
open Finset
open Real (log log_pow sq_sqrt sqrt_mul sqrt_nonneg)
open scoped Classical
namespace GenericChaining

def capacity (n : ℕ) : ℕ := 2 ^ (2 ^ n : ℕ)

def weight (n : ℕ) : ℝ := √(2 ^ n : ℝ)

theorem two_le_capacity (n : ℕ) : 2 ≤ capacity n := by
  exact Nat.le_self_pow (by positivity : 2 ^ n ≠ (0 : ℕ)) 2

theorem capacity_succ (n : ℕ) : capacity (n+1) = capacity n * capacity n := by
  unfold capacity
  rw [pow_succ 2 n, mul_two, pow_add]

theorem log_capacity (n : ℕ) : log (capacity n) = (2 : ℝ) ^ n * log 2 := by
  unfold capacity
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weight_sq (n : ℕ) : (weight n) ^ 2 = (2 : ℝ) ^ n := sq_sqrt (by positivity)

theorem weight_succ (n : ℕ) : weight (n+1) = weight n * √2 := by
  unfold weight
  rw [pow_succ, sqrt_mul (by positivity)]

theorem weight_step (n : ℕ) : 4 / 3 * weight n ≤ weight (n+1) ∧
    weight (n+1) ≤ 2 * weight n := by
  rw [weight_succ, mul_comm (weight n)]
  have h := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := sqrt_nonneg 2
  exact ⟨mul_le_mul_of_nonneg_right (by nlinarith) (weight_pos n).le,
    mul_le_mul_of_nonneg_right (by nlinarith) (weight_pos n).le⟩

variable {E : Type*} [PseudoMetricSpace E] {T : Finset E} {F : Finset E → ℝ}

/-- A chain records a representative of each point at each level.
Its image at level zero is a singleton. Once the budget accommodates
all points, we may use the identity at no cost. -/
structure Admissible (T : Finset E) (π : ℕ → E → E) : Prop where
  mem : ∀ n, ∀ x ∈ T, π n x ∈ T
  root : (T.image (π 0)).card = 1
  size : ∀ n, (T.image (π n)).card ≤ capacity n
  exact_from : ∃ N, ∀ n ≥ N, ∀ x ∈ T, π n x = x

def costLE (T : Finset E) (π : ℕ → E → E) (b : ℝ) : Prop :=
  ∀ x ∈ T, ∀ N, ∑ n ∈ range N, weight n * dist x (π n x) ≤ b

/-- The subset version of Talagrand's γ₂. Taking the infimum over
representatives allows a nearest point in every net. Finite partial
sums suffice because the representatives eventually equal the point. -/
def gamma2 (T : Finset E) : ℝ :=
  sInf {b : ℝ | 0 ≤ b ∧ ∃ π, Admissible T π ∧ costLE T π b}

/-- Normalization of the growth condition at the cardinalities used
in the construction. Multiplying a functional by a constant adjusts
the coefficient of the gain. -/
structure Growth (F : Finset E → ℝ) : Prop where
  nonneg : ∀ A, A.Nonempty → 0 ≤ F A
  mono : ∀ {A B}, A.Nonempty → A ⊆ B → F A ≤ F B
  gain : ∀ (n : ℕ) (A : Finset E) (t : Fin (capacity n) → E)
    (C : Fin (capacity n) → Finset E) (σ b : ℝ), 0 ≤ σ →
    (∀ i j, i ≠ j → 5 * σ ≤ dist (t i) (t j)) →
    (∀ i, (C i).Nonempty) → (∀ i, C i ⊆ A) →
    (∀ i, ∀ x ∈ C i, dist x (t i) ≤ σ) → (∀ i, b ≤ F (C i)) →
    b + 32 * weight n * σ ≤ F A

private theorem greedy (g : E → ℝ) (r : ℝ) (hr : 0 ≤ r) (m : ℕ) (B : Finset E) :
    ∃ S : Finset E, S ⊆ B ∧ S.card ≤ m ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → r ≤ dist a b) ∧
      ∀ x ∈ B, (∃ y ∈ S, dist x y ≤ r) ∨ (S.card = m ∧ ∀ y ∈ S, g x ≤ g y) := by
  induction m generalizing B with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    by_cases he : B.Nonempty
    · obtain ⟨a, ha, hmax⟩ := exists_max_image B g he
      obtain ⟨S, hS, hm, hsep, hrest⟩ := ih (B.filter fun x => r < dist x a)
      have hs (x) (hx : x ∈ S) := mem_filter.mp (hS hx)
      have hn : a ∉ S := fun h => by simpa [not_lt.mpr hr] using (hs _ h).2
      refine ⟨insert a S, insert_subset ha (hS.trans (filter_subset _ _)), ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hn]
        omega
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · rw [dist_comm]; exact (hs _ hy').2.le
        · exact (hs _ hx').2.le
        · exact hsep x hx' y hy' hxy
      · intro x hx
        by_cases hd : dist x a ≤ r
        · exact Or.inl ⟨a, mem_insert_self _ _, hd⟩
        rcases hrest x (mem_filter.mpr ⟨hx, lt_of_not_ge hd⟩) with ⟨y, hy, hd'⟩ | ⟨hc, hg⟩
        · exact Or.inl ⟨y, mem_insert_of_mem hy, hd'⟩
        · refine Or.inr ⟨by rw [card_insert_of_notMem hn, hc], ?_⟩
          intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact hmax _ hx
          · exact hg y hy
    · exact ⟨∅, by simp [not_nonempty_iff_eq_empty.mp he]⟩

private def ball (T : Finset E) (x : E) (r : ℝ) := T.filter fun y => dist y x ≤ r

private theorem center {x : E} (hx : x ∈ T) {r : ℝ} (hr : 0 ≤ r) :
    (ball T x r).Nonempty := ⟨x, mem_filter.mpr ⟨hx, by simpa using hr⟩⟩

private theorem nested (T : Finset E) (x : E) {r s : ℝ} (h : r ≤ s) :
    ball T x r ⊆ ball T x s := by
  intro y hy
  obtain ⟨hyT, hd⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyT, hd.trans h⟩

private def total (F : Finset E → ℝ) (T : Finset E) (x : E) (R : ℝ) :=
  F (ball T x (3*R)) + F (ball T x (3*R/4)) + F (ball T x (3*R/16))

private theorem total_mono (hF : Growth F) {x : E} (hx : x ∈ T)
    {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : total F T x r ≤ total F T x s := by
  unfold total
  refine add_le_add (add_le_add ?_ ?_) ?_ <;>
    exact hF.mono (center hx (by positivity)) (nested T x (by linarith))

private theorem total_bounds (hF : Growth F) {x : E} (hx : x ∈ T)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ total F T x r ∧ total F T x r ≤ 3 * F T := by
  have hh (s : ℝ) (hs : 0 ≤ s) : 0 ≤ F (ball T x s) ∧ F (ball T x s) ≤ F T :=
    ⟨hF.nonneg _ (center hx hs), hF.mono (center hx hs) (filter_subset _ _)⟩
  unfold total
  constructor <;> linarith [hh (3*r) (by positivity), hh (3*r/4) (by positivity),
    hh (3*r/16) (by positivity)]

/- Write H(R) for the sum of the three local values. The difference
H(R) - H(R/4) cancels the two middle radii. For a missed point this
difference is at least weight n * R, so the first term in the maximum
still wins at level n+1. For a covered point H(R/4) bounds the next
maximum from above. In either case the potential drops by at least
weight n * R / 12. -/
private def potential (F : Finset E → ℝ) (T : Finset E) (x : E) (n : ℕ) (R : ℝ) :=
  max (total F T x R - weight n * R / 2) (total F T x (R/4)) + weight n * R / 4

private theorem potential_bounds (hF : Growth F) {x : E} (hx : x ∈ T)
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    total F T x (R/4) + weight n * R / 4 ≤ potential F T x n R ∧
    potential F T x n R ≤ total F T x R + weight n * R / 4 := by
  unfold potential
  refine ⟨add_le_add (le_max_right _ _) le_rfl, add_le_add (max_le ?_ ?_) le_rfl⟩
  · exact sub_le_self _ (div_nonneg (mul_nonneg (weight_pos n).le hR) (by norm_num))
  · exact total_mono hF hx (by positivity) (by linarith)

private theorem shrink (hF : Growth F) {x : E} (hx : x ∈ T)
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    weight n * R + 12 * potential F T x (n+1) (R/4) ≤ 12 * potential F T x n R := by
  linarith [(potential_bounds hF hx n hR).1,
    (potential_bounds hF hx (n+1) (show 0 ≤ R/4 by positivity)).2,
    mul_le_mul_of_nonneg_right (weight_step n).2 hR, mul_nonneg (weight_pos n).le hR]

private theorem stay (x : E) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (h : F (ball T x (3*R/64)) + weight n * R ≤ F (ball T x (3*R))) :
    weight n * R + 12 * potential F T x (n+1) R ≤ 12 * potential F T x n R := by
  have hg : total F T x (R/4) + weight n * R ≤ total F T x R := by
    unfold total
    rw [show 3*(R/4) = 3*R/4 by ring, show 3*R/4/4 = 3*R/16 by ring,
      show 3*R/4/16 = 3*R/64 by ring]
    linarith
  have h₁ := mul_le_mul_of_nonneg_right (weight_step n).1 hR
  have h₂ := mul_le_mul_of_nonneg_right (weight_step n).2 hR
  unfold potential
  rw [max_eq_left (show total F T x (R/4) ≤ total F T x R - weight (n+1) * R / 2
    by linarith)]
  linarith [le_max_left (total F T x R - weight n * R / 2) (total F T x (R/4))]

/- All the selected centers and their small balls lie in the large ball
about any point missed by the greedy cover. -/
private theorem missed (hF : Growth F) (n : ℕ) {z x : E} {R : ℝ} (hR : 0 ≤ R)
    (hx : dist x z ≤ R) (S : Finset E) (hs : S ⊆ ball T z R) (hc : S.card = capacity n)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R/4 ≤ dist a b)
    (hg : ∀ y ∈ S, F (ball T x (3*R/64)) ≤ F (ball T y (3*R/64))) :
    F (ball T x (3*R/64)) + weight n * R ≤ F (ball T x (3*R)) := by
  let e := (equivFinOfCardEq hc).symm
  let t (i : Fin (capacity n)) := (e i).val
  have ht (i) : t i ∈ S := (e i).property
  have hb (i) := mem_filter.mp (hs (ht i))
  have hσ : 0 ≤ 3*R/64 := by positivity
  refine le_trans ?_ (hF.gain n (ball T x (3*R)) t (fun i => ball T (t i) (3*R/64))
    _ _ hσ ?_ (fun i => center (hb i).1 hσ) ?_ (fun _ _ hy => (mem_filter.mp hy).2)
    (fun i => hg _ (ht i)))
  · linarith [mul_nonneg (weight_pos n).le hR]
  · intro i j hij
    have hn : t i ≠ t j := fun he => hij (e.injective (Subtype.ext he))
    exact le_trans (by linarith : 5 * (3*R/64) ≤ R/4) (hsep _ (ht i) _ (ht j) hn)
  · intro i y hy
    obtain ⟨hyT, hd⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hyT, ?_⟩
    rw [dist_comm x z] at hx
    linarith [(hb i).2, dist_triangle y (t i) z, dist_triangle y z x]

private def covers (T : Finset E) (x : E) (z : E × ℝ) :=
  z.1 ∈ T ∧ dist x z.1 ≤ z.2

private theorem children (hF : Growth F) (T : Finset E) (n : ℕ) (z : E × ℝ) :
    ∃ U : Finset (E × ℝ), U.card ≤ capacity (n+1) ∧
    ∀ x, ∃ w : E × ℝ, x ∈ T → covers T x z →
      w ∈ U ∧ covers T x w ∧ weight n * dist x z.1 + 12 * potential F T x (n+1) w.2 ≤
        12 * potential F T x n z.2 := by
  obtain ⟨a, R⟩ := z
  by_cases hR : 0 ≤ R
  · obtain ⟨S, hS, hc, hsep, hg⟩ := greedy (fun x => F (ball T x (3*R/64))) (R/4)
      (by positivity) (capacity n) (ball T a R)
    refine ⟨insert (a,R) (S.image (fun t => (t,R/4))), ?_, ?_⟩
    · have h := (card_insert_le (a,R) (S.image (fun t => (t,R/4)))).trans
        (Nat.add_le_add_right (card_image_le.trans hc) 1)
      rw [capacity_succ]
      exact h.trans (by nlinarith [two_le_capacity n])
    · intro x
      by_cases hx : x ∈ ball T a R
      · rcases hg x hx with ⟨t, ht, hxt⟩ | ⟨he, hmiss⟩
        · refine ⟨(t,R/4), fun hxT hz =>
            ⟨mem_insert_of_mem (mem_image_of_mem _ ht), ⟨(mem_filter.mp (hS ht)).1, hxt⟩, ?_⟩⟩
          exact (add_le_add (mul_le_mul_of_nonneg_left hz.2 (weight_pos n).le)
            le_rfl).trans (shrink hF hxT n hR)
        · refine ⟨(a,R), fun _ hz => ⟨mem_insert_self _ _, hz, ?_⟩⟩
          exact (add_le_add (mul_le_mul_of_nonneg_left hz.2 (weight_pos n).le)
            le_rfl).trans (stay x n hR (missed hF n hR hz.2 S hS he hsep hmiss))
      · exact ⟨(a,R), fun hxT hz => (hx (mem_filter.mpr ⟨hxT, hz.2⟩)).elim⟩
  · exact ⟨∅, by simp, fun _ => ⟨(a,R), fun _ hz => (hR (dist_nonneg.trans hz.2)).elim⟩⟩

/- Track the centers and radii along the path of each point. A node
has at most capacity (n+1) children, counting the uncovered remainder. -/
private theorem paths (hF : Growth F) {a : E} (ha : a ∈ T) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ T, dist x a ≤ D) :
    ∃ q : ℕ → E → E, (∀ n, ∀ x ∈ T, q n x ∈ T) ∧
      (∀ n, (T.image (q n)).card ≤ capacity (n+1)) ∧
      costLE T q (36 * F T + 3 * D) := by
  choose U hcard hstep using children hF T
  choose nextNode hn using hstep
  let z : ℕ → E → E × ℝ := Nat.rec (fun _ => (a,D))
    (fun n prev x => nextNode n (prev x) x)
  have hz (n : ℕ) (x : E) (hx : x ∈ T) : covers T x (z n x) := by
    induction n with
    | zero => exact ⟨ha, hd x hx⟩
    | succ n ih => exact (hn n _ x hx ih).2.1
  have hsize (n : ℕ) : (T.image (z n)).card ≤ capacity (n+1) := by
    induction n with
    | zero =>
      change (T.image (fun _ => (a,D))).card ≤ _
      rw [image_const ⟨a, ha⟩, card_singleton]
      exact le_trans (by decide : 1 ≤ 2) (two_le_capacity _)
    | succ n ih =>
      have hsub : T.image (z (n+1)) ⊆ (T.image (z n)).biUnion (U n) := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
        exact mem_biUnion.mpr ⟨z n x, mem_image_of_mem _ hx, (hn n _ x hx (hz n x hx)).1⟩
      rw [capacity_succ (n+1)]
      exact (card_le_card hsub).trans
        ((card_biUnion_le_card_mul _ _ _ (fun y _ => hcard n y)).trans (Nat.mul_le_mul_right _ ih))
  refine ⟨fun n x => (z n x).1, fun n x hx => (hz n x hx).1, ?_, ?_⟩
  · intro n
    change (T.image (Prod.fst ∘ z n)).card ≤ capacity (n+1)
    rw [← image_image]
    exact card_image_le.trans (hsize n)
  · intro x hx N
    let P (n : ℕ) := potential F T x n (z n x).2
    have bound (n : ℕ) :
        (∑ i ∈ range n, weight i * dist x (z i x).1) + 12 * P n ≤ 36 * F T + 3 * D := by
      induction n with
      | zero =>
        rw [sum_range_zero, zero_add]
        change 12 * potential F T x 0 D ≤ _
        have h := (potential_bounds hF hx 0 hD).2
        rw [show weight 0 = 1 by simp [weight]] at h
        linarith [(total_bounds hF hx hD).2]
      | succ n ih =>
        have h : weight n * dist x (z n x).1 + 12 * P (n+1) ≤ 12 * P n :=
          (hn n _ x hx (hz n x hx)).2.2
        rw [sum_range_succ]
        linarith
    have hr : 0 ≤ (z N x).2 := dist_nonneg.trans (hz N x hx).2
    have hp : 0 ≤ P N :=
      (add_nonneg (total_bounds hF hx (show 0 ≤ (z N x).2 / 4 by positivity)).1
        (div_nonneg (mul_nonneg (weight_pos N).le hr) (by norm_num))).trans
        (potential_bounds hF hx N hr).1
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 12 * P N)) (bound N)

/-- The deterministic partition theorem. The initial level supplies the
singleton root and shifts the counting bound by one level. -/
theorem partition (hF : Growth F) (hne : T.Nonempty) :
    ∃ π, Admissible T π ∧ costLE T π (72 * F T + 7 * Metric.diam (T : Set E)) := by
  obtain ⟨a, ha⟩ := hne
  let D := Metric.diam (T : Set E)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hd (x : E) (hx : x ∈ T) : dist x a ≤ D :=
    Metric.dist_le_diam_of_mem T.finite_toSet.isBounded hx ha
  obtain ⟨q, hmem, hsize, hc⟩ := paths hF ha hD hd
  let π : ℕ → E → E := fun n => match n with
    | 0 => fun _ => a
    | k+1 => if T.card ≤ capacity (k+1) then id else q k
  have hroot : (T.image (π 0)).card = 1 := by
    change (T.image (fun _ => a)).card = 1
    rw [image_const ⟨a, ha⟩, card_singleton]
  refine ⟨π, ⟨?_, hroot, ?_, ?_⟩, ?_⟩
  · rintro (_ | k) x hx
    · exact ha
    · simp only [π]
      split
      · exact hx
      · exact hmem k x hx
  · rintro (_ | k)
    · rw [hroot]
      exact le_trans (by decide : 1 ≤ 2) (two_le_capacity _)
    · simp only [π]
      split
      · exact card_image_le.trans (by assumption)
      · exact hsize k
  · refine ⟨T.card+1, ?_⟩
    rintro (_ | k) hk x _
    · omega
    · have hl : T.card ≤ capacity (k+1) :=
        le_trans (by omega : T.card ≤ k+1) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
      simp [π, hl]
  · rintro x hx (_ | N)
    · rw [sum_range_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (hF.nonneg _ ⟨a, ha⟩)) (by positivity)
    · have h (i : ℕ) : weight (i+1) * dist x (π (i+1) x) ≤
          2 * (weight i * dist x (q i x)) := by
        simp only [π]
        split
        · simp only [id_eq, dist_self, mul_zero]
          have := weight_pos i
          positivity
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (weight_step i).2 dist_nonneg
      rw [sum_range_succ', show weight 0 = 1 by simp [weight], one_mul]
      have hh := sum_le_sum (s := range N) (fun i _ => h i)
      rw [← mul_sum] at hh
      change (∑ i ∈ range N, weight (i+1) * dist x (π (i+1) x)) + dist x a ≤
        72 * F T + 7 * D
      linarith [hc x hx N, hd x hx]

theorem gamma2_le_of_chain {π : ℕ → E → E} {b : ℝ} (hb : 0 ≤ b)
    (hπ : Admissible T π) (hc : costLE T π b) : gamma2 T ≤ b :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hb, π, hπ, hc⟩

/-- A normalized growth functional controls the subset functional γ₂. -/
theorem gamma2_le_of_growth (hF : Growth F) (hne : T.Nonempty) :
    gamma2 T ≤ 72 * F T + 7 * Metric.diam (T : Set E) := by
  obtain ⟨π, hπ, hc⟩ := partition hF hne
  exact gamma2_le_of_chain
    (add_nonneg (mul_nonneg (by norm_num) (hF.nonneg _ hne))
      (mul_nonneg (by norm_num) Metric.diam_nonneg)) hπ hc

end GenericChaining
