module

public import Mathlib
import all SomeBounds.Discrepancy.MendelsonPartialColoring

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal RealInnerProductSpace
namespace MendelsonPartialColoring

/-! ## Partial assignments for arbitrary lists of increments

One family is quantized in very narrow bins. Each finer family is
quantized in wide bins, with a summable bound on the total cost.
All coordinates have already been divided by the sample square root.
-/

namespace Links
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
def cap (s : ℕ) : ℕ := 2 ^ (2 ^ s : ℕ)
def w (s : ℕ) : ℝ := √((2:ℝ)^s)

lemma w_pos (s : ℕ) : 0 < w s := by unfold w; positivity
lemma w_sq (s : ℕ) : w s ^ 2 = (2:ℝ)^s := sq_sqrt (by positivity)
lemma w_step (s : ℕ) : w (s+1) = w s * √2 := by
  unfold w
  rw [pow_succ, sqrt_mul (by positivity)]
lemma cap_step (s : ℕ) : cap (s+1) = cap s * cap s := by
  unfold cap
  rw [pow_succ 2 s, mul_two, pow_add]
lemma cap_two (s : ℕ) : 2 ≤ cap s :=
  Nat.le_self_pow (by positivity : 2^s ≠ (0:ℕ)) 2
lemma cap_growth (s : ℕ) : 2*cap s ≤ cap (s+1) := by
  rw [cap_step]
  exact Nat.mul_le_mul_right _ (cap_two s)

private lemma cap_lower (s : ℕ) : (2:ℝ)^(s+1) ≤ cap (s+1) := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
    (show s+1 ≤ 2^(s+1) by have := Nat.lt_two_pow_self (n := s+1); omega)

private lemma cap_log (s : ℕ) : log (cap (s+1)) ≤ 2 * (2:ℝ)^s := by
  unfold cap
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (show 0 ≤ (2:ℝ)^s by positivity)]

private lemma wide_le (s : ℕ) :
    8 * √(1 + log ((cap (s+1):ℝ) / 1)) ≤ 16 * w s := by
  rw [div_one]
  have h : 1 ≤ (2:ℝ)^s := one_le_pow₀ (by norm_num)
  have hs : √(1 + log (cap (s+1))) ≤ 2 * w s := by
    refine Real.sqrt_le_iff.mpr ⟨by have := w_pos s; positivity, ?_⟩
    rw [mul_pow, w_sq]
    linarith [cap_log s]
  linarith

variable {n : ℕ}

def rad (I : Finset (Fin n)) (z : Vec n) := √(∑ i ∈ I, (z i)^2)
def signed (I : Finset (Fin n)) (e : Fin n → Bool) (z : Vec n) :=
  ∑ i ∈ I, (if e i then (1:ℝ) else -1) * z i

lemma rad_nn (I : Finset (Fin n)) (z : Vec n) : 0 ≤ rad I z := sqrt_nonneg _
lemma rad_sq (I : Finset (Fin n)) (z : Vec n) :
    rad I z ^ 2 = ∑ i ∈ I, (z i)^2 := sq_sqrt (by positivity)
lemma rad_zero {I : Finset (Fin n)} {z : Vec n} (h : rad I z = 0) (e : Fin n → Bool) :
    signed I e z = 0 := by
  have hz : (∑ i ∈ I, (z i)^2) = 0 := by rw [← rad_sq, h, zero_pow (by decide : 2 ≠ 0)]
  refine sum_eq_zero fun i hi => ?_
  have hzi := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp hz i hi
  rw [sq_eq_zero_iff.mp hzi, mul_zero]

private lemma two_bins (I : Finset (Fin n)) (z : Vec n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b)
    (cost : ∀ X : Cube I → ℝ, Subg X →
      Budget (fun x y => bin a (X x) = bin a (X y)) b) :
    Budget (fun x y => |half I x y z| ≤ a * rad I z) (2*b) := by
  rcases (rad_nn I z).eq_or_lt with hr | hr
  · refine free (fun x y => ?_) (by positivity)
    have he (x : Cube I) : row I x z = 0 := rad_zero hr.symm (extendSign I x)
    rw [half, he, he, sub_zero, zero_div, abs_zero, ← hr, mul_zero]
  have mg := row_subg I z hr (rad_sq I z).ge
  have neg : Subg (fun x => -(row I x z / rad I z)) := by
    intro t
    simpa only [neg_mul, mul_neg, neg_sq] using mg (-t)
  refine (cost _ mg).combine (cost _ neg) (fun x y hp hn => ?_) (by linarith)
  have h := same_bins ha hp hn
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr] at h
  rw [half, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

private lemma fine_cost (I : Finset (Fin n)) (s : ℕ) (T : Finset (Vec n))
    (hT : T.card ≤ cap (s+1)) :
    Budget (fun x y => ∀ z ∈ T, |half I x y z| ≤ 16 * w s * rad I z)
      (6 / (2:ℝ)^(s+1)) := by
  let D : ℝ := cap (s+1)
  have hd : 1 ≤ D := by unfold D; exact_mod_cast (show 1 ≤ cap (s+1) from le_trans (by decide) (cap_two _))
  have hd0 : 0 < D := by linarith
  have hp : 0 < 8 * √(1 + log (D/1)) := by
    rw [div_one]
    have := log_nonneg hd
    positivity
  have h := together T _ (fun z _ => two_bins I z hp
    (by positivity : 0 ≤ 3 * (1 / D)^2) (fun _ mg => wide mg zero_lt_one hd))
  refine h.weaken (fun _ _ h z hz => (h z hz).trans
    (mul_le_mul_of_nonneg_right (wide_le s) (rad_nn I z))) ?_
  calc
    _ ≤ D * (2 * (3 * (1 / D)^2)) :=
      mul_le_mul_of_nonneg_right (by unfold D; exact_mod_cast hT) (by positivity)
    _ = 6 / D := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (cap_lower s)

private lemma geom (N : ℕ) (c : ℝ) :
    ∑ s ∈ range N, c / (2:ℝ)^(s+1) = c - c / 2^N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, pow_succ]; ring

private lemma finite_choice {A : Type*} [Fintype A] {P : A → Prop} {Q : A → ℕ → Prop}
    (h : ∀ N, ∃ a, P a ∧ ∀ s < N, Q a s) : ∃ a, P a ∧ ∀ s, Q a s := by
  by_contra! hf
  have bad : ∀ a, ∃ s, P a → ¬ Q a s := by
    intro a
    by_cases ha : P a
    · obtain ⟨s, hs⟩ := hf a ha
      exact ⟨s,fun _ => hs⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose k hk using bad
  obtain ⟨a,ha,good⟩ := h (univ.sup k + 1)
  exact hk a ha (good (k a) (Nat.lt_succ_of_le (le_sup (f := k) (mem_univ a))))

private lemma coarse_cost (I : Finset (Fin n)) (T : Finset (Vec n))
    (hk : 384 ≤ I.card) (hT : 1048576 * (T.card:ℝ)^2 ≤ I.card) :
    Budget (fun x y => ∀ z ∈ T, |half I x y z| ≤ exp (-√I.card) * rad I z)
      (I.card / 64) := by
  have hk' : 384 ≤ (I.card:ℝ) := by exact_mod_cast hk
  have hs := sq_sqrt (Nat.cast_nonneg (α := ℝ) I.card)
  have hp := sqrt_nonneg (I.card:ℝ)
  have hu : 2 ≤ √(I.card:ℝ) := by nlinarith
  have h := together T _ (fun z _ => two_bins I z (exp_pos (-√I.card))
    (by positivity : 0 ≤ 4*√I.card) (fun _ mg => narrow mg hu))
  refine h.weaken (fun _ _ a => a) ?_
  have ht : 1024 * T.card ≤ √(I.card:ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right ht hp]

/-- One partial assignment controls a small family exponentially well
and all the other families at their respective chaining scales.
The vectors in different families can coincide. -/
theorem partial_links (I : Finset (Fin n)) (T : Finset (Vec n)) (S : ℕ → Finset (Vec n))
    (hk : 384 ≤ I.card) (hT : 1048576 * (T.card:ℝ)^2 ≤ I.card)
    (hS : ∀ s, (S s).card ≤ cap (s+1)) :
    ∃ R ⊆ I, I.card ≤ 4*R.card ∧ 4*R.card ≤ 3*I.card ∧ ∃ e : Fin n → Bool,
      (∀ z ∈ T, |signed (I \ R) e z| ≤ exp (-√I.card) * rad I z) ∧
      ∀ s, ∀ z ∈ S s, |signed (I \ R) e z| ≤ 16 * w s * rad I z := by
  let P (a : Cube I × Cube I) := Balanced I a.1 a.2 ∧
    ∀ z ∈ T, |half I a.1 a.2 z| ≤ exp (-√I.card) * rad I z
  let Q (a : Cube I × Cube I) (s : ℕ) :=
    ∀ z ∈ S s, |half I a.1 a.2 z| ≤ 16 * w s * rad I z
  have fine (N : ℕ) : Budget (fun x y : Cube I => ∀ s < N, Q (x,y) s)
      (∑ s ∈ range N, (6:ℝ)/2^(s+1)) := by
    induction N with
    | zero => exact free (by simp) (by simp)
    | succ N ih =>
      rw [sum_range_succ]
      refine ih.combine (fine_cost I N _ (hS N)) (fun x y h g s hs => ?_) le_rfl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hl | rfl
      · exact h s hl
      · exact g
  have allN (N : ℕ) : ∃ a, P a ∧ ∀ s < N, Q a s := by
    have hsum : I.card / (64:ℝ) + (∑ s ∈ range N, (6:ℝ)/2^(s+1)) ≤ I.card/32 := by
      rw [geom]
      have hk' : 384 ≤ (I.card:ℝ) := by exact_mod_cast hk
      linarith [show 0 ≤ (6:ℝ)/2^N by positivity]
    obtain ⟨x,y,hb,ht,hs⟩ := pair I (by omega)
      ((coarse_cost I T hk hT).combine (fine N)
        (fun _ _ h g => And.intro h g) hsum)
    exact ⟨(x,y),⟨hb,ht⟩,hs⟩
  obtain ⟨⟨x,y⟩,⟨hb,ht⟩,hs⟩ := finite_choice allN
  refine ⟨agree I x y,filter_subset ..,hb.1,hb.2,extendSign I x,?_,?_⟩
  · intro z hz
    have h : |half I x y z| ≤ _ := ht z hz
    rw [half_eq] at h
    exact h
  · intro s z hz
    have h : |half I x y z| ≤ _ := hs s z hz
    rw [half_eq] at h
    exact h

/-! ## Simultaneous bounds for a full assignment -/

private def Loss {Ω : Type*} [Fintype Ω] (P : Ω → Prop) (b : ℝ) :=
  ∃ u : Ω → ℝ, (∀ x, 0 ≤ u x) ∧ (∀ x, ¬ P x → 1 ≤ u x) ∧
    ∑ x, u x ≤ Fintype.card Ω * b

private lemma union_cost {Ω A : Type*} [Fintype Ω] (T : Finset A)
    (P : A → Ω → Prop) (b : A → ℝ) (h : ∀ a, Loss (P a) (b a)) :
    Loss (fun x => ∀ a ∈ T, P a x) (∑ a ∈ T, b a) := by
  unfold Loss at h
  choose u hu hv hw using h
  refine ⟨fun x => ∑ a ∈ T, u a x,fun x => sum_nonneg fun a _ => hu a x,?_,?_⟩
  · intro x hx
    push Not at hx
    obtain ⟨a,ha,hx⟩ := hx
    exact (hv a x hx).trans (single_le_sum (f := fun a => u a x)
      (fun a _ => hu a x) ha)
  · rw [sum_comm, mul_sum]
    exact sum_le_sum fun a _ => hw a

private lemma loss_mono {Ω : Type*} [Fintype Ω] {P : Ω → Prop} {b c : ℝ}
    (h : Loss P b) (hle : b ≤ c) : Loss P c := by
  obtain ⟨u,hu,hv,hw⟩ := h
  exact ⟨u,hu,hv,hw.trans (mul_le_mul_of_nonneg_left hle (by positivity))⟩

private lemma two_tails {Ω : Type*} [Fintype Ω] {X : Ω → ℝ} (mg : Subg X) (s : ℕ) :
    Loss (fun x => |X x| ≤ 16*w s) ((1/4) / (cap (s+1):ℝ)^2) := by
  let a := 16*w s
  let D : ℝ := cap (s+1)
  have ha : 0 < a := mul_pos (by norm_num) (w_pos s)
  have hd : 0 < D := by unfold D; exact_mod_cast (show 0 < cap (s+1) by have := cap_two (s+1); omega)
  let u (t y : ℝ) := exp (t*y - a^2)
  have cost (t : ℝ) (ht : t^2 = a^2) :
      ∑ x, u t (X x) ≤ Fintype.card Ω * ((1/8) / D^2) := by
    have h : exp (a^2/2-a^2) ≤ (1/8)/D^2 := by
      rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
        log_div (by norm_num) (by positivity), log_div (by norm_num) (by norm_num), log_one, log_pow]
      have hl : log D ≤ 2*(2:ℝ)^s := cap_log s
      have hw : a^2 = 256*(2:ℝ)^s := by unfold a; rw [mul_pow, w_sq]; ring
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
        one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s)]
    unfold u
    simp_rw [exp_sub]
    rw [← sum_div]
    apply le_trans (div_le_div_of_nonneg_right (mg t) (exp_pos _).le)
    rw [ht, mul_div_assoc, ← exp_sub]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine ⟨fun x => u a (X x) + u (-a) (X x),fun x => add_nonneg (exp_pos _).le (exp_pos _).le,?_,?_⟩
  · intro x hx
    change ¬ |X x| ≤ a at hx
    rcases lt_abs.mp (lt_of_not_ge hx) with h | h
    · exact le_add_of_le_of_nonneg (Real.one_le_exp (by nlinarith)) (exp_pos _).le
    · exact le_add_of_nonneg_of_le (exp_pos _).le (Real.one_le_exp (by nlinarith))
  · rw [sum_add_distrib]
    refine (add_le_add (cost a rfl) (cost (-a) (neg_sq _))).trans ?_
    change _ ≤ Fintype.card Ω * ((1/4) / D^2)
    exact le_of_eq (by ring)

private lemma coin_loss (I : Finset (Fin n)) (s : ℕ) (z : Vec n) :
    Loss (fun x => |row I x z| ≤ 16*w s*rad I z) ((1/4) / (cap (s+1):ℝ)^2) := by
  rcases (rad_nn I z).eq_or_lt with hr | hr
  · refine ⟨fun _ => 0,fun _ => le_rfl,fun x hx => (hx ?_).elim,by simp; positivity⟩
    have he : row I x z = 0 := rad_zero hr.symm (extendSign I x)
    dsimp only
    rw [he, abs_zero, ← hr, mul_zero]
  obtain ⟨u,hu,hv,hw⟩ := two_tails (row_subg I z hr (rad_sq I z).ge) s
  refine ⟨u,hu,fun x hx => hv x ?_,hw⟩
  dsimp only
  rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr]

private lemma level_loss (I : Finset (Fin n)) (s : ℕ) (T : Finset (Vec n))
    (ht : T.card ≤ cap (s+1)) :
    Loss (fun x => ∀ z ∈ T, |row I x z| ≤ 16*w s*rad I z) ((1/4) / (2:ℝ)^(s+1)) := by
  apply loss_mono (union_cost T _ _ (fun z => coin_loss I s z))
  rw [sum_const, nsmul_eq_mul]
  have hd := cap_lower s
  have hp : 0 < (cap (s+1):ℝ) := lt_of_lt_of_le (by positivity) hd
  calc
    _ ≤ (cap (s+1):ℝ) * ((1/4) / (cap (s+1):ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    _ = (1/4) / (cap (s+1):ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hd

/-- There is a realization of the independent signs controlling every
level, including the first one, at the usual chaining scale. -/
theorem coin_links (I : Finset (Fin n)) (S : ℕ → Finset (Vec n))
    (hS : ∀ s, (S s).card ≤ cap (s+1)) :
    ∃ e : Fin n → Bool, ∀ s, ∀ z ∈ S s, |signed I e z| ≤ 16 * w s * rad I z := by
  let Q (x : Cube I) (s : ℕ) := ∀ z ∈ S s, |row I x z| ≤ 16 * w s * rad I z
  have allN (N : ℕ) : ∃ x, True ∧ ∀ s < N, Q x s := by
    obtain ⟨u,_,hv,hw⟩ := union_cost (range N) _ _ (fun s => level_loss I s (S s) (hS s))
    rw [geom] at hw
    have pos : 0 < (Fintype.card (Cube I):ℝ) := by positivity
    by_contra! hf
    have lo : ∑ x : Cube I, (1:ℝ) ≤ ∑ x, u x := by
      refine sum_le_sum fun x _ => hv x ?_
      intro g
      have bad : ¬ ∀ s < N, Q x s := fun q => by
        have h := hf x
        simp only [true_implies] at h
        exact (by push Not; exact h : ¬ ∀ s < N, Q x s) q
      exact bad fun s hs => g s (mem_range.mpr hs)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at lo
    have lt : (1:ℝ)/4 - (1/4)/2^N < 1 := by linarith [show 0 ≤ (1/4:ℝ)/2^N by positivity]
    exact (mul_lt_mul_of_pos_left lt pos).not_ge (by rw [mul_one]; exact lo.trans hw)
  obtain ⟨x,_,hx⟩ := finite_choice allN
  exact ⟨extendSign I x,hx⟩

end Links
end MendelsonPartialColoring
