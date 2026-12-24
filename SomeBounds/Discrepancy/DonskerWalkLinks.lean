module

public import SomeBounds.Discrepancy.BalancedSigns
public import SomeBounds.Discrepancy.DonskerLinks
import all SomeBounds.Discrepancy.DonskerLinks

/-!
# Chaining with the balanced law
For a finite set of constraints charge the probability of a failed
constraint to its exponential bound. A finite set of signs suffices
to pass from arbitrary finite truncations to all levels.
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace MendelsonPartialColoring.Links

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}

/-- The total probability on which the property fails is at most b. -/
private def Risk (μ : Ω → ℝ) (P : Ω → Prop) (b : ℝ) :=
  ∃ u : Ω → ℝ, (∀ x, 0 ≤ u x) ∧ (∀ x, ¬ P x → μ x ≤ u x) ∧ (∑ x, u x) ≤ b

private lemma union_risk {A : Type*} (T : Finset A)
    (P : A → Ω → Prop) (b : A → ℝ) (h : ∀ a, Risk μ (P a) (b a)) :
    Risk μ (fun x => ∀ a ∈ T, P a x) (∑ a ∈ T, b a) := by
  unfold Risk at h
  choose u hu hv hw using h
  refine ⟨fun x => ∑ a ∈ T, u a x,fun x => sum_nonneg fun a _ => hu a x,?_,?_⟩
  · intro x hx
    push Not at hx
    obtain ⟨a,ha,hx⟩ := hx
    exact (hv a x hx).trans (single_le_sum (f := fun a => u a x)
      (fun a _ => hu a x) ha)
  · rw [sum_comm]
    exact sum_le_sum fun a _ => hw a

private lemma risk_tails {X : Ω → ℝ} (hm : ∀ x, 0 ≤ μ x)
    (mg : ∀ t : ℝ, (∑ x, μ x * exp (t * X x)) ≤ exp (3/2 * t^2)) (s : ℕ) :
    Risk μ (fun x => |X x| ≤ 16*w s) ((1/4) / (cap (s+1):ℝ)^2) := by
  let a := 4*w s
  let D : ℝ := cap (s+1)
  have ha : 0 < a := mul_pos (by norm_num) (w_pos s)
  have hd : 0 < D := by unfold D; exact_mod_cast (show 0 < cap (s+1) by have := cap_two (s+1); omega)
  let u (t : ℝ) (x : Ω) := μ x * exp (t*X x - 4*a^2)
  have hu (t x) : 0 ≤ u t x := mul_nonneg (hm x) (exp_pos _).le
  have cost (t : ℝ) (ht : t^2 = a^2) : ∑ x, u t x ≤ (1/8) / D^2 := by
    have h : exp (3/2*a^2-4*a^2) ≤ (1/8)/D^2 := by
      rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
        log_div (by norm_num) (by positivity), log_div (by norm_num) (by norm_num), log_one, log_pow]
      have hl : log D ≤ 2*(2:ℝ)^s := cap_log s
      have hw : a^2 = 16*(2:ℝ)^s := by unfold a; rw [mul_pow, w_sq]; ring
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
        one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s)]
    unfold u
    simp_rw [exp_sub,← mul_div_assoc]
    rw [← sum_div]
    apply le_trans (div_le_div_of_nonneg_right (mg t) (exp_pos _).le)
    rw [ht,← exp_sub]
    exact h
  refine ⟨fun x => u a x + u (-a) x,fun x => add_nonneg (hu _ x) (hu _ x),?_,?_⟩
  · intro x hx
    have h : 4*a < |X x| := by unfold a; linarith [lt_of_not_ge hx]
    rcases lt_abs.mp h with h | h
    · exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (hm x)
        (Real.one_le_exp (by nlinarith))) (hu _ _)
    · exact le_add_of_nonneg_of_le (hu _ _) (le_mul_of_one_le_right (hm x)
        (Real.one_le_exp (by nlinarith)))
  · rw [sum_add_distrib]
    exact (add_le_add (cost a rfl) (cost (-a) (neg_sq _))).trans (le_of_eq (by unfold D; ring))

variable {n : ℕ} {I : Finset (Fin n)} {m : (Fin n → Bool) → ℝ}

private def SubGaussian (I : Finset (Fin n)) (m : (Fin n → Bool) → ℝ) : Prop :=
  ∀ t : Fin n → ℝ, (∑ e, m e * exp (∑ i ∈ I, (if e i then (1:ℝ) else -1) * t i)) ≤
    exp (3/2 * ∑ i ∈ I, (t i)^2)

private lemma risk_row (hm : ∀ e, 0 ≤ m e) (h : SubGaussian I m) (s : ℕ) (z : Vec n) :
    Risk m (fun e => |signed I e z| ≤ 16*w s*rad I z) ((1/4) / (cap (s+1):ℝ)^2) := by
  rcases (rad_nn I z).eq_or_lt with hr | hr
  · refine ⟨fun _ => 0,fun _ => le_rfl,fun x hx => (hx ?_).elim,by simp; positivity⟩
    dsimp only
    rw [rad_zero hr.symm,abs_zero,← hr,mul_zero]
  let X (e : Fin n → Bool) := signed I e z / rad I z
  have mg (t : ℝ) : (∑ e, m e * exp (t*X e)) ≤ exp (3/2*t^2) := by
    have eq (e) : t * X e =
        ∑ i ∈ I, (if e i then (1:ℝ) else -1) * (t/rad I z * z i) := by
      unfold X signed
      rw [← mul_div_assoc,← div_mul_eq_mul_div,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp_rw [eq]
    refine (h (fun i => t/rad I z * z i)).trans ?_
    simp_rw [mul_pow]
    rw [← mul_sum,← rad_sq,← mul_pow,div_mul_cancel₀ _ hr.ne']
  obtain ⟨u,hu,hv,hw⟩ := risk_tails hm mg s
  refine ⟨u,hu,fun e he => hv e ?_,hw⟩
  dsimp only [X]
  rwa [abs_div,abs_of_pos hr,div_le_iff₀ hr]

private lemma risk_level (hm : ∀ e, 0 ≤ m e) (h : SubGaussian I m)
    (s : ℕ) (T : Finset (Vec n)) (ht : T.card ≤ cap (s+1)) :
    Risk m (fun e => ∀ z ∈ T, |signed I e z| ≤ 16*w s*rad I z) ((1/4) / (2:ℝ)^(s+1)) := by
  obtain ⟨u,hu,hv,hw⟩ := union_risk T _ _ (fun z => risk_row hm h s z)
  refine ⟨u,hu,hv,hw.trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  have hd := cap_lower s
  have hp : 0 < (cap (s+1):ℝ) := lt_of_lt_of_le (by positivity) hd
  calc
    _ ≤ (cap (s+1):ℝ) * ((1/4) / (cap (s+1):ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    _ = (1/4) / (cap (s+1):ℝ)^2 * cap (s+1) := mul_comm _ _
    _ = (1/4) / (cap (s+1):ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hd

theorem balanced_links (I : Finset (Fin n)) (u : Bool → Vec n)
    (hu : ∀ k i, |u k i| ≤ 1) (S : ℕ → Finset (Vec n))
    (hS : ∀ s, (S s).card ≤ cap (s+1)) :
    ∃ e, (∀ k, |signed I e (u k)| ≤ 4) ∧
      ∀ s, ∀ z ∈ S s, |signed I e z| ≤ 16 * w s * rad I z := by
  obtain ⟨m,hm,h1,hb,ht⟩ := GramSchmidtWalk.TwoRows.tail_coloring I
    (fun k i => u k i) (fun k i _ => hu k i)
  have mg : SubGaussian I m := by
    intro t
    convert! ht t using 2
    exact congrArg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)
  have hmass : ∑ e, m e = 1 := by
    convert! h1 using 2
    exact congrArg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)
  let Q (e : Fin n → Bool) (s : ℕ) :=
    ∀ z ∈ S s, |signed I e z| ≤ 16 * w s * rad I z
  have allN (N : ℕ) : ∃ e, m e ≠ 0 ∧ ∀ s < N, Q e s := by
    obtain ⟨v,hv,hbad,htot⟩ :=
      union_risk (range N) _ _ (fun s => risk_level hm mg s (S s) (hS s))
    rw [geom] at htot
    by_contra hf
    have hlo : ∑ e, m e ≤ ∑ e, v e := by
      refine sum_le_sum fun e _ => ?_
      by_cases he : m e = 0
      · rw [he];exact hv e
      exact hbad e (fun g => hf ⟨e,he,fun s hs => g s (mem_range.mpr hs)⟩)
    linarith [show 0 ≤ (1/4:ℝ)/2^N by positivity]
  obtain ⟨e,he,hg⟩ := finite_choice allN
  exact ⟨e,hb e he,hg⟩

end MendelsonPartialColoring.Links
