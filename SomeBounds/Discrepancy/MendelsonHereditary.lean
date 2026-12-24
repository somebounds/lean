import SomeBounds.Discrepancy.MendelsonGamma

/-!
# Countable classes with vanishing population tails

Mendelson, arXiv:1104.1508v1, Theorem A and Corollary 5.2. We use the
vanishing γ₂ tail hypothesis directly. This argument does not identify
it with continuity of a Gaussian process and makes no assertion about
an uncountable family of sample paths. Fix the start before increasing the
sample size. The radius contribution then vanishes after division by √k.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open MendelsonPartialColoring.Links GenericChaining
open scoped Classical ENNReal

namespace SomeBounds.Discrepancy.Mendelson

variable {A G E Ω : Type*} [PseudoMetricSpace G] {g : A → G}
  {f : A → E → ℝ} {r : A → ℝ} {L R : ℝ}

lemma rate_le_sqrt {k n : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) : rate k n ≤ √(k : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := hn'.trans_le (by exact_mod_cast hk)
  apply sqrt_le_sqrt
  have hl := log_le_sub_one_of_pos (div_pos hk' hn')
  have ht := mul_le_mul_of_nonneg_left hl hn'.le
  rw [mul_sub, ← mul_div_assoc, mul_comm (n : ℝ) (k : ℝ), mul_div_cancel_right₀ _ hn'.ne'] at ht
  linarith

lemma coarse_small (s : ℕ) (D R : ℝ) :
    Tendsto (fun k : ℕ => coarse k s D R / √(k : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun k : ℕ => log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun k : ℕ => √((1 + log (k : ℝ)) / k)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero, sqrt_zero] using (h1.add h2).sqrt
  have hh' := hh.const_mul (D * (w s * R) * (16384 * (cap s : ℝ) + 96))
  rw [mul_zero] at hh'
  refine hh'.congr' (Eventually.of_forall fun k => ?_)
  rw [sqrt_div (by have := log_natCast_nonneg k; positivity)]
  unfold coarse
  ring

variable [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℕ → Ω → E}

/-- Hereditary discrepancy of the first k sample columns, with raw signs on
the left and ε√k on the right. The exceptional probability is outer probability. -/
theorem countable_hereditary [Countable A] (h : ClassBound Q f g L r)
    (hR : 0 ≤ R) (hr : ∀ a, r a ≤ R)
    (hind : iIndepFun X P) (hx : ∀ i, MeasurePreserving (X i) P Q)
    (hfin : ∀ s, (costs g s).Nonempty) (hγ : Tendsto (gamma g) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun k : ℕ => P.real
      {ω | ¬ ∀ I : Finset (Fin k), Signs (rows f (fun i : Fin k => X i.val ω)) I
        (ε * √(k : ℝ))}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hδ)).exists
  let D := 72 * (1 + √t)
  have hD : 0 ≤ D := by unfold D; positivity
  have hL := h.nonneg
  have hf : Tendsto (fun s => 16 * (D * (3 * L * gamma g s))) atTop (𝓝 0) := by
    simpa using ((hγ.const_mul (3 * L)).const_mul D).const_mul 16
  obtain ⟨s, hs⟩ := (hf.eventually_lt_const (show (0 : ℝ) < ε/2 by positivity)).exists
  filter_upwards [eventually_gt_atTop 0,
    (coarse_small s D R).eventually_lt_const (show (0 : ℝ) < ε/2 by positivity)] with k hk hc
  have hk' : 0 < √(k : ℝ) := by positivity
  have hc' := (div_lt_iff₀ hk').mp hc
  have hi : iIndepFun (fun i : Fin k => X i.val) P := hind.precomp Fin.val_injective
  have hb := countable_gamma h hR hr hi (fun i => hx i.val) hfin ht
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans_lt (hb.trans_lt hsmall)
  intro ω hbad hgood
  apply hbad
  intro I
  rcases Nat.eq_zero_or_pos I.card with he | he
  · rw [card_eq_zero.mp he]
    exact ⟨fun _ => true, fun a => by simp [signed]; positivity⟩
  refine (hgood s I he).mono ?_
  have hI : I.card ≤ k := by simpa using card_le_univ I
  have hx' := mul_le_mul_of_nonneg_left (rate_le_sqrt he hI)
    (by have := gamma_nn g s; positivity : 0 ≤ 16 * (D * (3 * L * gamma g s)))
  change bound k I.card s D R L (gamma g s) ≤ _
  unfold bound
  linarith only [hc', hx', mul_le_mul_of_nonneg_right hs.le hk'.le]

/-- Realize the population pseudometric by the L² equivalence classes. -/
def population (Q : Measure E) (f : A → E → ℝ) (hf : ∀ a, MemLp (f a) 2 Q) (a : A) :
    Lp ℝ 2 Q := (hf a).toLp (f a)

/-- Definition 2.4 in exponential-square form. The zero-scale clause means
almost sure equality, including for distinct indices at distance zero. -/
def SubgaussianClass (Q : Measure E) (f : A → E → ℝ) (hf : ∀ a, MemLp (f a) 2 Q)
    (L : ℝ) : Prop :=
  ClassBound Q f (population Q f hf) L (fun a => L * ‖population Q f hf a‖)

/-- The finite level-zero cost already bounds the radius of the class. -/
private lemma radius_of_cost {V : Type*} [SeminormedAddCommGroup V] {g : A → V}
    (hc : (costs g 0).Nonempty) (hL : 0 ≤ L) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a, L * ‖g a‖ ≤ R := by
  obtain ⟨b, c, hb⟩ := hc
  obtain ⟨a₀, ha₀⟩ := card_eq_one.mp c.root
  refine ⟨L * (b + ‖g a₀‖), mul_nonneg hL (add_nonneg hb.1 (norm_nonneg _)), fun a => ?_⟩
  have hm : c.p 0 a = a₀ := by simpa [ha₀] using c.mem 0 a
  have hd : dist (g a) (g a₀) ≤ b := by simpa [w, hm] using hb.2 a 1
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add (g a) (g a₀)).trans
    (add_le_add_left (by simpa [dist_eq_norm] using hd) _)) hL

/-- The countable, vanishing-γ₂ version of Theorem A, with the uncentered
L² metric and no separate envelope or radius hypothesis. -/
theorem population_hereditary [Countable A] {hf : ∀ a, MemLp (f a) 2 Q}
    (h : SubgaussianClass Q f hf L) (hind : iIndepFun X P)
    (hx : ∀ i, MeasurePreserving (X i) P Q)
    (hfin : (costs (population Q f hf) 0).Nonempty)
    (hγ : Tendsto (gamma (population Q f hf)) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun k : ℕ => P.real
      {ω | ¬ ∀ I : Finset (Fin k), ∃ e : Fin k → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1 : ℝ) else -1) * f a (X i.val ω)| ≤ ε * √(k : ℝ)})
        atTop (𝓝 0) := by
  unfold SubgaussianClass at h
  obtain ⟨R, hR, hr⟩ := radius_of_cost hfin (L := L) h.nonneg
  exact countable_hereditary h hR hr hind hx (tail_nonempty hfin) hγ

end SomeBounds.Discrepancy.Mendelson
