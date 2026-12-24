import SomeBounds.Decoupling.Adjacent.NearSides

/-!
# Control from the next sample size
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

theorem initial_fraction (w : (Fin m ↪ I) → ℝ) (hm : 2 ≤ m) (hb : m ≤ b) (hk : b ≤ k)
    (hn : 2*k ≤ Fintype.card I + 1) (hx : Fintype.card I ≤ 2*b+1) {t : ℝ} (ht : 0 < t) :
    let f := fun A => ordinary A w
    upper b t f ≤ 1-fraction m + largeAbs k t f := by
  intro f
  have hj : b ≤ Fintype.card I := by omega
  by_cases he : fraction m ≤ largeAbs k t f
  · exact (freq_le hj (fun A => t ≤ f A)).trans (by linarith)
  have h₁ : avg k f < t := by
    by_contra! h'
    apply he
    exact (closed_sides w hm (hb.trans hk) hn (by omega)).1.trans
      (freq_mono fun A _ ha => (h'.trans ha).trans (le_abs_self _))
  have h₂ := mean_small (ordinary_consistent w) hb hk (by omega) ht h₁
  have hz : fraction m ≤ freq b (fun A => ¬ t ≤ f A) :=
    (closed_sides w hm hb (by omega) hx).2.trans
      (freq_mono fun A _ ha => (ha.trans_lt h₂).not_ge)
  rw [freq_neg _ hj] at hz
  exact le_add_of_le_of_nonneg (by unfold upper; linarith)
    (freq_nn _ _)

theorem control_next (hm : 2 ≤ m) (hb : m ≤ b) (q : ℝ) :
    Controls (2*b+1) m b (b+1) q (1-fraction m+q) := by
  refine ⟨1,1-fraction m,1,by norm_num,by norm_num,by linarith,?_⟩
  intro w s h
  rw [one_mul,one_mul]
  exact initial_fraction w hm hb (Nat.le_succ b)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]) h

universe u v w
variable {D : Fin m → Type u} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    {S : Type v} {H : Type w} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → ℝ)
    {t q : ℝ}

omit [IsProbabilityMeasure ν] in
lemma empty_sides (hb : b < m) (ht : 0 < t) {β : ℝ} (hβ : 0 ≤ β) :
    Sides ν h b t β := by
  let : IsEmpty (Fin m ↪ Fin b) := ⟨fun i => hb.not_ge (by
    simpa using Fintype.card_le_of_injective i i.injective)⟩
  intro l
  simp [sumOn,show ¬ t < 0 by linarith,show ¬ (0:ℝ) < -t by linarith,hβ]

theorem sides_next (hm : 2 ≤ m) (ht : 0 < t) (hg : ∀ l, Measurable (h l))
    (hq : prob ν h t (b+1) ≤ q) : Sides ν h b t (1-fraction m+q) := by
  rcases le_or_gt m b with hb|hb
  · exact both ν hg ht (by omega : b ≤ 2*b+1) (by omega) (control_next hm hb q) hq
  exact empty_sides ν h hb ht (by linarith [fraction_le m,(prob_nn ν h t (b+1)).trans hq])

omit [∀ j, Nonempty (D j)] in
theorem next_and_choices (hm : 2 ≤ m) (ht : 0 < t)
    (hg : ∀ l, Measurable (h l)) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x) :
    (fraction m - prob ν h t (b+1)) * rect ν h t D ≤
      ∑ a ∈ rest m, prob ν h t (size D b a) := by
  rcases le_total (prob ν h t (b+1)) (fraction m) with he|he
  · have hβ : 1-fraction m+prob ν h t (b+1) ≤ 1 := by linarith
    have hc := sides_next (b := b) ν h hm ht hg le_rfl
    have hd := directional (D := D) ν h (by omega) ht hs hβ (sides_balls ν h hc)
    rw [show 1-(1-fraction m+prob ν h t (b+1)) = fraction m-prob ν h t (b+1) by ring] at hd
    exact hd
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (rect_nn ν h t)).trans
    (sum_nonneg fun _ _ => prob_nn ν h t _)

end SomeBounds.Decoupling.Adjacent
end
