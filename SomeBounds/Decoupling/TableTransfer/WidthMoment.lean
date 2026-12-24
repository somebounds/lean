import SomeBounds.Decoupling.TableTransfer.WidthIterate

/-!
# The summed scalar moment and both partition tails from one row
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D C : Type*} [Fintype D] [Fintype C] {n : ℕ}
  (P : Marginals D (Fin n) C) (h : ArraySpace D (Fin n) C ℝ)
  {ds : List D} {p R : ℝ}

def factor (D : Type*) [Fintype D] (R : ℝ) := base D R ^ Fintype.card D

lemma factor_ge (D : Type*) [Fintype D] (hr : 1 ≤ R) : 1 ≤ factor D R :=
  one_le_pow₀ (base_ge D hr)

theorem finite (z : D → Fin n × C) (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h)
    (hw : Width P p R) (hn : ds.Nodup) (hs : ∀ j, j ∈ ds) :
    BanachMoments.average (ds.map P.row) (fun g : ArraySpace D (Fin n) C ℝ => ‖g z‖ ^ p) h ≤
      factor D R ^ p * budget P h p := by
  have he := iterate P h z (I := ∅) (F := ∅) hp hr hw hc
    (fun d => oneRow_of_empirical _ (empirical _ (P.pos d) (P.total d) hp)) hn
    (by simp) (by simp [hs])
  simp only [initial,length_full hn hs] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (budget_nn P h hp))
  have hb : 0 ≤ base D R := zero_le_one.trans (base_ge D hr)
  rw [factor,← Real.rpow_natCast_mul hb,mul_comm (Fintype.card D : ℝ) p,Real.rpow_mul_natCast hb]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (step_nn D p hr)) (step_le D hp hr) _

variable [NeZero n] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
  (ν : D → Fin n → Measure C) [∀ j i, IsProbabilityMeasure (ν j i)]

theorem summed (hr : 1 ≤ R) (hc : Canonical P h)
    (hw : ∀ p, 2 ≤ p → Width P p R) (hm : ∀ j i a, P.mass j i a = (ν j i).real {a}) :
    Summed P h (rows ν) (statistic h) (factor D R) := by
  intro p hp
  let z := fun _ : D => ((0 : Fin n),Classical.choice (inferInstance : Nonempty C))
  have hn := (univ : Finset D).nodup_toList
  have hs : ∀ j, j ∈ (univ : Finset D).toList := by simp
  obtain ⟨hi,he⟩ := table_law P h z ν hm hn hs p
  exact ⟨hi,he.trans_le (finite P h z hp hr hc (hw p hp) hn hs)⟩

variable [Nonempty D] {t r : ℝ}

theorem at_order (hr : 1 ≤ R) (hc : Canonical P h)
    (hw : ∀ p, 2 ≤ p → Width P p R) (hm : ∀ j i a, P.mass j i a = (ν j i).real {a})
    (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier D (factor D R) * scale P h p) <
      ‖statistic h X‖} ≤ Real.exp (-p) :=
  bounded_at_order P h (zero_le_one.trans (factor_ge D hr))
    (summed P h ν hr hc hw hm) hp

theorem tail (hr : 1 ≤ R) (hc : Canonical P h)
    (hw : ∀ p, 2 ≤ p → Width P p R) (hm : ∀ j i a, P.mass j i a = (ν j i).real {a})
    (ht : 0 < t) (hr₀ : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), A P h i = 0 ∨
      r ≤ (t / A P h i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖statistic h X‖} ≤
      Real.exp (2 - r / (cost (multiplier D (factor D R)) (terms (univ : Finset D)))^2) :=
  bounded_tail P h (factor_ge D hr) (summed P h ν hr hc hw hm) ht hr₀ hmin

end SomeBounds.Decoupling.RowWidth
end
