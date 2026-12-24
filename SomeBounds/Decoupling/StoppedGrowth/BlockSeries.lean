import SomeBounds.Decoupling.StoppedGrowth.BlockStage
import SomeBounds.Decoupling.StoppedGrowth.BlockZero

/-!
# All blocks up to an almost surely finite stopping time

The series of moments of the largest changes of the original statistic
is bounded by the partially decoupled moments at the actual stopping
time. The stopping condition is stated directly on the observations.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → E} {T : Ω → ℕ} {k : ℕ} {f : (Fin k → E) → ℝ}

variable {B : ℕ → ℕ} {L : ℕ}

lemma Source.recur (hx : Source P μ X) (ht : ReachedBy X T) (hs : symmetricSlots f)
    (hf : Kernel μ p f) (hp : 1 ≤ p) (hu : p ≤ 2) (hh : h ≤ k)
    (hL : 0 < L) (hb : StrictMono B) (hi : ∀ j, B (j+1) - B j ≤ L * B j) (j : ℕ) :
    (∫⁻ ω, changeValue B μ p T (partialAt X (stage f h)) j ω ∂P) ≤
    ∑ l : Fin h, costStep L p h l *
      ∫⁻ ω, startValue B μ p T (partialAt X (stage f l.val)) j ω ∂P := by
  rcases Nat.eq_zero_or_pos h with rfl|h₀
  · simp only [no_change _ hp,lintegral_zero]
    exact bot_le
  have he := Nat.add_sub_of_le (hb (Nat.lt_succ_self j)).le
  have hm := hx.one_block ht h₀ hp hu (hf.stage hh) hL (hi j)
  unfold blockValue at hm
  rw [he] at hm
  refine hm.trans_eq (sum_congr rfl fun l _ => ?_)
  apply congrArg (costStep L p h l * ·)
  refine lintegral_congr_ae ?_
  filter_upwards [(hx.sample_law (B j)).quasiMeasurePreserving.ae
    (stage_cost hs hf hp hh l (B j))] with ω hω
  rw [hω]
  rfl

def terminal (P : Measure Ω) (μ : Measure E) (p : ℝ)
    (T : Ω → ℕ) (X : ℕ → Ω → E) (f : (Fin k → E) → ℝ) :=
  ∑ h ∈ range k, ∫⁻ ω, lastValue μ p T (partialAt X (stage f h)) ω ∂P

theorem series_bound (hx : Source P μ X) (ht : ReachedBy X T) (hm : Measurable T)
    (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 ≤ p) (hu : p ≤ 2)
    (hL : 0 < L) (hb : StrictMono B) (hsz : ∀ j, 65536 * B j ≤ B (j+1))
    (hi : ∀ j, B (j+1) - B j ≤ L * B j) :
    (∑' j, ∫⁻ ω, changeValue B μ p T (partialAt X (stage f k)) j ω ∂P) ≤
      iteration L p k * terminal P μ p T X f := by
  refine combine (A := fun h j => ∫⁻ ω, startValue B μ p T (partialAt X (stage f h)) j ω ∂P)
    (B := fun h j => ∫⁻ ω, changeValue B μ p T (partialAt X (stage f h)) j ω ∂P)
    (Z := fun h => ∫⁻ ω, lastValue μ p T (partialAt X (stage f h)) ω ∂P) ?_
    (fun h hh => hx.recur ht hs hf hp hu hh hL hb hi)
  intro h hh
  let : NeZero (k-h) := ⟨(Nat.sub_pos_of_lt hh).ne'⟩
  exact integrated_backward (hx.partial_meas (hf.stage hh.le))
    (hx.partial_kernel (hf.stage hh.le) hp) hm hp hu hb hsz

end SomeBounds.Decoupling.StoppedBlocks
end
