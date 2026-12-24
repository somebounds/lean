import SomeBounds.Decoupling.StoppedGrowth.BlockPrefixes

/-!
# The signed maximum for a centered array

Take the moment in the signs first. The second moment estimate for the
running maximum then needs only the square function of the full array.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

-- Use the equality on sign indices in Canonical.square_poly.
attribute [local instance 1100] SomeBounds.Decoupling.LargeTerms.Rows.Canonical.pairEquality

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)] {d : J → K → I}
  {H : K → (J → I → E) → ℝ} {p : ℝ} {a : Finset K}

def running (d : J → K → I) (a : Finset K) (H : K → (J → I → E) → ℝ)
    (time : J × I → ℕ) (n : ℕ) := record (fun m => row (arrived d a time m) H) n

def peak (ν : J → I → Measure E) (p : ℝ) (d : J → K → I) (a : Finset K)
    (H : K → (J → I → E) → ℝ) (time : J × I → ℕ) (n : ℕ) :=
  ∫ x, running d a H time n x ^ p ∂law ν

omit [Fintype I] [MeasurableSpace E] in
lemma signed_running (d : J → K → I) (a : Finset K) (H : K → (J → I → E) → ℝ)
    (time : J × I → ℕ) (n : ℕ) (e : J × I → Bool) (x : J → I → E) :
    running d a (signed d e H) time n x =
      record (path d a (fun k => H k x) time) n e := by
  unfold running
  induction n with
  | zero => rfl
  | succ n ih => rw [record,record,ih]; rfl

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma running_lp (h : Centered ν d p H) (a : Finset K) (time : J × I → ℕ) (n : ℕ) :
    MemLp (running d a H time n) (ENNReal.ofReal p) (law ν) := by
  induction n with
  | zero => exact MemLp.zero
  | succ n ih =>
    have hr := h.row_lp (arrived d a time n)
    have he : running d a H time (n+1) =
        running d a H time n ⊔ (fun x => ‖row (arrived d a time n) H x‖) := by
      funext x
      rw [running,record]
      rfl
    rw [he]
    exact ih.sup hr.norm

lemma running_int (h : Centered ν d p H) (hp : 1 ≤ p)
    (a : Finset K) (time : J × I → ℕ) (n : ℕ) :
    Integrable (fun x => running d a H time n x ^ p) (law ν) :=
  int_power (fun _ => record_nonneg _ _ _) (zero_le_one.trans hp) (running_lp h a time n)

lemma signs_max (h : Centered ν d p H) (hp : 1 ≤ p) (hu : p ≤ 2)
    (hd : distinct a d) (time : J × I → ℕ) (n : ℕ) :
    (𝔼 e, peak ν p d a (signed d e H) time n) ≤
    (4:ℝ)^(p/2) * squareCost ν p a H := by
  have hp0 := zero_lt_one.trans_le hp
  have hs := squared hp0 h.meas h.lp h.uses
  have hS := int_power (row_nn hs.nn a) (show 0 ≤ p/2 by positivity) (hs.row_lp a)
  have hi (e) := running_int (h.signs e) hp a time n
  unfold peak squareCost
  rw [← expectation hi,← integral_const_mul]
  refine integral_mono (expectation_int hi) (hS.const_mul _) fun x => ?_
  have he := prefix_power d a (fun k => H k x) time hp hu hd n
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sum_nonneg fun k _ => sq_nonneg _)] at he
  simp only [signed_running]
  exact he

end SomeBounds.Decoupling.StoppedBlocks
end
