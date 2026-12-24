import SomeBounds.Decoupling.ScalarTangent.TerminalLoss

/-!
# A scalar comparison for any decoupled tangent sequence

The assumptions are stated on the one-step laws and the finite
rectangles for the companion. Equating the two joint companion laws
lets us do the proof on the uniform extension.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval Real
open scoped ENNReal
namespace SomeBounds.Decoupling.Travel
open Tangent Tangent.Pair TangentGrowth Products SmallTail

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D Y : ℕ → Ω → ℝ}
  {κ : ℕ → Set ℝ → Ω → ℝ≥0∞} {Φ : ℝ → ℝ} {q : ℝ}

def price (q : ℝ) := (2:ℝ)^q * (4 * bound q * (2:ℝ)^q + 1)

lemma combine {u v w z : ℝ≥0∞}
    (h1 : u ≤ ENNReal.ofReal ((2:ℝ)^q) * (v + z))
    (h2 : v ≤ ENNReal.ofReal (bound q) * (2 * w))
    (h3 : w ≤ ENNReal.ofReal ((2:ℝ)^q) * (z + z)) :
    u ≤ ENNReal.ofReal (price q) * z := by
  have hb : 0 ≤ bound q := by unfold bound; positivity
  refine h1.trans (le_trans (mul_le_mul_right (add_le_add_left (h2.trans
    (mul_le_mul_right (mul_le_mul_right h3 _) _)) _) _) ?_)
  rw [price,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

theorem comparison (r : Rectangles P ℱ D Y κ) (n : ℕ) (hq : 0 ≤ q)
    (hc : Measurable Φ) (hm : MonotoneOn Φ (Ici 0)) (hz : Φ 0 = 0)
    (hg : ∀ u, 0 ≤ u → Φ (2*u) ≤ (2:ℝ)^q * Φ u)
    (hg' : ∀ u, 0 ≤ u → Φ (11*u) ≤ (11:ℝ)^q * Φ u) :
    cost P Φ (last D n) ≤ ENNReal.ofReal (price q) * cost P Φ (last Y n) := by
  obtain ⟨F,ψ,h,hψ,he,hnew⟩ := symmetrize r.md P
  have hy := symmetric_draw h hψ
  have h1 := original_split h r.md hc hm hg n
  have h2 := maximal hnew he.meas hy n hq hm hz hg'
  have h3 := terminal hnew hy n hc hz hm
  have h4 := copied_split h hψ hc hm hg n
  have hd (i) := (he.meas i).mono ((enlarged ℱ).le _) le_rfl
  rw [pull_cost measurePreserving_fst (peak_meas hd n) hc] at h2
  rw [tangent_cost r h hc n]
  exact combine h1 (h2.trans (mul_le_mul_right h3 _)) h4

lemma price_le (hq : 0 ≤ q) :
    price q ≤ 33 * (44:ℝ)^q * exp (3*max 1 q) := by
  let a := (2:ℝ)^q
  let b := (11:ℝ)^q
  let c := exp (3*max 1 q)
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num) hq
  have hb : 1 ≤ b := Real.one_le_rpow (by norm_num) hq
  have h1 : 0 ≤ 3*max 1 q := mul_nonneg (by norm_num) (hq.trans (le_max_right _ _))
  have hc : 1 ≤ c := Real.one_le_exp_iff.mpr h1
  have he : (44:ℝ)^q = a * a * b := by
    rw [show (44:ℝ) = 2*2*11 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),
      Real.mul_rpow (by norm_num) (by norm_num)]
  rw [he]
  change a * (4 * (2*(2+2*c)*b) * a + 1) ≤ 33 * (a*a*b) * c
  have hab := one_le_mul_of_one_le_of_one_le ha hb
  have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ a*a*b by positivity)
  have hr := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hab hc)
    (show 0 ≤ a by positivity)
  linarith only [hp,hr]

theorem controlled (r : Rectangles P ℱ D Y κ) (n : ℕ) (hq : 0 ≤ q)
    (hm : MonotoneOn Φ (Ici 0)) (hz : Φ 0 = 0)
    (hg : ∀ c ≥ (2:ℝ), ∀ u, 0 ≤ u → Φ (c*u) ≤ c^q * Φ u) :
    cost P Φ (last D n) ≤
      ENNReal.ofReal (33 * (44:ℝ)^q * exp (3*max 1 q)) * cost P Φ (last Y n) := by
  let Ψ (x : ℝ) := Φ (max x 0)
  have mm : Monotone Ψ := fun x y h =>
    hm (mem_Ici.mpr (le_max_right x 0)) (mem_Ici.mpr (le_max_right y 0)) (max_le_max h le_rfl)
  have zz : Ψ 0 = 0 := by simp [Ψ,hz]
  have gg (c : ℝ) (hc : 2 ≤ c) (u : ℝ) (hu : 0 ≤ u) : Ψ (c*u) ≤ c^q * Ψ u := by
    simpa only [Ψ,max_eq_left hu,max_eq_left (mul_nonneg (show 0 ≤ c by linarith) hu)]
      using hg c hc u hu
  have eq (X : ℕ → Ω → ℝ) : cost P Ψ (last X n) = cost P Φ (last X n) := by
    have hn (x : ℝ) : max |x| 0 = |x| := max_eq_left (abs_nonneg x)
    simp only [cost,Ψ,last,hn]
  rw [← eq D,← eq Y]
  exact (comparison r n hq mm.measurable (mm.monotoneOn _) zz (gg 2 le_rfl)
    (gg 11 (by norm_num))).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (price_le hq)) _)

end SomeBounds.Decoupling.Travel
end
