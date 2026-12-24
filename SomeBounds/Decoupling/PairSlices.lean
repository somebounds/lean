module

public import SomeBounds.Decoupling.PairAverages
public import SomeBounds.Decoupling.ConditionalSigns
public import SomeBounds.Decoupling.SmallOrders

/-!
# Conditional maxima for the differences

Each choice of one entry of each pair commutes with drawing the
unfixed rows. Move the finite average outside the maximum, then
apply Jensen at p/r. This leaves the original conditional maxima.
-/
open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}

open Low

omit [Fintype J] [Fintype I] [MeasurableSpace E] in
lemma pick_draw (b : J → Bool) (R : Finset J) (x y : J → I → E × E) :
    pick b (draw R x y) = draw R (pick b x) (pick b y) := by
  funext j i
  by_cases hj : j ∈ R <;> simp [pick,draw,hj]

variable {G : Finset K → (J → I → E × E) → ℝ} {F : Finset K → (J → I → E) → ℝ}
  {C q : ℝ}

lemma marginal_pairs (hf : FiniteMoment ν q F) (hg : FiniteMoment (paired ν) q G)
    (hq : 1 ≤ q) (hle : ∀ s z, G s z ≤ C * 𝔼 b, F s (pick b z)) (R : Finset J)
    (t : Finset K) : ∀ᵐ x ∂law (paired ν), marginal (rows (paired ν)) R (G t) x ≤
      C * 𝔼 b, marginal (rows ν) R (F t) (pick b x) := by
  have hi := draw_int (P := rows ν) R ((hf.lp t).integrable (ENNReal.one_le_ofReal.mpr hq))
  have hj := draw_int (P := rows (paired ν)) R ((hg.lp t).integrable (ENNReal.one_le_ofReal.mpr hq))
  filter_upwards [hj,ae_all_iff.mpr fun b => (pick_law (ν := ν) b).quasiMeasurePreserving.ae hi]
    with x hx hb
  let U := fun b y => F t (draw R (pick b x) (pick b y))
  have hu (b) : Integrable (U b) (law (paired ν)) :=
    (pick_law b).integrable_comp_of_integrable (hb b)
  have he (b) : (∫ y, U b y ∂law (paired ν)) = marginal (rows ν) R (F t) (pick b x) :=
    transport (pick_law b) (hb b)
  have hl : (∫ y, G t (draw R x y) ∂law (paired ν)) ≤
      ∫ y, C * (𝔼 b, U b y) ∂law (paired ν) := by
    refine integral_mono hx ((expectation_int hu).const_mul _) fun y => ?_
    simpa only [U,pick_draw] using hle t (draw R x y)
  rw [integral_const_mul,expectation hu] at hl
  simp only [he] at hl
  exact hl

lemma value_pairs (hf : FiniteMoment ν q F) (hg : FiniteMoment (paired ν) q G)
    (hq : 1 ≤ q) (hc : 0 ≤ C) (hle : ∀ s z, G s z ≤ C * 𝔼 b, F s (pick b z))
    (d : J → K → I) (ha : a.Nonempty) (A R : Finset J) :
    value (paired ν) d q ha A R G ≤ C^q * value ν d q ha A R F := by
  let U := fun b x => peakAvg ν d ha A R F a (pick b x)
  have hn (x b) : 0 ≤ U b x := hf.peak_nn d ha A R _
  have hi := hf.cost hq d ha A R
  have hu (b) : Integrable (fun x => U b x ^ q) (law (paired ν)) :=
    (pick_law b).integrable_comp_of_integrable hi
  have he (b) : (∫ x, U b x ^ q ∂law (paired ν)) = value ν d q ha A R F :=
    transport (pick_law b) hi
  have hh : value (paired ν) d q ha A R G ≤
      ∫ x, C^q * (𝔼 b, U b x ^ q) ∂law (paired ν) := by
    refine integral_mono_ae (hg.cost hq d ha A R) ((expectation_int hu).const_mul _) ?_
    filter_upwards [ae_all_iff.mpr fun i : a =>
      marginal_pairs hf hg hq hle R (cell a d A i)] with x hx
    have hm : peakAvg (paired ν) d ha A R G a x ≤ C * 𝔼 b, U b x := by
      refine sup'_le ha _ fun i hia => (hx ⟨i,hia⟩).trans (mul_le_mul_of_nonneg_left ?_ hc)
      exact expect_le_expect fun b _ => one_slice (d := d)
        (F := fun t => marginal (rows ν) R (F t)) ha A a i hia (pick b x)
    have hz := Real.rpow_le_rpow (hg.peak_nn d ha A R x) hm (zero_le_one.trans hq)
    rw [Real.mul_rpow hc (expect_nonneg fun b _ => hn x b)] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left
      (convex_power hq (fun b => U b x) (hn x)) (Real.rpow_nonneg hc q))
  rw [integral_const_mul,expectation hu] at hh
  simpa only [he,Fintype.expect_const] using hh

def maximum (ν : J → I → Measure E) (d : J → K → I) (p r : ℝ) (ha : a.Nonempty)
    (H : K → (J → I → E) → ℝ) (A : Finset J) :=
  Low.term ν d (p/2) (r/2) ha (squares H) A

lemma maximum_pairs (h : Centered ν d p H) (hr : 0 < r) (hp : r < p)
    (ha : a.Nonempty) (A : Finset J) :
    maximum (paired ν) d p r ha (delta H) A ≤
      (scale (Fintype.card J) r)^(p/r) * maximum ν d p r ha H A := by
  have hf := squared (hr.trans hp) h.meas h.lp h.uses
  have hg := delta_array h (hr.trans hp)
  have h1 : 0 < r/2 := by positivity
  have h2 : r/2 < p/2 := by linarith
  have hh := value_pairs (Low.finite hf h1 h2) (Low.finite hg h1 h2) (high h1 h2).le
    (scale_pos (Fintype.card J) r).le (fun s z => slice_bound H s z hr) d ha A Aᶜ
  rw [show p/r = (p/2)/(r/2) by rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]]
  exact hh

end SomeBounds.Decoupling.LargeTerms.LowSigns
end
