module

public import SomeBounds.Decoupling.PairAverages

/-!
# Projecting the differences back onto the observations

An average in the copy recovers the signed sum. Take Jensen only at p.
At r, use the alternating sum directly, before any averaging.
-/
open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}

lemma transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ρ : Measure Y} {g : X → Y} {f : Y → ℝ}
    (h : MeasurePreserving g μ ρ) (hi : Integrable f ρ) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ρ := by
  have he := integral_map (μ := μ) (f := f) h.measurable.aemeasurable
    (h.map_eq.symm ▸ hi.aestronglyMeasurable)
  rwa [h.map_eq,eq_comm] at he

lemma power_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hi : MemLp f (ENNReal.ofReal p) μ) (hr : 0 < r) (hrp : r ≤ p) :
    Integrable (fun x => |f x|^r) μ := by
  have hx := hi.mono_exponent (ENNReal.ofReal_le_ofReal hrp)
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hr.le] using
    hx.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

lemma randomized_lp (h : Centered ν d p H) (a : Finset K) (e : J × I → Bool) :
    MemLp (row a (signed d e (delta H))) (ENNReal.ofReal p) (law (paired ν)) :=
  memLp_finsetSum a fun k _ => (delta_lp h k).const_mul _

lemma project (h : Centered ν d p H) (hp : 1 ≤ p) (a : Finset K) (e : J × I → Bool) :
    energy ν p (row a (signed d e H)) ≤
      energy (paired ν) p (row a (signed d e (delta H))) := by
  let G := row a (signed d e (delta H))
  let F := fun z : (J → I → E) × (J → I → E) => G (join z.1 z.2)
  let μ := law ν
  have hp0 := zero_lt_one.trans_le hp
  have h1 := (h.row_lp a).integrable (ENNReal.one_le_ofReal.mpr hp)
  have h2 (b) := ((paint_law e b).integrable_comp_of_integrable h1).prod_right_ae
  have hi := randomized_lp h a e
  have h3 : Integrable F (μ.prod μ) :=
    join_law.integrable_comp_of_integrable (hi.integrable (ENNReal.one_le_ofReal.mpr hp))
  have h4 : Integrable (fun z => |F z|^p) (μ.prod μ) :=
    join_law.integrable_comp_of_integrable (power_int hi hp0 le_rfl)
  have mean : row a (signed d e H) =ᵐ[μ] fun x => ∫ y, F (x,y) ∂μ := by
    filter_upwards [h.rebuild hp a e,ae_all_iff.mpr h2] with x hx hy
    simp only [hx,F,G,signed_delta h]
    simp only [Function.comp_apply] at hy
    rw [integral_finsetSum _ (fun b _ => (hy b).const_mul (sign b))]
    simp only [integral_const_mul,resample]
  unfold energy
  rw [← transport join_law (power_int hi hp0 le_rfl), integral_prod _ h4]
  refine integral_mono_ae ((h.signs e).power_int hp a) h4.integral_prod_left ?_
  filter_upwards [mean,h3.prod_right_ae,h4.prod_right_ae] with x hx ht hu
  rw [hx]
  exact abs_power hp ht hu

lemma small (h : Centered ν d p H) (hr : 0 < r) (hrp : r ≤ p)
    (a : Finset K) (e : J × I → Bool) :
    energy (paired ν) r (row a (signed d e (delta H))) ≤
      scale (Fintype.card J) r * energy ν r (row a H) := by
  let μ := (law ν).prod (law ν)
  let G := fun b (z : (J → I → E) × (J → I → E)) => |row a H (paint e b z.1 z.2)|^r
  have hi := power_int (h.row_lp a) hr hrp
  have hg (b) : Integrable (G b) μ := (paint_law e b).integrable_comp_of_integrable hi
  have he (b) : (∫ z, G b z ∂μ) = energy ν r (row a H) := transport (paint_law e b) hi
  have ht := power_int (randomized_lp h a e) hr hrp
  have hb : (∫ z : (J → I → E) × (J → I → E),
      |row a (signed d e (delta H)) (join z.1 z.2)|^r ∂μ) ≤
      ∫ z, scale (Fintype.card J) r * (𝔼 b, G b z) ∂μ := by
    refine integral_mono (join_law.integrable_comp_of_integrable ht)
      ((expectation_int hg).const_mul _) fun z => ?_
    simp only [signed_delta h]
    exact signed_bound (fun b => row a H (paint e b z.1 z.2)) hr
  rw [transport join_law ht,integral_const_mul,expectation hg] at hb
  simp only [he,Fintype.expect_const] at hb
  exact hb

end SomeBounds.Decoupling.LargeTerms.LowSigns
end
