import SomeBounds.Decoupling.UniformTail.LNormal

/-!
# As the auxiliary sample grows
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

open Filter

def limitCost (m b k : ℕ) := ∏ j ∈ Ico b k, unitCost m j

lemma weight_limit (m j : ℕ) :
    Tendsto (fun N => weight N m j) atTop (𝓝 (unitCost m j)) := by
  have h : Tendsto (fun N : ℕ => (N:ℝ)-j-m) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) (r+j+m)]
      with N hn
    change r+j+m ≤ (N:ℝ) at hn
    linarith
  have he := (tendsto_const_nhds (x := (m:ℝ))).div_atTop h
  simpa only [add_zero,mul_one,weight] using
    (tendsto_const_nhds (x := unitCost m j)).mul ((tendsto_const_nhds (x := (1:ℝ))).add he)

theorem cost_limit (m b k : ℕ) :
    Tendsto (fun N => cost N m b k) atTop (𝓝 (limitCost m b k)) :=
  tendsto_finsetProd (f := fun j N => weight N m j) (Ico b k) (fun j _ => weight_limit m j)

lemma auxiliary {s : ℝ} (h : limitCost m b k < s) :
    ∃ N, k+m ≤ N ∧ cost N m b k < s :=
  ((eventually_ge_atTop (k+m)).and ((cost_limit m b k).eventually_lt_const h)).exists

end SomeBounds.Decoupling.OutsideWindow
end
