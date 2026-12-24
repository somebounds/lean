import SomeBounds.Decoupling.BelowTwo

/-!
# Sum a canonical kernel over independent rows

Regard each row of observations as one observation for the new kernel.
Averaging a whole row still kills every summand.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J → E) → ℝ}

abbrev iid (I : Type*) [Fintype I] (μ : Measure E) := Measure.pi (fun _ : I => μ)

def moment (μ : Measure E) (p : ℝ) (g : (J → E) → ℝ) :=
  ∫ x, |g x|^p ∂iid J μ

def box (I : Type*) [Fintype I] (g : (J → E) → ℝ) (x : J → I → E) : ℝ :=
  ∑ k : J → I, g fun j => x j (k j)

def choices (j : J) (k : J → I) := k j

def term (I : Type*) [Fintype I] (g : (J → E) → ℝ) :=
  evaluate (choices (I := I)) (fun _ => g)

structure Kernel (μ : Measure E) (p : ℝ) (g : (J → E) → ℝ) : Prop where
  meas : Measurable g
  lp : MemLp g (ENNReal.ofReal p) (iid J μ)
  zero : ∀ j, marginal (fun _ => μ) {j} g =ᵐ[iid J μ] fun _ => 0

omit [IsProbabilityMeasure μ] in
lemma Kernel.power_int (hg : Kernel μ p g) (hp : 1 ≤ p) :
    Integrable (fun x => |g x|^p) (iid J μ) := by
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (zero_le_one.trans hp)] using
    hg.lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne' ENNReal.ofReal_ne_top

lemma Kernel.terms (I : Type*) [Fintype I] (hg : Kernel μ p g) :
    Centered (fun (_ : J) (_ : I) => μ) choices p (term I g) :=
  Rows.Canonical.of_kernels (g := fun _ => g) (fun _ => hg.meas)
    (fun _ => hg.lp) (fun _ => hg.zero)

lemma Kernel.blocks (I : Type*) [Fintype I] (hg : Kernel μ p g) (hp : 1 ≤ p) :
    Kernel (iid I μ) p (box I g) := by
  have h := hg.terms I
  refine ⟨Finset.measurable_fun_sum univ (fun k _ => h.meas k),h.row_lp univ,?_⟩
  intro j
  have hi (k) := (h.lp k).integrable (ENNReal.one_le_ofReal.mpr hp)
  have hh := marginal_row (P := fun _ : J => iid I μ) univ {j} (H := term I g) hi
  filter_upwards [hh,ae_all_iff.mpr (fun k => h.zero k j)] with x hx he
  refine hx.trans ?_
  exact sum_eq_zero (fun k _ => he k)

lemma Kernel.each (hg : Kernel μ p g) (k : J → I) :
    energy (fun (_ : J) (_ : I) => μ) p (term I g k) = moment μ p g := by
  have hm := selected_law (ν := fun (_ : J) (_ : I) => μ) choices k
  have heq := integral_map (μ := law (fun (_ : J) (_ : I) => μ)) (f := fun x => |g x|^p)
    hm.measurable.aemeasurable ((continuous_abs.measurable.comp hg.meas).pow_const p).aestronglyMeasurable
  rw [hm.map_eq] at heq
  exact heq.symm

lemma different (J I : Type*) [Fintype J] [Fintype I] :
    distinct univ (choices (J := J) (I := I)) := by
  intro k _ l _ hne
  by_contra! he
  exact hne (funext he)

end SomeBounds.Decoupling.StoppedBlocks
end
