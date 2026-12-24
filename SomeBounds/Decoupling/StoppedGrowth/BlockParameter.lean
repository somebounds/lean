import SomeBounds.Decoupling.StoppedGrowth.BlockFresh
import SomeBounds.Decoupling.StoppedGrowth.BlockStretch

/-!
# A fresh block with an independent parameter

Move the maximum inside the expectation over that parameter. The
fresh-block estimate then applies for each fixed parameter outside
a null set. Divide each independent row into at most L blocks.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {r n : ℕ} {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
  {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure Y} [IsProbabilityMeasure P]
  {F : Y → (Fin r → E) → ℝ} {p : ℝ}

def stretchCost (r L : ℕ) (p : ℝ) :=
  freshConstant r p * ((L:ℝ)^r)^p

lemma fresh_pos (hr : 0 < r) (p : ℝ) : 0 < freshConstant r p := by
  have h := tailConstant_pos hr
  have hl := loss_pos r p
  unfold freshConstant maximumFactor
  positivity

lemma fresh_family (hm : Measurable (fun w : Y × (Fin r → E) => F w.1 w.2))
    (q : Fin (n+1)) : Measurable (fun w : (Fin n → E) × Y => fresh (F w.2) q w.1) := by
  refine Finset.measurable_fun_sum univ fun i _ => ?_
  by_cases hi : initial i q
  · simp only [ite_eq_left hi]
    exact hm.comp (measurable_snd.prodMk (Measurable.of_eval fun j =>
      (measurable_pi_apply (i j)).comp measurable_fst))
  simp only [ite_eq_right hi]
  exact measurable_const

lemma condition_fresh (n : ℕ) (hr : 0 < r) (hp : 1 ≤ p) (hu : p ≤ 2)
    (hm : Measurable (fun w : Y × (Fin r → E) => F w.1 w.2))
    (hf : ∀ᵐ y ∂P, Kernel μ p (F y)) {b L : ℕ} (hL : 0 < L) (hn : n ≤ L*b) :
    (∫⁻ x, ⨆ q : Fin (n+1), ∫⁻ y, ENNReal.ofReal (|fresh (F y) q x|^p) ∂P ∂iid (Fin n) μ) ≤
      ENNReal.ofReal (stretchCost r L p) *
      ∫⁻ y, ENNReal.ofReal (moment (iid (Fin b) μ) p (box (Fin b) (F y))) ∂P := by
  let G := fun (x : Fin n → E) (y : Y) =>
    ⨆ q : Fin (n+1), ENNReal.ofReal (|fresh (F y) q x|^p)
  have hG : Measurable (Function.uncurry G) :=
    Measurable.iSup fun q => ((continuous_abs.measurable.comp (fresh_family hm q)).pow_const p).ennreal_ofReal
  have he : (∫⁻ x, ∫⁻ y, G x y ∂P ∂iid (Fin n) μ) =
      ∫⁻ y, ∫⁻ x, G x y ∂iid (Fin n) μ ∂P := lintegral_lintegral_swap hG.aemeasurable
  refine le_trans ?_ (he.le.trans ?_)
  · refine lintegral_mono fun x => iSup_le fun q => lintegral_mono fun y => ?_
    exact le_iSup (fun i : Fin (n+1) => ENNReal.ofReal (|fresh (F y) i x|^p)) q
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hf] with y hy
  have hh := hy.extend hp hL hn
  rw [Fintype.card_fin] at hh
  have hc := (fresh_pos hr p).le
  have hs : 0 ≤ stretchCost r L p := mul_nonneg hc (by positivity)
  rw [← ENNReal.ofReal_mul hs,stretchCost,mul_assoc]
  exact (fresh_block n hr hy hp hu).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh hc))

end SomeBounds.Decoupling.StoppedBlocks
end
