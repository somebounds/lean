module

public import SomeBounds.Decoupling.One
public import SomeBounds.Decoupling.TriangleBound

/-!
# An unsigned one-row tail using a strict interval of sample sizes

When the doubled block lies in the interval, pair the block with an
independent copy. If three pair sums are small then each of the three
individual sums has norm less than three halves of the threshold.
-/
open MeasureTheory Finset
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.TwoBlocks
open SomeBounds.Decoupling.One

variable {I K S : Type*} [Fintype I] [MeasurableSpace S] [Countable K]

omit [Countable K] in
lemma below {x : K → ℝ} {t : ℝ} (ht : 0 < t)
    (hx : ¬ ENNReal.ofReal t ≤ size x) :
    ∃ s : ℝ, s < t ∧ ∀ k, |x k| ≤ s := by
  have h := lt_of_not_ge hx
  have hf : size x ≠ ∞ := (h.trans_le le_top).ne
  refine ⟨(size x).toReal,?_,fun k => (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup (fun j => ENNReal.ofReal |x j|) k)⟩
  exact (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr h |>.trans_eq
    (ENNReal.toReal_ofReal ht.le)

omit [Countable K] in
lemma triangle {x y z : K → ℝ} {t : ℝ} (ht : 0 < t)
    (hx : ENNReal.ofReal (3*t/2) ≤ size x)
    (hxy : ¬ ENNReal.ofReal t ≤ size (x+y))
    (hxz : ¬ ENNReal.ofReal t ≤ size (x+z)) :
    ENNReal.ofReal t ≤ size (y+z) := by
  by_contra hyz
  obtain ⟨a,ha,h1⟩ := below ht hxy
  obtain ⟨b,hb,h2⟩ := below ht hxz
  obtain ⟨c,hc,h3⟩ := below ht hyz
  have hu : size x ≤ ENNReal.ofReal ((a+b+c)/2) := by
    refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
    have hh : |2*x k| ≤ a+b+c := by
      rw [show 2*x k = (x+y) k + (x+z) k + (-(y+z) k) by simp only [Pi.add_apply];ring]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (h1 k) (h2 k))) ((abs_neg _).le.trans (h3 k)))
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hh
    linarith
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3*t/2)).mpr
    (show (a+b+c)/2 < 3*t/2 by linarith)).not_ge (hx.trans hu)

variable (ν : Measure S) [IsProbabilityMeasure ν] {h : K → S → ℝ}

theorem two_draws (hh : ∀ k, Measurable (h k)) {t : ℝ} (ht : 0 < t) :
    ν {x | ENNReal.ofReal (3*t/2) ≤ size (fun k => h k x)} ≤
      2 * (ν.prod ν) {z | ENNReal.ofReal t ≤ size ((fun k => h k z.1) + (fun k => h k z.2))} := by
  refine Triangle.bound ν (measurableSet_le measurable_const (measurable_size hh))
    (measurableSet_le measurable_const (measurable_size ?_)) ?_
  · intro k
    exact ((hh k).comp measurable_fst).add ((hh k).comp measurable_snd)
  · intro x hx y z hy hz
    exact triangle ht hx hy hz

theorem double (I : Type*) [Fintype I] (hh : ∀ k, Measurable (h k)) {t : ℝ} (ht : 0 < t) :
    law I ν {x | ENNReal.ofReal (3*t/2) ≤ size (total h univ x)} ≤
      2 * law (Fin (Fintype.card I + Fintype.card I)) ν
        {x | ENNReal.ofReal t ≤ size (total h univ x)} := by
  let g := fun k (x : I → S) => total h univ x k
  have hi := two_draws (law I ν) (h := g) (measurable_total hh _) ht
  let m := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => S)).symm
  have hm : MeasurePreserving m ((law I ν).prod (law I ν)) (law (I ⊕ I) ν) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => ν)
  have he (z : (I → S) × (I → S)) :
      (fun k => g k z.1) + (fun k => g k z.2) = total h univ (m z) := by
    funext k
    rw [total,Fintype.sum_sum_type]
    rfl
  simp only [he] at hi
  refine hi.trans (mul_le_mul_right ?_ _)
  refine (hm.measure_preimage_le {x | ENNReal.ofReal t ≤ size (total h univ x)}).trans ?_
  have hr := One.restrict ν (univ : Finset (I ⊕ I)) h t
  rw [card_univ,Fintype.card_sum] at hr
  exact hr

/-- The strict interval excludes b. It contains either the original size or
the doubled size when b is less than twice the number of observations. -/
theorem strict (hh : ∀ k, Measurable (h k)) {b : ℕ} (hb : b < 2 * Fintype.card I)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hu : ∀ k, b < k → k ≤ b + Fintype.card I →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ size (total h univ x)} ≤ B) :
    law I ν {x | ENNReal.ofReal (2*t) ≤ size (total h univ x)} ≤ 2 * B := by
  by_cases hd : b < Fintype.card I
  · have h1 := One.restrict ν (univ : Finset I) h t
    rw [card_univ] at h1
    refine le_trans (measure_mono ?_) (h1.trans ((hu _ hd (by omega)).trans
      (le_mul_of_one_le_left bot_le (by norm_num))))
    exact fun _ hx => (ENNReal.ofReal_le_ofReal (show t ≤ 2*t by linarith)).trans hx
  refine le_trans (measure_mono ?_) ((double ν I hh ht).trans
    (mul_le_mul_right (hu _ (by omega) (by omega)) _))
  exact fun _ hx => (ENNReal.ofReal_le_ofReal (show 3*t/2 ≤ 2*t by linarith)).trans hx

end SomeBounds.Decoupling.TwoBlocks
end
