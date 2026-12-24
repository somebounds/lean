import SomeBounds.Decoupling.UniformTail.PairGeometry

/-!
# A single sample size in the strict interval

Take the first positive multiple of the block length above the cutoff.
The preceding maximal comparison applied to that many blocks gives the
desired constant two, independently of the number of blocks.
-/
noncomputable section
open MeasureTheory Function Finset
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.PairLabels
open SomeBounds.Decoupling.One

variable {S I J K : Type*} [Fintype I] [Fintype J] [MeasurableSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν]

def flatten (x : J → I → S) (ji : J × I) := x ji.1 ji.2

lemma flatten_law : MeasurePreserving (flatten (J := J) (I := I) (S := S))
    (law J (law I ν)) (law (J × I) ν) := by
  have hm : Measurable (flatten (J := J) (I := I) (S := S)) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  have he : (flatten (J := J) (I := I) (S := S)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun j => Set.pi Set.univ fun i => s (j,i)) := by
    ext x
    simp [Set.mem_pi,flatten]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.pi_pi,Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => Measure.pi_pi _ _

variable [Countable K] {h : K → S → ℝ}

theorem multiple (I : Type*) [Fintype I] (r : ℕ) (hr : 0 < r)
    (hh : ∀ k, Measurable (h k)) {t : ℝ} (ht : 0 < t) :
    law I ν {x | ENNReal.ofReal (2*t) ≤ size (total h univ x)} ≤
      2 * law (Fin (r * Fintype.card I)) ν
        {x | ENNReal.ofReal t ≤ size (total h univ x)} := by
  let g := fun k (x : I → S) => total h univ x k
  have hm := max_block (I := Fin r) g (law I ν) (measurable_total hh univ) ht
  have he := measurePreserving_eval (fun _ : Fin r => law I ν) (⟨0,hr⟩ : Fin r)
  have hs : MeasurableSet {x : I → S | ENNReal.ofReal (2*t) ≤ size (total h univ x)} :=
    measurableSet_le measurable_const (measurable_size (measurable_total hh univ))
  rw [← he.measure_preimage hs.nullMeasurableSet]
  refine le_trans (measure_mono ?_) (hm.trans (mul_le_mul_right ?_ _))
  · exact fun _ hx => ⟨⟨0,hr⟩,hx⟩
  have ht' (x : Fin r → I → S) :
      total g univ x = total h univ (flatten x) := by
    funext k
    simp only [total,g,flatten,Fintype.sum_prod_type]
  have lo := (flatten_law (J := Fin r) (I := I) ν).measure_preimage_le (hit (Fin r × I) h t)
  have hi := One.restrict ν (univ : Finset (Fin r × I)) h t
  rw [card_univ,Fintype.card_prod,Fintype.card_fin] at hi
  unfold hit at lo ⊢
  simp only [ht']
  exact lo.trans hi

theorem strict (hh : ∀ k, Measurable (h k)) (b : ℕ) {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hu : ∀ k, b < k → k ≤ b + Fintype.card I →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ size (total h univ x)} ≤ B) :
    law I ν {x | ENNReal.ofReal (2*t) ≤ size (total h univ x)} ≤ 2 * B := by
  by_cases hd : Fintype.card I = 0
  · let _ := Fintype.card_eq_zero_iff.mp hd
    have hz (x : I → S) : size (total h univ x) = 0 := by simp [size,total]
    have hp : 0 < ENNReal.ofReal (2*t) := ENNReal.ofReal_pos.mpr (by positivity)
    simp only [hz, hp.not_ge]
    simp
  let d := Fintype.card I
  have dp : 0 < d := Nat.pos_of_ne_zero hd
  have he := Nat.div_add_mod b d
  have hl := Nat.mod_lt b dp
  have h1 : b < (b/d + 1)*d := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (b/d)]
    omega
  have h2 : (b/d + 1)*d ≤ b+d := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (b/d)]
    omega
  exact (multiple ν I (b/d+1) (Nat.succ_pos _) hh ht).trans (mul_le_mul_right (hu _ h1 h2) _)

end SomeBounds.Decoupling.PairLabels
end
