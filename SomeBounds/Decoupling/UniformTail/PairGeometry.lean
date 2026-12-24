import SomeBounds.Decoupling.UniformTail.DistinctLabels
import SomeBounds.Decoupling.TwoBlocks

/-! The two geometric inequalities, allowing an infinite supremum. -/
noncomputable section
open MeasureTheory Function Finset
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.PairLabels
open SomeBounds.Decoupling.One TwoBlocks

variable {K I S : Type*} [Fintype I] (h : K → S → ℝ) {t : ℝ}

def apart (t : ℝ) (x y : S) :=
  ENNReal.ofReal (2*t) ≤ size (fun k => h k x - h k y)

lemma apart_symm (x y : S) : apart h t x y → apart h t y x := by
  intro hx
  have he (k : K) : |h k y - h k x| = |h k x - h k y| := abs_sub_comm _ _
  simpa only [apart,size,he] using hx

lemma apart_irrefl (ht : 0 < t) (x : S) : ¬ apart h t x x := by
  unfold apart size
  simp [ht]

def hit (I : Type*) [Fintype I] (h : K → S → ℝ) (t : ℝ) :=
  {x : I → S | ENNReal.ofReal t ≤ size (total h univ x)}

def big (I : Type*) (h : K → S → ℝ) (t : ℝ) :=
  {x : I → S | ∃ i, ENNReal.ofReal (2*t) ≤ size (fun k => h k (x i))}

lemma switch_hit (ht : 0 < t) (x : I → S) (i : I) (y : S) (hd : apart h t (x i) y) :
    x ∈ hit I h t ∨ update x i y ∈ hit I h t := by
  by_contra bad
  obtain ⟨a,ha,hu⟩ := below (x := total h univ x) ht (fun e => bad (Or.inl e))
  obtain ⟨b,hb,hv⟩ := below (x := total h univ (update x i y)) ht (fun e => bad (Or.inr e))
  have he (k : K) :
      h k (x i) - h k y = total h univ x k - total h univ (update x i y) k := by
    unfold total
    rw [← sum_sub_distrib,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [update_of_ne hj,sub_self]
    simp
  have hw : size (fun k => h k (x i) - h k y) ≤ ENNReal.ofReal (a+b) := by
    refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
    dsimp only
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (hu k) (hv k))
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2*t)).mpr
    (show a+b < 2*t by linarith)).not_ge (hd.trans hw)

lemma unpaired (ht : 0 < t) (x : I → S) (hx : x ∈ big I h t)
    (hd : ∀ i j, ¬ apart h t (x i) (x j)) : x ∈ hit I h t := by
  by_contra hn
  obtain ⟨i,hi⟩ := hx
  obtain ⟨a,ha,hu⟩ := below (x := total h univ x) ht hn
  let s : Finset I := univ.erase i
  let c : ℝ := (s.card:ℝ)
  have hp : 0 < c + 1 := by unfold c; positivity
  have he (k : K) :
      (c+1) * h k (x i) =
        total h univ x k + ∑ j ∈ s, (h k (x i) - h k (x j)) := by
    unfold total
    rw [← sum_erase_add _ _ (mem_univ i),sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold c s
    ring
  have hw : size (fun k => h k (x i)) ≤ ENNReal.ofReal ((a+c*(2*t))/(c+1)) := by
    refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
    have hb : |∑ j ∈ s, (h k (x i) - h k (x j))| ≤ c*(2*t) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have he' : c*(2*t) = ∑ _j ∈ s, 2*t := by simp [c]
      rw [he']
      refine sum_le_sum fun j _ => ?_
      obtain ⟨b,hb,hb'⟩ := below (x := fun k => h k (x i) - h k (x j)) (by positivity : 0 < 2*t) (hd i j)
      exact (hb' k).trans hb.le
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,he]
    exact (abs_add_le _ _).trans (add_le_add (hu k) hb)
  have hl : (a+c*(2*t))/(c+1) < 2*t := by
    rw [div_lt_iff₀ hp]
    linarith
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2*t)).mpr hl).not_ge (hi.trans hw)

variable [MeasurableSpace S] [Countable K]

theorem max_block (ν : Measure S) [IsProbabilityMeasure ν] (hh : ∀ k, Measurable (h k))
    (ht : 0 < t) : law I ν (big I h t) ≤ 2 * law I ν (hit I h t) := by
  refine from_lists ν ?_ (measurableSet_le measurable_const
    (measurable_size (measurable_total hh univ))) ?_
  · unfold big
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le measurable_const (measurable_size fun k => (hh k).comp (measurable_pi_apply i))
  intro n z
  exact empirical (apart h t) (apart_symm h) (apart_irrefl h ht)
    _ _ (unpaired h ht) (switch_hit h ht) z

end SomeBounds.Decoupling.PairLabels
end
