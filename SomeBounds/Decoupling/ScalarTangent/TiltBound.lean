import SomeBounds.Decoupling.ScalarTangent.SmallTail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset Real
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.SmallTail
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {Z : ℕ → Ω → ℝ} {b : ℕ → ℝ} {L t s : ℝ}

def event (Z : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) := {ω | ∃ k ≤ n, L < |path Z k ω|}
def first (Z : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) := hittingBtwn (path Z) {x | L < |x|} 0 n

lemma overshoot (hL : 0 ≤ L) (hz : ∀ i ω, |Z i ω| ≤ 2 * L) (n : ℕ) (ω : Ω) :
    |path Z (first Z L n ω) ω| ≤ 3*L := by
  cases he : first Z L n ω with
  | zero => simp [path]; positivity
  | succ k =>
    have hk : k < hittingBtwn (path Z) {x | L < |x|} 0 n ω :=
      show k < first Z L n ω by rw [he]; omega
    have hp : |path Z k ω| ≤ L := le_of_not_gt (notMem_of_lt_hittingBtwn hk (Nat.zero_le k))
    rw [show path Z (k+1) ω = path Z k ω + Z k ω by simp [path,sum_range_succ]]
    exact (abs_add_le _ _).trans (by linarith [hz k ω])

lemma at_weight (hb : ∀ i, 1 ≤ b i) {u : ℝ} {k : ℕ} {ω : Ω}
    (h : |t| * |path Z k ω| ≤ u) : weight Z b t k ω ≤ exp u / denom b k := by
  have hd := den_ge hb k
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul];exact h))

theorem small_tail (hL : 0 ≤ L) (hz : ∀ i ω, |Z i ω| ≤ 2 * L)
    (hm : ∀ i, Measurable[ℱ (i+1)] (Z i)) (hb : ∀ i, 1 ≤ b i)
    (hc : ∀ i, P[fun ω => exp (t * Z i ω) | ℱ i] =ᵐ[P] fun _ => b i)
    (hs : |t| * L ≤ s) (n : ℕ)
    (ht : P.real (event Z L n) * exp (3*s) ≤ 1/2) :
    denom b n ≤ 2 * exp s := by
  let T := fun ω => (first Z L n ω : WithTop ℕ)
  have st : IsStoppingTime ℱ T :=
    (path_adapt hm).isStoppingTime_hittingBtwn
      (show MeasurableSet {x : ℝ | L < |x|} from measurableSet_lt measurable_const measurable_id.abs)
  have tn (ω : Ω) : T ω ≤ n := WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hmart := fair hz hm hb hc
  have hi := integrable_stoppedValue ℕ st hmart.integrable tn
  have he : (∫ ω, stoppedValue (weight Z b t) T ω ∂P) = 1 := by
    rw [integral_congr_ae (hmart.stoppedValue_ae_eq_condExp_of_le_const st tn),
      integral_condExp (st.measurableSpace_le_of_le tn)]
    simpa [weight,denom,path] using (hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm
  have hmE : MeasurableSet (event Z L n) := by
    simp only [event,Set.ofPred_exists]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : k ≤ n
    · simp only [hk,true_and]
      exact measurableSet_lt measurable_const (((path_adapt hm k).mono (ℱ.le _) le_rfl).abs)
    · simp [hk]
  have hh : 1 ≤ P.real (event Z L n) * exp (3*s) + exp s / denom b n := by
    let U := (event Z L n).indicator (fun _ => exp (3*s))
    have hu : Integrable U P := (integrable_const _).indicator hmE
    have hc' : Integrable (fun _ => exp s / denom b n) P := integrable_const _
    rw [← he]
    refine le_trans (integral_mono hi (hu.add hc') ?_) ?_
    · intro ω
      change weight Z b t (first Z L n ω) ω ≤ U ω + exp s / denom b n
      by_cases hw : ω ∈ event Z L n
      · have hw' : U ω = exp (3*s) := Set.indicator_of_mem hw _
        rw [hw']
        have hl : |t| * |path Z (first Z L n ω) ω| ≤ 3*s := by
          nlinarith [mul_le_mul_of_nonneg_left (overshoot hL hz n ω) (abs_nonneg t)]
        have hd := den_ge hb n
        exact (at_weight hb hl).trans
          ((div_le_self (exp_pos _).le (den_ge hb _)).trans (le_add_of_nonneg_right (by positivity)))
      · have hu' : U ω = 0 := Set.indicator_of_notMem hw _
        have heq : first Z L n ω = n := by
          apply hittingBtwn_eq_end_iff.mpr
          rintro ⟨k,hk,hk'⟩
          exact (hw ⟨k,hk.2,hk'⟩).elim
        rw [heq,hu',zero_add]
        exact at_weight hb ((mul_le_mul_of_nonneg_left
          (le_of_not_gt fun h => hw ⟨n,le_rfl,h⟩) (abs_nonneg _)).trans hs)
    · rw [integral_add' hu hc']
      unfold U
      rw [integral_indicator_const _ hmE,smul_eq_mul,integral_const,probReal_univ,one_smul]
  have hl : 1 / 2 ≤ exp s / denom b n := by linarith
  have hd : 0 < denom b n := lt_of_lt_of_le zero_lt_one (den_ge hb _)
  linarith [(le_div_iff₀ hd).mp hl]

end SomeBounds.Decoupling.SmallTail
end
