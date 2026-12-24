import SomeBounds.Discrepancy.DonskerMean

/-!
# The envelope on a small set of observations

The bound is uniform over every subset, including ones selected
from the full data. Integrability is required only of the square
of the envelope.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal
open DonskerEmpiricalProcess (IID)
open MendelsonPartialColoring.Links
namespace SomeBounds.Discrepancy.DonskerColoring
variable {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : A → E → ℝ} {F : E → ℝ}

lemma OuterMeanLT.add {X Y : Ω → ℝ} {a b : ℝ}
    (h : OuterMeanLT P X a) (g : OuterMeanLT P Y b) :
    OuterMeanLT P (fun ω => X ω + Y ω) (a+b) := by
  obtain ⟨U,hu,hx,ha⟩ := h
  obtain ⟨V,hv,hy,hb⟩ := g
  refine ⟨fun ω => U ω + V ω,hu.add hv,?_,?_⟩
  · filter_upwards [hx,hy] with ω h₁ h₂ using add_le_add h₁ h₂
  · rw [integral_add hu hv]
    exact add_lt_add ha hb

lemma OuterMeanLT.scale {X : Ω → ℝ} {a c : ℝ} (h : OuterMeanLT P X a) (hc : 0 < c) :
    OuterMeanLT P (fun ω => c * X ω) (c*a) := by
  obtain ⟨U,hu,hx,ha⟩ := h
  refine ⟨fun ω => c * U ω,hu.const_mul _,?_,?_⟩
  · filter_upwards [hx] with ω hω using mul_le_mul_of_nonneg_left hω hc.le
  · rw [integral_const_mul]
    exact mul_lt_mul_of_pos_left ha hc

lemma OuterMeanLT.loosen {X : Ω → ℝ} {a b : ℝ} (h : OuterMeanLT P X a) (hab : a ≤ b) :
    OuterMeanLT P X b := by
  obtain ⟨U,hu,hx,ha⟩ := h
  exact ⟨U,hu,hx,ha.trans_le hab⟩

lemma outer_of_square [IsProbabilityMeasure P] {X Y : Ω → ℝ} {ε : ℝ} (he : 0 < ε)
    (hX : ∀ ω, X ω ^ 2 ≤ Y ω) (hy : Integrable Y P) (hm : (∫ ω, Y ω ∂P) < ε^2) :
    OuterMeanLT P X ε := by
  refine ⟨fun ω => (Y ω + ε^2)/(2*ε),(hy.add (integrable_const _)).div_const _,?_,?_⟩
  · refine ae_of_all _ fun ω => (le_div_iff₀ (by positivity : 0 < 2*ε)).mpr ?_
    nlinarith [sq_nonneg (X ω - ε),hX ω]
  · rw [integral_div,integral_add hy (integrable_const _),integral_const,
      probReal_univ,one_smul,div_lt_iff₀ (by positivity)]
    nlinarith

def avg (Z : ℕ → Ω → E) (G : E → ℝ) (n : ℕ) (ω : Ω) :=
  (∑ i : Fin n, G (Z i ω)) / n

private lemma avg_int (iid : IID P Q Z) {G : E → ℝ} (h : Integrable G Q)
    {n : ℕ} (hn : 0 < n) :
    Integrable (avg Z G n) P ∧ (∫ ω, avg Z G n ω ∂P) = ∫ z, G z ∂Q := by
  have hg (i : Fin n) : Integrable (fun ω => G (Z i ω)) P :=
    ((iid.law i).integrable_comp h.aestronglyMeasurable).mpr h
  have ht (i : Fin n) : (∫ ω, G (Z i ω) ∂P) = ∫ z, G z ∂Q := by
    rw [← (iid.law i).map_eq,integral_map (iid.law i).aemeasurable
      (by rw [(iid.law i).map_eq]; exact h.aestronglyMeasurable)]
  refine ⟨(integrable_finsetSum _ (fun i _ => hg i)).div_const _,?_⟩
  unfold avg
  rw [integral_div,integral_finsetSum _ (fun i _ => hg i)]
  simp_rw [ht]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr hn.ne')]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma project_sq (Z : ℕ → Ω → E) (F : E → ℝ) (n : ℕ) (ω : Ω) :
    ‖project Z F n ω‖ ^ 2 = avg Z (fun z => F z ^ 2) n ω := by
  rw [EuclideanSpace.norm_eq,sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs,sq_abs,avg,project,WithLp.ofLp_toLp,div_pow,
    sq_sqrt (Nat.cast_nonneg _),sum_div]

theorem envelope_mean (iid : IID P Q Z) (env : Envelope Q f F) :
    ∃ K > (0:ℝ), ∀ n : ℕ, 0 < n → OuterMeanLT P (fun ω => ‖project Z F n ω‖) K := by
  let : IsProbabilityMeasure P := iid.probability
  let m := ∫ z, (F z)^2 ∂Q
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  refine ⟨1+m,by positivity,fun n hn => ?_⟩
  obtain ⟨i,h⟩ := avg_int iid env.square.integrable_sq hn
  refine outer_of_square (by positivity) (fun ω => (project_sq Z F n ω).le) i ?_
  rw [h]
  change m < (1+m)^2
  nlinarith

/- The dominated convergence argument is the one used for truncation
in DonskerEmpiricalProcess. -/
private def tail (F G : E → ℝ) (M : ℝ) z := if M < F z then G z else 0

private lemma small_tail {G : E → ℝ} (mF : Measurable F) (iG : Integrable G Q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ Integrable (tail F G M) Q ∧ (∫ z, tail F G M z ∂Q) < ε := by
  have aux (m : ℕ) : Integrable (tail F G m) Q := by
    have eq : tail F G m = {z | (m:ℝ) < F z}.indicator G := by
      funext z
      by_cases hz : (m:ℝ) < F z <;> simp [tail,hz]
    rw [eq]
    exact iG.indicator (measurableSet_lt measurable_const mF)
  have h : Tendsto (fun m : ℕ => ∫ z, tail F G m z ∂Q) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := Q)]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G z‖)
      (fun m => (aux m).aestronglyMeasurable) iG.norm
      (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · unfold tail; split <;> simp
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (F z)] with m hm
      simp [tail,not_lt.mpr hm]
  obtain ⟨m,hm,hε⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const he)).exists
  exact ⟨m,Nat.cast_pos.mpr hm,aux m,hε⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private lemma subset_square (Z : ℕ → Ω → E) (F : E → ℝ) (hf : ∀ z, 0 ≤ F z)
    (n : ℕ) (hn : 0 < n) (ω : Ω) {M ρ : ℝ} (hm : 0 < M) (hp : 0 < ρ) :
    (small (project Z F n ω) ρ)^2 ≤ M^2*ρ + avg Z (tail F (fun z => F z^2) M) n ω := by
  let G := tail F (fun z => F z^2) M
  have hg (z) : 0 ≤ G z := by unfold G tail; split <;> positivity
  have hp' : 0 < (n:ℝ) := by positivity
  have h0 : 0 ≤ small (project Z F n ω) ρ :=
    (rad_nn ∅ _).trans (small_ge _ _ (by simpa using (mul_pos hp hp').le))
  have hB : 0 ≤ M^2*ρ + avg Z G n ω :=
    add_nonneg (by positivity) (div_nonneg (sum_nonneg fun _ _ => hg _) hp'.le)
  refine (Real.le_sqrt h0 hB).mp ?_
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨I,rfl⟩
  dsimp only
  split_ifs with hI
  · refine (Real.le_sqrt (rad_nn _ _) hB).mpr ?_
    rw [rad_sq]
    simp only [project,WithLp.ofLp_toLp,div_pow,sq_sqrt (Nat.cast_nonneg n),← sum_div]
    have le (i : Fin n) : F (Z i ω)^2 ≤ M^2 + G (Z i ω) := by
      unfold G tail
      split_ifs with h
      · exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [add_zero]
        exact pow_le_pow_left₀ (hf _) (le_of_not_gt h) _
    have ht := sum_le_sum (fun i (_ : i ∈ I) => le i)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
    have ht' := sum_le_sum_of_subset_of_nonneg (subset_univ I)
      (f := fun i : Fin n => G (Z i ω)) (fun i _ _ => hg _)
    change _ ≤ M^2*ρ + (∑ i : Fin n, G (Z i ω)) / n
    rw [div_le_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne']
    linarith only [ht,ht',mul_le_mul_of_nonneg_right hI (sq_nonneg M)]
  · exact sqrt_nonneg _

theorem subset_mean [Nonempty A] (iid : IID P Q Z) (env : Envelope Q f F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, 0 < n →
      OuterMeanLT P (fun ω => small (project Z F n ω) ρ) ε := by
  let : IsProbabilityMeasure P := iid.probability
  obtain ⟨M,hm,hi,hE⟩ := small_tail env.measurableF env.square.integrable_sq
    (show 0 < ε^2/2 by positivity)
  obtain ⟨ρ,hρ,hr⟩ := exists_between (show 0 < min 1 ((ε^2/2)/M^2) by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr
  have h3 := (lt_div_iff₀ (by positivity : 0 < M^2)).mp h2
  have hf (z) := (abs_nonneg _).trans (env.dominates (Classical.arbitrary A) z)
  refine ⟨ρ,hρ,h1,fun n hn => ?_⟩
  obtain ⟨i,h⟩ := avg_int iid hi hn
  refine outer_of_square he (fun ω => subset_square Z F hf n hn ω hm hρ)
    ((integrable_const _).add i) ?_
  rw [integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul,h]
  linarith

end SomeBounds.Discrepancy.DonskerColoring
