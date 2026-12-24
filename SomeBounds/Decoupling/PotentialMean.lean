import SomeBounds.Decoupling.SupportLine
import SomeBounds.Decoupling.PredictableInner

/-! From the terminal moment of the dominating martingale to the mean bound. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace SomeBounds.Decoupling.Burkholder

variable {Ω E F : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ}

lemma weights_meas {X : Ω → E} {Y : Ω → F} (p : ℝ)
    (hx : StronglyMeasurable X) (hy : StronglyMeasurable Y) :
    Measurable (fun ω ↦ leftWeight p ‖X ω‖ ‖Y ω‖) ∧
    Measurable (fun ω ↦ rightWeight p ‖X ω‖ ‖Y ω‖) := by
  have a := hx.norm.measurable
  have b := hy.norm.measurable
  unfold leftWeight rightWeight extra
  by_cases h : 2 ≤ p
  · simp only [ite_eq_left h]
    constructor <;> fun_prop
  · simp only [ite_eq_right h]
    constructor <;> fun_prop

lemma potential_bound (hp : 1 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |potential p a b| ≤ ratio p * (a+b)^p := by
  have hc := ratio_ge hp
  have hh : 0 < ratio p := zero_lt_one.trans_le hc
  have hn := add_nonneg ha hb
  have D : |b - ratio p * a| ≤ ratio p * (a+b) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hb,abs_of_nonneg (mul_nonneg hh.le ha)]
    nlinarith
  rw [potential, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn _)]
  refine (mul_le_mul_of_nonneg_right D (Real.rpow_nonneg hn (p-1))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  simpa only [Real.rpow_one,show 1+(p-1) = p by ring] using
    Real.le_rpow_add hn 1 (p-1)

variable {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m}

lemma real_power {X : Ω → E} (hp : 1 < p) (hx : MemLp X (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using hx.integrable_norm_rpow'

lemma integrable_potential {X : Ω → E} {Y : Ω → F} (hp : 1 < p)
    (hx : MemLp X (ENNReal.ofReal p) μ) (hy : MemLp Y (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ potential p ‖X ω‖ ‖Y ω‖) μ := by
  have hi := (real_power hp (hx.norm.add hy.norm)).const_mul (ratio p)
  refine hi.mono' ((potential_cont hp).comp_aestronglyMeasurable
    (hx.aestronglyMeasurable.norm.prodMk hy.aestronglyMeasurable.norm)) ?_
  refine ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_eq_abs,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _)
    (norm_nonneg _))]
  exact potential_bound hp (norm_nonneg _) (norm_nonneg _)

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {M : ℕ → Ω → E} {N : ℕ → Ω → F} {n : ℕ}

def Subordinate (μ : Measure Ω) (M : ℕ → Ω → E) (N : ℕ → Ω → F) (n : ℕ) : Prop :=
  ∀ i < n, ∀ᵐ ω ∂μ, ‖N (i+1) ω - N i ω‖ ≤ ‖M (i+1) ω - M i ω‖

lemma moments (hp : 1 < p) (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hz : N 0 =ᵐ[μ] 0) (hs : Subordinate μ M N n)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    ∀ i ≤ n, MemLp (M i) (ENNReal.ofReal p) μ ∧ MemLp (N i) (ENNReal.ofReal p) μ := by
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have a (i) (hi : i ≤ n) := (hL.condExp (m := ℱ i) hq).ae_eq (hM.condExp_ae_eq hi)
  intro i hi
  refine ⟨a i hi,?_⟩
  induction i with
  | zero => exact (memLp_const (0 : F)).ae_eq hz.symm
  | succ i ih =>
    have prev := Nat.le_of_succ_le hi
    have hi' : MemLp (N (i+1) - N i) (ENNReal.ofReal p) μ :=
      ((a _ hi).sub (a _ prev)).of_le
        ((hN.integrable _).sub (hN.integrable _)).aestronglyMeasurable (hs i hi)
    simpa only [sub_add_cancel] using hi'.add (ih prev)

lemma mean (hp : 1 < p) (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hn : N 0 =ᵐ[μ] 0) (hs : Subordinate μ M N n)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, potential p ‖M n ω‖ ‖N n ω‖ ∂μ) ≤ 0 := by
  let V (i : ℕ) (ω : Ω) := potential p ‖M i ω‖ ‖N i ω‖
  have hi (i) (h : i ≤ n) : Integrable (V i) μ := by
    obtain ⟨a,b⟩ := moments hp hM hN hn hs hL i h
    exact integrable_potential hp a b
  have H (j) (hj : j ≤ n) : (∫ ω, V j ω ∂μ) ≤ 0 := by
    induction j with
    | zero =>
      refine le_of_eq (integral_eq_zero_of_ae ?_)
      filter_upwards [hm,hn] with ω ha hb
      simp [V,ha,hb,potential]
    | succ i ih =>
      have prev := Nat.le_of_succ_le hj
      have a := hM.stronglyMeasurable i
      have b := hN.stronglyMeasurable i
      obtain ⟨c,d⟩ := weights_meas p a b
      refine le_trans (integrate_step hM hN (c.stronglyMeasurable.smul a)
        (d.stronglyMeasurable.smul b) (hi i prev) (hi (i+1) hj) ?_) (ih prev)
      filter_upwards [hs i hj] with ω hω
      simpa only [V,Pi.smul_apply', show ∀ x y : E, x + (y-x) = y from fun x y ↦ by abel,
        show ∀ x y : F, x + (y-x) = y from fun x y ↦ by abel] using increment (M i ω) (M (i+1) ω - M i ω)
        (N i ω) (N (i+1) ω - N i ω) hp hω
  exact H n le_rfl

end SomeBounds.Decoupling.Burkholder
end
