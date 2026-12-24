import Mathlib

/-!
# Independent copies of dependent nonnegative terms

The second moment of the independent sum is the sum of the individual
variances plus the squared mean of the original sum. Nonnegativity
lets us charge each of these two terms to the original second moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory
namespace SomeBounds.Decoupling.NonnegativeCopies

variable {I Ω Γ : Type*} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : I → Ω → ℝ} {Z : I → Γ → ℝ}

lemma sum_mean (hx : ∀ i, MemLp (X i) 2 μ) :
    μ[∑ i, X i] = ∑ i, μ[X i] := by
  simp only [Finset.sum_apply]
  exact integral_finsetSum _ fun i _ => (hx i).integrable one_le_two

def independentMoment (μ : Measure Ω) (X : I → Ω → ℝ) :=
  (∑ i, variance (X i) μ) + μ[∑ i, X i] ^ 2

theorem identity (hx : ∀ i, MemLp (X i) 2 μ)
    (hlaw : ∀ i, IdentDistrib (X i) (Z i) μ ν)
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) ν) :
    ν[(∑ i, Z i)^2] = independentMoment μ X := by
  have hz (i) := (hlaw i).memLp_snd (hx i)
  have hv := IndepFun.variance_sum (s := univ) (fun i _ => hz i)
    (fun i _ j _ hij => hind hij)
  rw [variance_eq_sub (memLp_finsetSum' _ (fun i _ => hz i)),sum_mean hz] at hv
  rw [independentMoment,sum_mean hx]
  simp_rw [fun i => (hlaw i).variance_eq,fun i => (hlaw i).integral_eq]
  exact sub_eq_iff_eq_add.mp hv

omit [IsProbabilityMeasure μ] in
lemma diagonal (hx : ∀ i, MemLp (X i) 2 μ) (hn : ∀ i, 0 ≤ᵐ[μ] X i) :
    ∑ i, μ[(X i)^2] ≤ μ[(∑ i, X i)^2] := by
  have hi (i) : Integrable (fun x => X i x ^ 2) μ := (hx i).integrable_sq
  have ht := (memLp_finsetSum' univ (fun i _ => hx i)).integrable_sq
  simp only [Pi.pow_apply]
  rw [← integral_finsetSum univ (fun i _ => hi i)]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => hi i) ht
  filter_upwards [ae_all_iff.mpr hn] with x h
  change (∑ i, X i x ^ 2) ≤ ((∑ i, X i) x)^2
  rw [Finset.sum_apply]
  exact sum_sq_le_sq_sum_of_nonneg (fun i _ => h i)

theorem sharpened (hx : ∀ i, MemLp (X i) 2 μ) (hn : ∀ i, 0 ≤ᵐ[μ] X i) :
    independentMoment μ X ≤
      2 * μ[(∑ i, X i)^2] - (∑ i, μ[X i] ^ 2) - variance (∑ i, X i) μ := by
  unfold independentMoment
  simp_rw [fun i => variance_eq_sub (hx i)]
  rw [sum_sub_distrib,variance_eq_sub (memLp_finsetSum' univ (fun i _ => hx i))]
  linarith [diagonal hx hn]

theorem second_moment (hx : ∀ i, MemLp (X i) 2 μ) (hn : ∀ i, 0 ≤ᵐ[μ] X i)
    (hlaw : ∀ i, IdentDistrib (X i) (Z i) μ ν) (hind : iIndepFun Z ν) :
    ν[(∑ i, Z i)^2] ≤ 2 * μ[(∑ i, X i)^2] := by
  rw [identity hx hlaw (fun _ _ h => hind.indepFun h)]
  exact (sharpened hx hn).trans ((sub_le_self _ (variance_nonneg _ _)).trans
    (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)))

end SomeBounds.Decoupling.NonnegativeCopies
end

/-!
# Horvitz–Thompson sums and sharpness

Individual first-order inclusion probabilities determine the second
moment under independent sampling. Comparing with a design that selects
one item uniformly shows that the factor two cannot be decreased.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory ENNReal Classical
namespace SomeBounds.Decoupling.NonnegativeCopies

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {s : I → Set Ω} {y r : I → ℝ}

def contribution (s : I → Set Ω) (r y : I → ℝ) (i : I) :=
  (s i).indicator (fun _ => y i / r i)

omit [Fintype I] in
lemma included (hs : ∀ i, MeasurableSet (s i)) (i : I) :
    MemLp (contribution s r y i) 2 μ :=
  (memLp_const _).indicator (hs i).nullMeasurableSet

omit [Fintype I] [IsProbabilityMeasure μ] in
lemma inclusion_mean (hs : ∀ i, MeasurableSet (s i))
    (hr : ∀ i, μ.real (s i) = r i) (hp : ∀ i, 0 < r i) (i : I) :
    μ[contribution s r y i] = y i := by
  rw [contribution,integral_indicator_const _ (hs i),hr,smul_eq_mul,
    mul_div_cancel₀ _ (hp i).ne']

omit [Fintype I] [IsProbabilityMeasure μ] in
lemma inclusion_second (hs : ∀ i, MeasurableSet (s i))
    (hr : ∀ i, μ.real (s i) = r i) (hp : ∀ i, 0 < r i) (i : I) :
    μ[(contribution s r y i)^2] = y i^2 / r i := by
  have he : contribution s r y i ^ 2 = (s i).indicator (fun _ => (y i/r i)^2) := by
    funext x
    by_cases hx : x ∈ s i <;> simp [contribution,hx]
  rw [he,integral_indicator_const _ (hs i),hr,smul_eq_mul]
  have h := (hp i).ne'
  field_simp

def design (r y : I → ℝ) := (∑ i, (y i^2 / r i - y i^2)) + (∑ i, y i)^2

theorem design_formula (hs : ∀ i, MeasurableSet (s i))
    (hr : ∀ i, μ.real (s i) = r i) (hp : ∀ i, 0 < r i) :
    independentMoment μ (contribution s r y) = design r y := by
  have hm (i) := included (μ := μ) (r := r) (y := y) hs i
  unfold independentMoment design
  rw [sum_mean hm]
  simp_rw [fun i => variance_eq_sub (hm i),inclusion_mean hs hr hp,inclusion_second hs hr hp]

theorem horvitz_thompson (hs : ∀ i, MeasurableSet (s i))
    (hr : ∀ i, μ.real (s i) = r i) (hp : ∀ i, 0 < r i) (hy : ∀ i, 0 ≤ y i) :
    design r y ≤ 2 * μ[(∑ i, contribution s r y i)^2] := by
  have hm (i) := included (μ := μ) (r := r) (y := y) hs i
  have hn (i) : 0 ≤ᵐ[μ] contribution s r y i := by
    exact Filter.Eventually.of_forall fun _ =>
      Set.indicator_nonneg (fun _ _ => div_nonneg (hy i) (hp i).le) _
  rw [← design_formula hs hr hp]
  exact (sharpened hm hn).trans ((sub_le_self _ (variance_nonneg _ _)).trans
    (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)))

variable {n : ℕ} [NeZero n]

def singleLaw (n : ℕ) : Measure (Fin n) := Measure.uniformOfFinset univ

instance : IsProbabilityMeasure (singleLaw n) := by
  constructor
  rw [singleLaw,Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,filter_true,card_univ,Fintype.card_fin]
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact ENNReal.div_self (by positivity) (by finiteness)

omit [NeZero n] in
lemma single_prob (i : Fin n) : (singleLaw n).real {i} = 1/(n:ℝ) := by
  simp [singleLaw,Measure.real,Measure.uniformOfFinset_apply_singleton,one_div]

def single (i : Fin n) := ({i} : Set (Fin n)).indicator (fun _ => (1:ℝ))

theorem sharp (n : ℕ) [NeZero n] :
    let μ := singleLaw n
    μ[(∑ i, single i)^2] = 1 ∧ independentMoment μ single = 2 - 1/(n:ℝ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsum : (∑ i : Fin n, single i) = fun _ => 1 := by
    funext x
    simp [single]
  constructor
  · simp [hsum]
  · let r (_ : Fin n) := 1/(n:ℝ)
    have hr (i : Fin n) : 0 < r i := by unfold r; positivity
    have h : contribution (fun i => {i}) r r = single := by
      funext i
      rw [contribution,single,div_self (hr i).ne']
    change independentMoment (singleLaw n) single = _
    rw [← h,design_formula (fun i => measurableSet_singleton i) single_prob hr]
    simp only [design,r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring

end SomeBounds.Decoupling.NonnegativeCopies
end
