import Mathlib

/-!
# Reflection at a first crossing

At the first crossing, either the original endpoint or its reflection
is large. The reflected path has the same first crossing, so the two
sets of endpoint events can be summed without a factor for time.
-/

noncomputable section
open MeasureTheory Set
open Finset (sum_le_sum)
open scoped Classical ENNReal Function
namespace SomeBounds.Decoupling.Reflection

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure Ω} {n : ℕ} {t : ℝ}

lemma either_large {x y z : E} (he : x + y = z + z) (h : t < ‖z‖) :
    t < ‖x‖ ∨ t < ‖y‖ := by
  by_contra! hle
  have ha := norm_add_le x y
  rw [he,← two_smul ℝ z,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ha
  linarith [hle.1,hle.2]

theorem maximal (Y : Fin n → Ω → E) (S : Ω → E) (T : Fin n → Ω → Ω)
    (ht : ∀ i, MeasurePreserving (T i) μ μ)
    (hy : ∀ i, Measurable (fun x => ‖Y i x‖)) (hs : Measurable (fun x => ‖S x‖))
    (hprefix : ∀ i j, j ≤ i → ∀ x, ‖Y j (T i x)‖ = ‖Y j x‖)
    (he : ∀ i x, S x + S (T i x) = Y i x + Y i x) :
    μ {x | ∃ i, t < ‖Y i x‖} ≤ 2 * μ {x | t < ‖S x‖} := by
  let B (i : Fin n) := {x | t < ‖Y i x‖}
  let A := disjointed B
  let U := {x | t < ‖S x‖}
  let C i := A i ∩ U
  have hm (i) : MeasurableSet (B i) := measurableSet_lt measurable_const (hy i)
  have hc (i) : MeasurableSet (C i) := by
    unfold C A
    rw [disjointed_eq_inter_compl]
    exact ((hm i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hm j).compl)).inter (measurableSet_lt measurable_const hs)
  have hd : Pairwise (Disjoint on C) := fun i j hij =>
    (disjoint_disjointed B hij).mono inter_subset_left inter_subset_left
  have same (i x) (hx : x ∈ A i) : T i x ∈ A i := by
    simp only [A,disjointed_eq_inter_compl,B,mem_inter_iff,Set.mem_ofPred_eq,mem_iInter,
      mem_compl_iff] at hx ⊢
    rw [hprefix i i le_rfl]
    exact ⟨hx.1,fun j hj => by rw [hprefix i j hj.le]; exact hx.2 j hj⟩
  have hbound (i) : μ (A i) ≤ 2 * μ (C i) := by
    have hsub : A i ⊆ C i ∪ (T i ⁻¹' C i) := by
      intro x hx
      rcases either_large (he i x) (show t < ‖Y i x‖ from disjointed_subset B i hx) with h|h
      · exact .inl ⟨hx,h⟩
      · exact .inr ⟨same i x hx,h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [(ht i).measure_preimage (hc i).nullMeasurableSet,two_mul]
  have hall : {x | ∃ i, t < ‖Y i x‖} = ⋃ i, A i := by
    rw [show (⋃ i, A i) = ⋃ i, B i from iUnion_disjointed]
    ext x
    simp [B]
  rw [hall]
  apply (measure_iUnion_fintype_le μ A).trans
  refine (sum_le_sum (fun i _ => hbound i)).trans ?_
  have hu := measure_iUnion (μ := μ) hd hc
  rw [tsum_fintype] at hu
  rw [← Finset.mul_sum,← hu]
  exact mul_le_mul_of_nonneg_left (measure_mono (Set.iUnion_subset fun _ => inter_subset_right)) (by positivity)

end SomeBounds.Decoupling.Reflection
end

/-!
# Lévy's two inequalities

For a partial sum, change the signs after the first crossing.
For one summand, change all the other signs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.Reflection

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ} {t : ℝ}

def flip (s : Finset (Fin n)) (x : Fin n → E) (j : Fin n) :=
  if j ∈ s then x j else -x j

lemma flip_sum (s : Finset (Fin n)) (x : Fin n → E) :
    (∑ j, x j) + ∑ j, flip s x j = (∑ j ∈ s, x j) + ∑ j ∈ s, x j := by
  rw [← sum_add_distrib,← sum_add_distrib]
  have hf : univ.filter (· ∈ s) = s := by ext; simp
  conv_rhs => rw [← hf,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s <;> simp [flip,hj]

variable [MeasurableSpace E] {P : Fin n → Measure E} [∀ i, IsProbabilityMeasure (P i)]

lemma flip_law (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i)) (s : Finset (Fin n)) :
    MeasurePreserving (flip s) (Measure.pi P) (Measure.pi P) := by
  apply measurePreserving_pi P P (f := fun i x => if i ∈ s then x else -x)
  intro i
  by_cases hi : i ∈ s
  · simp only [ite_eq_left hi]
    exact MeasurePreserving.id _
  · simp only [ite_eq_right hi]
    exact h i

variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]

theorem levy_partial (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i)) (t : ℝ) :
    Measure.pi P {x | ∃ i : Fin n, t < ‖∑ j ∈ Iic i, x j‖} ≤
      2 * Measure.pi P {x | t < ‖∑ j, x j‖} := by
  apply maximal (fun i (x : Fin n → E) => ∑ j ∈ Iic i, x j) (fun x => ∑ j, x j)
    (fun i => flip (Iic i)) (fun i => flip_law h _)
  · intro i; fun_prop
  · fun_prop
  · intro i j hj x
    congr 1
    exact sum_congr rfl fun k hk =>
      ite_eq_left (mem_Iic.mpr ((mem_Iic.mp hk).trans hj))
  · intro i x; exact flip_sum _ _

theorem levy_individual (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i)) (t : ℝ) :
    Measure.pi P {x | ∃ i, t < ‖x i‖} ≤ 2 * Measure.pi P {x | t < ‖∑ j, x j‖} := by
  apply maximal (fun i (x : Fin n → E) => x i) (fun x => ∑ j, x j)
    (fun i => flip {i}) (fun i => flip_law h _)
  · intro i; fun_prop
  · fun_prop
  · intro i j _ x
    unfold flip
    split <;> simp
  · intro i x; simpa using flip_sum {i} x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Fin n → Ω → E}

theorem levy (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hs : ∀ i, IdentDistrib (fun x => -(X i x)) (X i) μ μ) (t : ℝ) :
    μ {x | ∃ i : Fin n, t < ‖∑ j ∈ Iic i, X j x‖} ≤ 2 * μ {x | t < ‖∑ j, X j x‖} ∧
    μ {x | ∃ i, t < ‖X i x‖} ≤ 2 * μ {x | t < ‖∑ j, X j x‖} := by
  let P i := μ.map (X i)
  have hv (i) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  have hneg (i) : MeasurePreserving (fun x : E => -x) (P i) (P i) := by
    refine ⟨measurable_neg,?_⟩
    rw [show P i = μ.map (X i) from rfl,Measure.map_map measurable_neg (hm i)]
    exact (hs i).map_eq
  let F (x : Ω) (i : Fin n) := X i x
  have hp : MeasurePreserving F μ (Measure.pi P) :=
    ⟨measurable_pi_iff.mpr hm,hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)⟩
  have ht : MeasurableSet {x : Fin n → E | t < ‖∑ j, x j‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h₁ := levy_partial hneg t
  have h₂ := levy_individual hneg t
  rw [← hp.measure_preimage ht.nullMeasurableSet] at h₁ h₂
  exact ⟨(hp.measure_preimage_le _).trans h₁,(hp.measure_preimage_le _).trans h₂⟩

end SomeBounds.Decoupling.Reflection
end

/-!
# The future at the first large partial sum

The event of a first crossing at i depends only on the coordinates
through i. The remaining sum is independent of this event.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal Function
namespace SomeBounds.Decoupling.Reflection
variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

def above (a : ℝ) (i : Fin n) := {x : Fin n → E | a < ‖∑ j ∈ Iic i, x j‖}
def hit (a : ℝ) (i : Fin n) := disjointed (above (E := E) a) i
def rest (i : Fin n) := (Iic i)ᶜ
def large (s : Finset (Fin n)) (a : ℝ) := {x : Fin n → E | a < ‖∑ j ∈ s, x j‖}
def jump (u : ℝ) := {x : Fin n → E | ∃ i, u < ‖x i‖}

lemma hit_iff (a : ℝ) (i : Fin n) (x : Fin n → E) :
    x ∈ hit a i ↔ a < ‖∑ j ∈ Iic i, x j‖ ∧ ∀ j < i, ‖∑ k ∈ Iic j, x k‖ ≤ a := by
  simp [hit,disjointed_eq_inter_compl,above]

lemma hit_union (a : ℝ) :
    (⋃ i : Fin n, hit (E := E) a i) = {x | ∃ i, a < ‖∑ j ∈ Iic i, x j‖} := by
  unfold hit
  rw [iUnion_disjointed]
  ext x
  simp [above]

lemma previous {a : ℝ} (ha : 0 ≤ a) (i : Fin n) {x : Fin n → E} (hx : x ∈ hit a i) :
    ‖∑ j ∈ Iio i, x j‖ ≤ a := by
  rcases (Iio i).eq_empty_or_nonempty with he | he
  · simpa [he] using ha
  let j := (Iio i).max' he
  have hj : j < i := mem_Iio.mp (max'_mem _ he)
  have hI : Iio i = Iic j := by
    ext k
    exact ⟨fun hk => mem_Iic.mpr (le_max' _ _ hk),fun hk =>
      mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hj)⟩
  rw [hI]
  exact ((hit_iff a i x).mp hx).2 _ hj

lemma crossing {a u b : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    large (E := E) (univ : Finset (Fin n)) (a + u + b) ⊆
      jump u ∪ ⋃ i, (hit a i ∩ large (rest i) b) := by
  intro x hx
  change a + u + b < ‖∑ i, x i‖ at hx
  by_cases hj : x ∈ jump u
  · exact .inl hj
  have hhit : x ∈ ⋃ i, hit a i := by
    rw [hit_union]
    rcases n with _|n
    · simp at hx; linarith
    · refine ⟨Fin.last n,?_⟩
      rw [show Iic (Fin.last n) = univ by ext; simp [Fin.le_last]]
      linarith
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hhit
  refine .inr (Set.mem_iUnion.mpr ⟨i,hi,?_⟩)
  have h₁ := previous ha i hi
  have h₂ : ‖x i‖ ≤ u := le_of_not_gt fun ht => hj ⟨i,ht⟩
  have h₃ : ‖∑ j ∈ Iic i, x j‖ ≤ a + u := by
    rw [← insert_Iio,sum_insert (by simp)]
    exact (norm_add_le _ _).trans (by linarith)
  have h₄ := norm_add_le (∑ j ∈ Iic i, x j) (∑ j ∈ (Iic i)ᶜ, x j)
  rw [sum_add_sum_compl] at h₄
  change b < ‖∑ j ∈ (Iic i)ᶜ, x j‖
  linarith

def fill (s : Finset (Fin n)) (x : s → E) (j : Fin n) :=
  if h : j ∈ s then x ⟨j,h⟩ else 0

lemma fill_sum (s t : Finset (Fin n)) (h : t ⊆ s) (x : Fin n → E) :
    ∑ j ∈ t, fill s (fun k => x k) j = ∑ j ∈ t, x j :=
  sum_congr rfl fun j hj => by simp [fill,h hj]

lemma fill_hit (a : ℝ) (i : Fin n) (x : Fin n → E) :
    fill (Iic i) (fun j => x j) ∈ hit a i ↔ x ∈ hit a i := by
  rw [hit_iff,hit_iff,fill_sum _ _ (Subset.refl _)]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
    rw [fill_sum _ _ (Iic_subset_Iic.mpr hj.le)]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma hit_meas (a : ℝ) (i : Fin n) : MeasurableSet (hit (E := E) a i) := by
  have hm (j : Fin n) : MeasurableSet (above (E := E) a j) :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [hit,disjointed_eq_inter_compl]
  exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)

omit [BorelSpace E] [SecondCountableTopology E] in
lemma fill_meas (s : Finset (Fin n)) : Measurable (fill (E := E) s) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j ∈ s <;> simp only [fill,hj,↓reduceDIte] <;> fun_prop

variable (P : Fin n → Measure E) [∀ i, IsProbabilityMeasure (P i)]

lemma after_hit (i : Fin n) (a b : ℝ) :
    Measure.pi P (hit a i ∩ large (rest i) b) =
      Measure.pi P (hit a i) * Measure.pi P (large (rest i) b) := by
  have hi : iIndepFun (fun j (x : Fin n → E) => x j) (Measure.pi P) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hind := hi.indepFun_finset (Iic i) (rest i) disjoint_compl_right
    (fun j => measurable_pi_apply j)
  have hu : MeasurableSet (large (E := E) (rest i) b) :=
    measurableSet_lt measurable_const (by fun_prop)
  have hh := hind.measure_inter_preimage_eq_mul _ _
    ((hit_meas a i).preimage (fill_meas _)) (hu.preimage (fill_meas _))
  have h₁ : (fun (x : Fin n → E) (j : Iic i) => x j) ⁻¹' (fill (Iic i) ⁻¹' hit a i) = hit a i :=
    Set.ext (fill_hit a i)
  have h₂ : (fun (x : Fin n → E) (j : rest i) => x j) ⁻¹'
      (fill (rest i) ⁻¹' large (rest i) b) = large (rest i) b := by
    ext x
    simp only [Set.mem_preimage,large,Set.mem_ofPred_eq,fill_sum _ _ (Subset.refl _)]
  rwa [h₁,h₂] at hh

end SomeBounds.Decoupling.Reflection
end

/-!
# The Hoffmann–Jørgensen large-jump inequality

After crossing a with jump at most u, the path has norm at most a+u.
To finish above a+u+b the remaining sum must have norm greater than b.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal Function
namespace SomeBounds.Decoupling.Reflection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
  {P : Fin n → Measure E} [∀ i, IsProbabilityMeasure (P i)]

local notation "Q" => Measure.pi P

omit [BorelSpace E] [SecondCountableTopology E] in
lemma subset_tail (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i))
    (s : Finset (Fin n)) (t : ℝ) : Q (large s t) ≤ 2 * Q (large univ t) := by
  have hs : large (E := E) s t ⊆ large univ t ∪ flip s ⁻¹' large univ t :=
    fun x hx => either_large (flip_sum s x) hx
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add le_rfl ((flip_law h s).measure_preimage_le _)

theorem large_jump (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i))
    {a u b : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    Q (large univ (a+u+b)) ≤ Q (jump u) + 4 * Q (large univ a) * Q (large univ b) := by
  refine (measure_mono (crossing ha hu hb)).trans ((measure_union_le _ _).trans ?_)
  apply add_le_add le_rfl
  apply (measure_iUnion_fintype_le Q _).trans
  have hd : Pairwise (Disjoint on (hit (E := E) (n := n) a)) := disjoint_disjointed _
  have he := measure_iUnion (μ := Q) hd (hit_meas a)
  rw [tsum_fintype] at he
  have ha' : ∑ i, Q (hit a i) ≤ 2 * Q (large univ a) := by
    rw [← he,hit_union]
    exact levy_partial h _
  calc
    _ ≤ ∑ i : Fin n, Q (hit a i) * (2 * Q (large univ b)) := by
      refine sum_le_sum fun i _ => ?_
      rw [after_hit]
      exact mul_le_mul_of_nonneg_left (subset_tail h _ _) (by positivity)
    _ ≤ (2 * Q (large univ a)) * (2 * Q (large univ b)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ha' (by positivity)
    _ = _ := by ring

end SomeBounds.Decoupling.Reflection
end

/-!
# Integrating the large-jump bound

Use the layer-cake identity on the powers themselves. This works
unchanged for every positive real moment order.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.Reflection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X M : Ω → ℝ} {a p : ℝ} {c : ℝ≥0∞}

lemma tail_meas (μ : Measure Ω) (f : Ω → ℝ) :
    Measurable (fun t : ℝ => μ {x | t < f x}) :=
  Antitone.measurable fun _ _ h => measure_mono fun _ hx => h.trans_lt hx

omit [IsProbabilityMeasure μ] in
lemma integrated {F G H L : Ω → ℝ}
    (hf : Integrable F μ) (hg : Integrable G μ) (hh : Integrable H μ) (hl : Integrable L μ)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (hH : ∀ x, 0 ≤ H x) (hL : ∀ x, 0 ≤ L x)
    (hc : c ≠ ∞)
    (ht : ∀ t : ℝ, 0 < t → μ {x | t < F x} ≤
      μ {x | t < G x} + μ {x | t < H x} + c * μ {x | t < L x}) :
    (∫ x, F x ∂μ) ≤ (∫ x, G x ∂μ) + (∫ x, H x ∂μ) + c.toReal * ∫ x, L x ∂μ := by
  have he (U : Ω → ℝ) (hi : Integrable U μ) (hn : ∀ x, 0 ≤ U x) :
      ENNReal.ofReal (∫ x, U x ∂μ) = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < U x} := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hn) hi.aemeasurable
  have hg₀ := integral_nonneg (μ := μ) hG
  have hh₀ := integral_nonneg (μ := μ) hH
  have hl₀ := integral_nonneg (μ := μ) hL
  have hGH : Measurable (fun t : ℝ => μ {x | t < G x} + μ {x | t < H x}) :=
    (tail_meas μ G).add (tail_meas μ H)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add hg₀ hh₀,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc,
    he F hf hF,he G hg hG,he H hh hH,he L hl hL,
    ← lintegral_add_left (tail_meas μ G),← lintegral_const_mul _ (tail_meas μ L),
    ← lintegral_add_left hGH]
  exact setLIntegral_mono' measurableSet_Ioi ht

omit [IsProbabilityMeasure μ] in
lemma power_tails (hx : ∀ x, 0 ≤ X x) (hm : ∀ x, 0 ≤ M x) (ha : 0 ≤ a) (hp : 0 < p)
    (ht : ∀ t, a ≤ t → μ {x | 3*t < X x} ≤ μ {x | t < M x} + c * μ {x | t < X x})
    (u : ℝ) (hu : 0 < u) :
    μ {x | u < (X x / 3)^p} ≤
      μ { _x : Ω | u < a^p} + μ {x | u < M x ^ p} + c * μ {x | u < X x ^ p} := by
  let t := u ^ p⁻¹
  have hn : 0 ≤ t := Real.rpow_nonneg hu.le _
  have eq (r : ℝ) (hr : 0 ≤ r) : u < r^p ↔ t < r := by
    rw [← Real.rpow_lt_rpow_iff hn hr hp]
    exact iff_of_eq (by rw [show t = u ^ p⁻¹ from rfl, Real.rpow_inv_rpow hu.le hp.ne'])
  by_cases h : t < a
  · have he : {_x : Ω | u < a^p} = univ := by ext x; simp [(eq a ha).mpr h]
    rw [he]
    exact (measure_mono (subset_univ _)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · have h₁ : {x | u < (X x / 3)^p} = {x | 3*t < X x} := by
      ext x
      simp only [mem_ofPred_eq,eq _ (div_nonneg (hx x) (by norm_num : (0:ℝ) ≤ 3)),
        lt_div_iff₀ (by norm_num : (0:ℝ) < 3),mul_comm t]
    have h₂ : {x | u < M x ^ p} = {x | t < M x} := Set.ext fun x => eq _ (hm x)
    have h₃ : {x | u < X x ^ p} = {x | t < X x} := Set.ext fun x => eq _ (hx x)
    rw [h₁,h₂,h₃,add_assoc]
    exact (ht _ (not_lt.mp h)).trans (le_add_of_nonneg_left (by positivity))

theorem quantile (hx : ∀ x, 0 ≤ X x) (hm : ∀ x, 0 ≤ M x) (ha : 0 ≤ a) (hp : 0 < p)
    (ix : Integrable (fun x => X x ^ p) μ) (im : Integrable (fun x => M x ^ p) μ)
    (hc : c ≠ ∞) (hsmall : 3^p * c.toReal ≤ 1/2)
    (ht : ∀ t, a ≤ t → μ {x | 3*t < X x} ≤ μ {x | t < M x} + c * μ {x | t < X x}) :
    (∫ x, X x ^ p ∂μ) ≤ 2 * 3^p * (a^p + ∫ x, M x ^ p ∂μ) := by
  have hd (x) : (X x / 3)^p = X x ^ p / 3^p := Real.div_rpow (hx x) (by norm_num) p
  have hi : Integrable (fun x => (X x / 3)^p) μ := by
    simp_rw [hd]
    exact ix.div_const _
  have h := integrated hi (integrable_const (a^p)) im ix
    (fun x => rpow_nonneg (div_nonneg (hx x) (by norm_num : (0:ℝ) ≤ 3)) _)
    (fun _ => rpow_nonneg ha _) (fun x => rpow_nonneg (hm x) _)
    (fun x => rpow_nonneg (hx x) _) hc (power_tails hx hm ha hp ht)
  simp_rw [hd] at h
  rw [integral_div,integral_const,probReal_univ,one_smul,div_le_iff₀ (by positivity)] at h
  have h0 : 0 ≤ ∫ x, X x ^ p ∂μ := integral_nonneg fun x => rpow_nonneg (hx x) _
  linarith only [h,mul_le_mul_of_nonneg_right hsmall h0]

end SomeBounds.Decoupling.Reflection
end

/-!
# A quantile and the largest summand control the moment

The envelope can equal the largest summand norm on each path.
For sign sums it can be chosen constant.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.Reflection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {n : ℕ} {P : Fin n → Measure E}
  [∀ i, IsProbabilityMeasure (P i)] {p a : ℝ}

local notation "Q" => Measure.pi P

def terminal (x : Fin n → E) := ‖∑ i, x i‖

omit [NormedSpace ℝ E] [∀ i, IsProbabilityMeasure (P i)] in
lemma int_terminal (hp : 0 < p) {M : (Fin n → E) → ℝ} (hm : ∀ x, 0 ≤ M x)
    (henv : ∀ᵐ x ∂Q, ∀ i, ‖x i‖ ≤ M x)
    (im : Integrable (fun x => M x ^ p) Q) :
    Integrable (fun x => terminal x ^ p) Q := by
  apply (im.const_mul ((n:ℝ)^p)).mono'
  · unfold terminal; fun_prop
  filter_upwards [henv] with x hx
  have hsum : terminal x ≤ n * M x := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => hx i))
  have ht : 0 ≤ terminal x := norm_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht p),
    ← Real.mul_rpow (Nat.cast_nonneg _) (hm _)]
  exact Real.rpow_le_rpow ht hsum hp.le

theorem hoffmann (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i))
    (hp : 0 < p) (ha : 0 ≤ a) (hq : 8 * 3^p * (Measure.pi P).real (large univ a) ≤ 1)
    {M : (Fin n → E) → ℝ} (hm : ∀ x, 0 ≤ M x)
    (henv : ∀ᵐ x ∂Q, ∀ i, ‖x i‖ ≤ M x)
    (im : Integrable (fun x => M x ^ p) Q) :
    (∫ x, terminal x ^ p ∂Q) ≤ 2 * 3^p * (a^p + ∫ x, M x ^ p ∂Q) := by
  let c := 4 * Q (large univ a)
  have hc : c ≠ ∞ := by unfold c; finiteness
  have hsmall : 3^p * c.toReal ≤ 1/2 := by
    unfold c
    rw [ENNReal.toReal_mul,← Measure.real]
    norm_num
    linarith
  apply quantile (fun _ => norm_nonneg _) hm ha hp (int_terminal hp hm henv im) im hc hsmall
  intro t ht
  have ht₀ := ha.trans ht
  have hj : Q (jump t) ≤ Q {x | t < M x} := by
    apply measure_mono_ae
    filter_upwards [henv] with x hx
    rintro ⟨i,hi⟩
    exact lt_of_lt_of_le hi (hx i)
  have hsub : {x | 3*t < terminal x} ⊆ large (E := E) (univ : Finset (Fin n)) (a+t+t) :=
    fun _ hx => lt_of_le_of_lt (by linarith : a+t+t ≤ 3*t) hx
  exact (measure_mono hsub).trans ((large_jump h ha ht₀ ht₀).trans (add_le_add hj le_rfl))

end SomeBounds.Decoupling.Reflection
end

/-!
# Khinchin–Kahane from the quantile bound

For independent symmetric terms of deterministic lengths, a quantile
of the norm of the sum bounds every length by Lévy's inequality.
Markov's inequality at a different order then compares the moments.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.Reflection
variable {q p a K : ℝ}

lemma quantile_of_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hq : 0 < q) (hK : 0 < K) (hi : Integrable (fun x => f x ^ q) μ) :
    K * μ.real {x | (K * ∫ y, f y ^ q ∂μ) ^ q⁻¹ < f x} ≤ 1 := by
  let m := ∫ y, f y ^ q ∂μ
  have hf (x) : 0 ≤ f x ^ q := Real.rpow_nonneg (hn _) _
  have hm : 0 ≤ m := integral_nonneg hf
  rcases hm.eq_or_lt with h | h
  · have he := (integral_eq_zero_iff_of_nonneg hf hi).mp h.symm
    have hz : μ {x | (K*m)^q⁻¹ < f x} = 0 := by
      apply measure_mono_null (t := {x | ¬ f x ^ q = 0}) _ (ae_iff.mp he)
      exact fun x hx => (Real.rpow_pos_of_pos ((Real.rpow_nonneg (mul_nonneg hK.le hm) _).trans_lt
        (show (K*m)^q⁻¹ < f x from hx)) q).ne'
    change K * μ.real {x | (K*m)^q⁻¹ < f x} ≤ 1
    rw [Measure.real,hz,ENNReal.toReal_zero,mul_zero]
    exact zero_le_one
  · have hs : {x | (K*m)^q⁻¹ < f x} ⊆ {x | K*m ≤ f x ^ q} := by
      intro x hx
      exact (Real.rpow_inv_le_iff_of_pos (by positivity) (hn x) hq).mp
        (show (K*m)^q⁻¹ < f x from hx).le
    have hb := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hs)
      (mul_nonneg hK.le hm)).trans (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall hf) hi (K*m))
    change K * μ.real {x | (K*m)^q⁻¹ < f x} ≤ 1
    apply le_of_mul_le_mul_left _ h
    rw [mul_one,← mul_assoc,mul_comm m]
    exact hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {n : ℕ} {P : Fin n → Measure E}
    [∀ i, IsProbabilityMeasure (P i)]

local notation "Q" => Measure.pi P

lemma lengths_le (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i))
    {r : Fin n → ℝ} (hr : ∀ i, ∀ᵐ x ∂Q, ‖x i‖ = r i)
    (ht : 2 * (Measure.pi P).real (large univ a) < 1) : ∀ i, r i ≤ a := by
  intro i
  by_contra! hi
  have h₁ : Q Set.univ ≤ Q (jump a) := by
    apply measure_mono_ae
    filter_upwards [hr i] with x hx
    exact fun _ => ⟨i,by rwa [hx]⟩
  have h₂ := h₁.trans (levy_individual h a)
  rw [measure_univ] at h₂
  have h₃ := ENNReal.toReal_mono (by finiteness) h₂
  rw [ENNReal.toReal_one,ENNReal.toReal_mul,← Measure.real] at h₃
  norm_num at h₃
  exact ht.not_ge h₃

theorem compare_moments (h : ∀ i, MeasurePreserving (fun x : E => -x) (P i) (P i))
    {r : Fin n → ℝ} (hr : ∀ i, ∀ᵐ x ∂Q, ‖x i‖ = r i)
    (hp : 0 < p) (hq : 0 < q) :
    (∫ x, terminal x ^ p ∂Q) ≤
      4 * 3^p * ((8 * 3^p * ∫ x, terminal x ^ q ∂Q) ^ q⁻¹)^p := by
  let K := 8 * (3:ℝ)^p
  have hK : 0 < K := by unfold K; positivity
  have hall := ae_all_iff.mpr hr
  let b := ∑ i, |r i|
  have hb : 0 ≤ b := sum_nonneg fun _ _ => abs_nonneg _
  have hx : ∀ᵐ x ∂Q, ∀ i, ‖x i‖ ≤ b := by
    filter_upwards [hall] with x hx i
    rw [hx i]
    exact (le_abs_self _).trans (single_le_sum (f := fun j => |r j|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  have hi := int_terminal hq (M := fun _ => b) (fun _ => hb) hx (integrable_const _)
  let a := (K * ∫ x, terminal x ^ q ∂Q) ^ q⁻¹
  have ha : 0 ≤ a := rpow_nonneg (mul_nonneg hK.le
    (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _)) _
  have ht : K * (Measure.pi P).real (large univ a) ≤ 1 :=
    quantile_of_moment terminal (fun _ => norm_nonneg _) hq hK hi
  have hsmall : 2 * (Measure.pi P).real (large univ a) < 1 := by
    have hK' : 8 ≤ K := le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow (by norm_num) hp.le)
    linarith [mul_le_mul_of_nonneg_right hK' (measureReal_nonneg (μ := Q) (s := large univ a))]
  have hm := lengths_le h hr hsmall
  have ha' : ∀ᵐ x ∂Q, ∀ i, ‖x i‖ ≤ a := by
    filter_upwards [hall] with x hx i
    exact (hx i).le.trans (hm i)
  have hu := hoffmann h hp ha ht (M := fun _ => a) (fun _ => ha) ha' (integrable_const _)
  rw [integral_const,probReal_univ,one_smul] at hu
  refine hu.trans_eq ?_
  change _ = 4 * 3^p * a^p
  ring

end SomeBounds.Decoupling.Reflection
end

/-!
# Sign sums

The product measure gives each summand the two values vᵢ and −vᵢ
with equal weight. The comparison holds for all positive real orders.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SomeBounds.Decoupling.Reflection

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {n : ℕ} {p q : ℝ}

def signedLaw (v : E) : Measure E :=
  (1/2 : ℝ≥0∞) • (Measure.dirac v + Measure.dirac (-v))

instance (v : E) : IsProbabilityMeasure (signedLaw v) := by
  constructor
  change (1/2 : ℝ≥0∞) * (Measure.dirac v Set.univ + Measure.dirac (-v) Set.univ) = 1
  rw [measure_univ,measure_univ,one_add_one_eq_two]
  exact ENNReal.div_mul_cancel (by norm_num) (by finiteness)

variable [BorelSpace E]

lemma signed_symm (v : E) :
    MeasurePreserving (fun x : E => -x) (signedLaw v) (signedLaw v) := by
  refine ⟨measurable_neg,?_⟩
  rw [signedLaw,Measure.map_smul,Measure.map_add _ _ measurable_neg,
    Measure.map_dirac' measurable_neg,Measure.map_dirac' measurable_neg,neg_neg,add_comm]
  exact measurable_neg.aemeasurable

lemma signed_norm (v : E) : ∀ᵐ x ∂signedLaw v, ‖x‖ = ‖v‖ := by
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  simp

variable [NormedSpace ℝ E] [SecondCountableTopology E]

theorem kahane (v : Fin n → E) (hp : 0 < p) (hq : 0 < q) :
    let μ := Measure.pi (fun i => signedLaw (v i))
    (∫ x, ‖∑ i, x i‖ ^ p ∂μ) ≤
      4 * 3^p * ((8 * 3^p * ∫ x, ‖∑ i, x i‖ ^ q ∂μ) ^ q⁻¹)^p := by
  let P (i) := signedLaw (v i)
  have hr (i) : ∀ᵐ x ∂Measure.pi P, ‖x i‖ = ‖v i‖ :=
    (measurePreserving_eval P i).quasiMeasurePreserving.ae (signed_norm (v i))
  exact compare_moments (fun i => signed_symm (v i)) hr hp hq

end SomeBounds.Decoupling.Reflection
end
