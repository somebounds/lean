import SomeBounds.Stochastic.ItoIntegral
import SomeBounds.Concentration.UnequalRowSymmetrization

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace StoppedClockChaining
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! # Maximal inequalities under a sample clock

`part1`, `part2` and `part3` use the same deterministic nets. At each
refinement we assign one parent to each finer center. On a finite prefix
the remaining approximation error goes to zero in mean. The countable
result follows by monotone convergence.

The covering function is only
required to be antitone on positive radii. All entropy integrals used for
bounds are finite, and every countable maximum in the chaining argument
is bounded almost surely. -/

/-- Two-sided exponential moment bound with variance proxy q. -/
def SG (P : Measure Ω) (X : Ω → ℝ) (q : ℝ) : Prop :=
  ∀ l : ℝ, Integrable (fun ω => exp (l * X ω)) P ∧
    (∫ ω, exp (l * X ω) ∂P) ≤ exp (l^2 * q / 2)

omit [IsProbabilityMeasure P] in
lemma SG.mono {X : Ω → ℝ} {q q' : ℝ} (h : SG P X q) (le : q ≤ q') : SG P X q' :=
  fun l => ⟨(h l).1, (h l).2.trans (exp_le_exp.mpr (by gcongr))⟩

omit [IsProbabilityMeasure P] in
lemma SG.congr {X Y : Ω → ℝ} {q : ℝ} (h : SG P X q) (he : X =ᵐ[P] Y) : SG P Y q := by
  intro l
  have e : (fun ω => exp (l * X ω)) =ᵐ[P] (fun ω => exp (l * Y ω)) :=
    he.mono fun _ hw => by simp only [hw]
  exact ⟨(h l).1.congr e, (integral_congr_ae e).symm.le.trans (h l).2⟩

omit [IsProbabilityMeasure P] in
lemma SG.integrable {X : Ω → ℝ} {q : ℝ} (h : SG P X q) : Integrable X P := by
  have h₁ : Integrable (fun ω => exp (X ω)) P := by simpa using (h 1).1
  have h₂ : Integrable (fun ω => exp (-X ω)) P := by simpa using (h (-1)).1
  apply (h₁.add h₂).mono'
  · simpa using h₁.aemeasurable.log.aestronglyMeasurable
  · refine ae_of_all _ fun ω => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [exp_pos (X ω), exp_pos (-X ω),
      Real.add_one_le_exp (X ω), Real.add_one_le_exp (-X ω)]

def peak {ι : Type*} (X : ι → Ω → ℝ) (ω : Ω) := ⨆ i, |X i ω|

section Finite
variable {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ}

omit [MeasurableSpace Ω] [Nonempty ι] in
lemma peak_ge (X : ι → Ω → ℝ) (i : ι) (ω : Ω) : |X i ω| ≤ peak X ω :=
  le_ciSup (f := fun j => |X j ω|) (finite_range _).bddAbove i

omit [IsProbabilityMeasure P] in
lemma peak_int (h : ∀ i, Integrable (X i) P) : Integrable (peak X) P := by
  apply (integrable_finsetSum Finset.univ fun i _ => (h i).abs).mono'
  · exact (AEMeasurable.iSup fun i => (h i).abs.aemeasurable).aestronglyMeasurable
  · refine ae_of_all _ fun ω => ?_
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |X i ω|)
    rw [peak, ← hi, Real.norm_eq_abs, abs_abs]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (X j ω)) (Finset.mem_univ i)

private lemma exp_mean_le {Y Z : Ω → ℝ} (hy : Integrable Y P) (hz : Integrable Z P)
    (h : ∀ᵐ ω ∂P, exp (Y ω) ≤ Z ω) : exp (∫ ω, Y ω ∂P) ≤ ∫ ω, Z ω ∂P := by
  let a := ∫ ω, Y ω ∂P
  have ht : ∀ᵐ ω ∂P, exp a * (Y ω - a + 1) ≤ Z ω := by
    filter_upwards [h] with ω hw
    refine le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Y ω - a))
      (exp_pos a).le) ?_
    rw [← exp_add, show a + (Y ω - a) = Y ω by ring]
    exact hw
  have hh := integral_mono_ae (((hy.sub (integrable_const a)).add (integrable_const 1)).const_mul
    (exp a)) hz ht
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  rw [integral_const_mul, integral_add (show Integrable (fun ω => Y ω - a) P from
    hy.sub (integrable_const a)) (integrable_const _),
    integral_sub hy (integrable_const _)] at hh
  simpa [a] using hh

private lemma peak_exp {q l : ℝ} (h : ∀ i, SG P (X i) q) :
    exp (l * ∫ ω, peak X ω ∂P) ≤
      2 * (Fintype.card ι : ℝ) * exp (l^2 * q / 2) := by
  let f (i : ι) (ω : Ω) := exp (l * X i ω) + exp (-l * X i ω)
  have hi (i) : Integrable (f i) P := ((h i l).1).add ((h i (-l)).1)
  rw [← integral_const_mul]
  refine (exp_mean_le ((peak_int fun i => (h i).integrable).const_mul l)
    (integrable_finsetSum Finset.univ fun i _ => hi i) ?_).trans ?_
  · refine ae_of_all _ fun ω => ?_
    obtain ⟨i,he⟩ := exists_eq_ciSup_of_finite (f := fun i => |X i ω|)
    refine le_trans (b := f i ω) ?_ (Finset.single_le_sum
      (f := fun j => f j ω) (fun j _ => by unfold f; positivity) (Finset.mem_univ i))
    rw [peak, ← he]
    unfold f
    rcases le_total 0 (X i ω) with hx | hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
  · rw [integral_finsetSum _ fun i _ => hi i]
    calc
      _ ≤ ∑ _i : ι, (exp (l^2 * q / 2) + exp (l^2 * q / 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold f
        rw [integral_add (h i l).1 (h i (-l)).1]
        exact add_le_add (h i l).2 (by simpa only [neg_sq] using (h i (-l)).2)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma peak_bound {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, SG P (X i) (s^2)) :
    (∫ ω, peak X ω ∂P) ≤ s * √(2 * log (2 * Fintype.card ι)) := by
  let c : ℝ := 2 * Fintype.card ι
  have hc : 1 < c := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
    unfold c; linarith
  let z := √(2 * log c)
  have hz : 0 < z := sqrt_pos.2 (by linarith [log_pos hc])
  have hz2 : z^2 = 2 * log c := sq_sqrt (by linarith [log_pos hc])
  suffices h' : ∀ u : ℝ, s < u → (∫ ω, peak X ω ∂P) ≤ u * z by
    change _ ≤ s * z
    by_contra! bad
    let y := ∫ ω, peak X ω ∂P
    have hy : s < y / z := (lt_div_iff₀ hz).2 bad
    have hmid := h' ((s + y / z) / 2) (by linarith)
    exact (show (s + y / z) / 2 * z < y from
      (lt_div_iff₀ hz).mp (by linarith)).not_ge hmid
  intro u hu
  have hu' := hs.trans_lt hu
  have H := peak_exp (l := z/u) fun i => (h i).mono (show s^2 ≤ u^2 by gcongr)
  change exp _ ≤ c * exp _ at H
  rw [← exp_log (show 0 < c by linarith), ← exp_add, exp_le_exp] at H
  apply le_of_mul_le_mul_left _ (div_pos hz hu')
  refine H.trans (le_of_eq ?_)
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hu'.ne'), ← mul_assoc, div_mul_cancel₀ _ hu'.ne']
  nlinarith
end Finite


/-- A radius witness can be used in place of the value of the distance. -/
structure Nets (D : ℕ → ℕ → ℝ → Prop) (N : ℝ → ℕ) where
  positive : ∀ u, 0 < u → 0 < N u
  anti : AntitoneOn N (Ioi 0)
  center : ∀ u, Fin (N u) → ℕ
  index : ∀ u, 0 < u → ℕ → Fin (N u)
  covers : ∀ u hu i, D i (center u (index u hu i)) u

def height (N : ℝ → ℕ) (u : ℝ) := √(log (2 * N u))
def area (N : ℝ → ℕ) (u : ℝ) := ∫ t in Ioc 0 u, height N t
def baseCost (N : ℝ → ℕ) (u : ℝ) := √(2 * log (2 * N u))
def cost (N : ℝ → ℕ) (u a b : ℝ) := a * baseCost N u + 12 * b * area N (u/2)

variable {D : ℕ → ℕ → ℝ → Prop} {N : ℝ → ℕ} {u a b : ℝ}

lemma area_nonneg (N : ℝ → ℕ) (u : ℝ) : 0 ≤ area N u :=
  integral_nonneg fun _ => sqrt_nonneg _

lemma Nets.step (C : Nets D N) (hu : 0 < u) (hi : IntegrableOn (height N) (Ioc 0 u)) :
    area N (u/2) + u/2 * height N u ≤ area N u := by
  have h0 : 0 < u/2 := by positivity
  have h1 : u/2 ≤ u := by linarith
  have ha := hi.mono_set (Ioc_subset_Ioc le_rfl h1)
  have hb := hi.mono_set (Ioc_subset_Ioc h0.le le_rfl)
  have add := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc ha hb
  rw [Ioc_union_Ioc_eq_Ioc h0.le h1] at add
  unfold area
  rw [add]
  refine add_le_add le_rfl ?_
  have h : (∫ _t in Ioc (u/2) u, height N u) ≤ ∫ t in Ioc (u/2) u, height N t := by
    refine integral_mono_ae (integrableOn_const (by simp)) hb ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have ht' := h0.trans ht.1
    apply sqrt_le_sqrt
    apply log_le_log (by have := C.positive u hu; positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (C.anti ht' hu ht.2)) (by norm_num)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h1] at h
  rwa [show u - u/2 = u/2 by ring] at h

lemma Nets.cost_le (C : Nets D N) (hu : 0 < u) (hb : 0 ≤ b)
    (hi : IntegrableOn (height N) (Ioc 0 u)) :
    cost N u (b*u) b ≤ 12 * b * area N u := by
  have hc : baseCost N u ≤ 6 * height N u := by
    unfold baseCost height
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
    norm_num [Real.sqrt_le_iff]
  have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg hb hu.le)
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (C.step hu hi) (show 0 ≤ 12*b by positivity)]

section Chain
variable {S : ℕ → Ω → ℝ}
def Increments (P : Measure Ω) (D : ℕ → ℕ → ℝ → Prop) (S : ℕ → Ω → ℝ) (b : ℝ) :=
  ∀ i j r, 0 < r → D i j r → SG P (fun ω => S i ω - S j ω) ((b*r)^2)

private def Approx (P : Measure Ω) (S : ℕ → Ω → ℝ) (C : Nets D N) (b L v : ℝ) : Prop :=
  ∃ Y : Ω → ℝ, Integrable Y P ∧ (∀ i ω, |S (C.center v i) ω| ≤ Y ω) ∧
    (∫ ω, Y ω ∂P) + 12*b*area N (v/2) ≤ L

private lemma refine_approx (C : Nets D N) (hu : 0 < u) (hb : 0 ≤ b)
    (hi : IntegrableOn (height N) (Ioc 0 u)) (hS : Increments P D S b)
    {L : ℝ} (ha : Approx P S C b L u) :
    Approx P S C b L (u/2) := by
  have hv : 0 < u/2 := by positivity
  have : NeZero (N (u/2)) := ⟨(C.positive _ hv).ne'⟩
  obtain ⟨Y,hY,hp,hL⟩ := ha
  let j (i) := C.index u hu (C.center (u/2) i)
  let X (i) (ω : Ω) := S (C.center (u/2) i) ω - S (C.center u (j i)) ω
  have hx (i) : SG P (X i) ((b * u)^2) := hS _ _ _ hu (C.covers _ hu _)
  have hxi := peak_int fun i => (hx i).integrable
  refine ⟨fun ω => Y ω + peak X ω, hY.add hxi, ?_, ?_⟩
  · intro i ω
    calc
      _ = |S (C.center u (j i)) ω + X i ω| := by unfold X; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hp _ _) (peak_ge X i ω))
  · rw [integral_add hY hxi]
    have hmax := peak_bound (show 0 ≤ b * u by positivity) hx
    rw [Fintype.card_fin, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hmax
    have hmax' : (∫ ω, peak X ω ∂P) ≤ b*u*(3 * height N (u/2)) := by
      refine hmax.trans ?_
      unfold height
      gcongr
      norm_num [Real.sqrt_le_iff]
    have hstep := C.step hv (hi.mono_set (Ioc_subset_Ioc le_rfl (by linarith)))
    linarith [mul_le_mul_of_nonneg_left hstep (show 0 ≤ 12*b by positivity)]

private lemma finite_chain (C : Nets D N) (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : IntegrableOn (height N) (Ioc 0 u)) (hS : Increments P D S b)
    (h0 : ∀ i, SG P (S (C.center u i)) (a^2)) (k : ℕ) :
    Integrable (peak (fun i : Fin (k+1) => S i.val)) P ∧
    (∫ ω, peak (fun i : Fin (k+1) => S i.val) ω ∂P) ≤ cost N u a b := by
  have : NeZero (N u) := ⟨(C.positive _ hu).ne'⟩
  have hs (i) : Integrable (S i) P := by
    have h := (hS _ _ _ hu (C.covers u hu i)).integrable.add
      (h0 (C.index u hu i)).integrable
    simpa [Pi.add_def] using h
  have hp := peak_int (fun i : Fin (k+1) => hs i.val)
  refine ⟨hp, ?_⟩
  let r (m : ℕ) := u * (1/2 : ℝ)^m
  have hr (m) : 0 < r m := by unfold r; positivity
  have hl (m) : r m ≤ u := mul_le_of_le_one_right hu.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have H (m) : Approx P S C b (cost N u a b) (r m) := by
    induction m with
    | zero =>
      simp only [r, pow_zero, mul_one]
      refine ⟨_, peak_int (fun i => (h0 i).integrable), peak_ge _, ?_⟩
      have hx := peak_bound ha h0
      rw [Fintype.card_fin] at hx
      exact add_le_add hx le_rfl
    | succ m ih =>
      rw [show r (m+1) = r m / 2 by unfold r; rw [pow_succ]; ring]
      exact refine_approx C (hr m) hb (hi.mono_set (Ioc_subset_Ioc le_rfl (hl m))) hS ih
  let c := √(2 * log (2 * (Fintype.card (Fin (k+1)) : ℝ)))
  have lim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_const_nhds (x := u)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have lim' : Tendsto (fun m => cost N u a b + b * r m * c) atTop (𝓝 (cost N u a b)) := by
    simpa using (tendsto_const_nhds (x := cost N u a b)).add
      (((tendsto_const_nhds (x := b)).mul lim).mul (tendsto_const_nhds (x := c)))
  refine ge_of_tendsto lim' (Eventually.of_forall ?_)
  intro m
  obtain ⟨Y,hY,hy,hL⟩ := H m
  let j (i : Fin (k+1)) := C.index (r m) (hr m) i.val
  let X (i : Fin (k+1)) (ω : Ω) := S i.val ω - S (C.center (r m) (j i)) ω
  have hx (i) : SG P (X i) ((b * r m)^2) := hS _ _ _ (hr m) (C.covers _ _ _)
  have hxi := peak_int fun i => (hx i).integrable
  refine (integral_mono hp (hY.add hxi) (fun ω => ciSup_le fun i => ?_)).trans ?_
  · calc
      _ = |S (C.center (r m) (j i)) ω + X i ω| := by unfold X; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hy _ _) (peak_ge X i ω))
  · simp only [Pi.add_apply]
    rw [integral_add hY hxi]
    exact add_le_add ((le_add_of_nonneg_right (mul_nonneg (by positivity)
      (area_nonneg N (r m / 2)))).trans hL) (peak_bound (mul_nonneg hb (hr m).le) hx)

omit [IsProbabilityMeasure P] in
private lemma countable_peak (hs : ∀ i, Integrable (S i) P) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ k : ℕ, Integrable (peak (fun i : Fin (k+1) => S i.val)) P ∧
      (∫ ω, peak (fun i : Fin (k+1) => S i.val) ω ∂P) ≤ L) :
    (∀ᵐ ω ∂P, BddAbove (range fun i => |S i ω|)) ∧
    Integrable (peak S) P ∧ (∫ ω, peak S ω ∂P) ≤ L := by
  let f (k : ℕ) := peak (fun i : Fin (k+1) => S i.val)
  have hn (k ω) : 0 ≤ f k ω :=
    (abs_nonneg _).trans (peak_ge (fun i : Fin (k+1) => S i.val) 0 ω)
  let g (k : ℕ) (ω : Ω) := ENNReal.ofReal (f k ω)
  have hm (k) : AEMeasurable (g k) P := (h k).1.aemeasurable.ennreal_ofReal
  have hmono : Monotone g := by
    intro k l hkl ω
    apply ENNReal.ofReal_le_ofReal
    refine ciSup_le fun i => ?_
    exact peak_ge (fun i : Fin (l+1) => S i.val) ⟨i.val, by omega⟩ ω
  let G (ω) := ⨆ k, g k ω
  have hb : (∫⁻ ω, G ω ∂P) ≤ ENNReal.ofReal L := by
    unfold G
    rw [lintegral_iSup' hm (ae_of_all _ fun ω _ _ hkl => hmono hkl ω)]
    refine iSup_le fun k => ?_
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (h k).1 (ae_of_all _ (hn k))]
    exact ENNReal.ofReal_le_ofReal (h k).2
  have hg : AEMeasurable G P := AEMeasurable.iSup hm
  have htop := ae_lt_top' hg (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hv : ∀ᵐ ω ∂P, ∀ i, |S i ω| ≤ (G ω).toReal := by
    filter_upwards [htop] with ω hw i
    rw [← ENNReal.toReal_ofReal (abs_nonneg (S i ω))]
    exact ENNReal.toReal_mono hw.ne ((ENNReal.ofReal_le_ofReal
      (peak_ge (fun j : Fin (i+1) => S j.val) ⟨i, by omega⟩ ω)).trans (le_iSup (g · ω) i))
  have hi : Integrable (fun ω => (G ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hg (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hbd : ∀ᵐ ω ∂P, BddAbove (range fun i => |S i ω|) :=
    hv.mono fun ω hw => ⟨_,forall_mem_range.2 hw⟩
  have hp : Integrable (peak S) P :=
    hi.mono_nonneg (AEMeasurable.iSup fun i => (hs i).abs.aemeasurable).aestronglyMeasurable
      (hbd.mono fun _ hw => (abs_nonneg _).trans (le_ciSup hw 0))
      (hv.mono fun _ hw => ciSup_le hw)
  refine ⟨hbd,hp,(integral_mono_ae hp hi (hv.mono fun _ hw => ciSup_le hw)).trans ?_⟩
  rw [integral_toReal hg htop]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (ENNReal.toReal_ofReal hL).le

/-- Sub-Gaussian chaining with different initial and increment scales. -/
theorem chain (C : Nets D N) (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : IntegrableOn (height N) (Ioc 0 u)) (hS : Increments P D S b)
    (h0 : ∀ i, SG P (S (C.center u i)) (a^2)) :
    (∀ᵐ ω ∂P, BddAbove (range fun i => |S i ω|)) ∧
    Integrable (peak S) P ∧ (∫ ω, peak S ω ∂P) ≤ cost N u a b := by
  apply countable_peak _ _ (finite_chain C hu ha hb hi hS h0)
  · intro i
    have h := (hS _ _ _ hu (C.covers u hu i)).integrable.add
      (h0 (C.index u hu i)).integrable
    simpa [Pi.add_def] using h
  · exact add_nonneg (mul_nonneg ha (sqrt_nonneg _))
      (mul_nonneg (by positivity) (area_nonneg _ _))

theorem chain_J (C : Nets D N) (hu : 0 < u) (hb : 0 ≤ b)
    (hi : IntegrableOn (height N) (Ioc 0 u)) (hS : Increments P D S b)
    (h0 : ∀ i, SG P (S (C.center u i)) ((b*u)^2)) :
    Integrable (peak S) P ∧ (∫ ω, peak S ω ∂P) ≤ 12*b*area N u := by
  obtain ⟨_,h,h'⟩ := chain C hu (mul_nonneg hb hu.le) hb hi hS h0
  exact ⟨h,h'.trans (C.cost_le hu hb hi)⟩
end Chain


section Clocks
variable {n : ℕ} [NeZero n] {M r E : ℝ}

def avg (y : Fin n → ℝ) := (∑ i, y i) / (n : ℝ)
def radiusSq (N : ℝ → ℕ) (n : ℕ) (M r E : ℝ) :=
  6 * r^2 + 2 * M^2 * log (N (r / √E)) / n
def radius (N : ℝ → ℕ) (n : ℕ) (M r E : ℝ) := √(radiusSq N n M r E)
def J (N : ℝ → ℕ) (n : ℕ) (M r E : ℝ) :=
  √E * area N (radius N n M r E / √E)

omit [NeZero n] in
lemma avg_mono {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) : avg x ≤ avg y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma avg_const (c : ℝ) : avg (fun _ : Fin n => c) = c := by
  simp [avg, mul_div_cancel_left₀, NeZero.ne n]

omit [NeZero n] in
lemma avg_nn {x : Fin n → ℝ} (h : ∀ i, 0 ≤ x i) : 0 ≤ avg x :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

omit [NeZero n] in
lemma avg_mul (c : ℝ) (y : Fin n → ℝ) : avg (fun i => c * y i) = c * avg y := by
  rw [avg, ← Finset.mul_sum, avg, mul_div_assoc]

omit [NeZero n] in
lemma avg_add (x y : Fin n → ℝ) : avg (fun i => x i + y i) = avg x + avg y := by
  rw [avg, Finset.sum_add_distrib, add_div]; rfl

def sample (Z : ℕ → Fin n → Ω → ℝ) (j : ℕ) (ω : Ω) := avg fun i => Z j i ω
def fastest (Z : ℕ → Fin n → Ω → ℝ) (ω : Ω) := ⨆ j, sample Z j ω

/-- Subjectwise squared observations and the single empirical weight budget.
Independence is required only for the rows of each fixed squared test. -/
structure Clocks (P : Measure Ω) (D : ℕ → ℕ → ℝ → Prop) (M r E : ℝ)
    (Z : ℕ → Fin n → Ω → ℝ) (H : Ω → ℝ) : Prop where
  rpos : 0 < r
  epos : 0 < E
  measurable : ∀ j i, Measurable (Z j i)
  indep : ∀ j, iIndepFun (Z j) P
  bound : ∀ j i ω, Z j i ω ∈ Icc 0 (M^2)
  mean : ∀ j, (∫ ω, sample Z j ω ∂P) ≤ r^2
  weight_nn : ∀ ω, 0 ≤ H ω
  weight_int : Integrable H P
  budget : (∫ ω, H ω ∂P) ≤ E
  cover : ∀ j k u, 0 < u → D j k u → ∀ᵐ ω ∂P,
    sample Z j ω ≤ 2 * sample Z k ω + 2 * u^2 * H ω

variable {Z : ℕ → Fin n → Ω → ℝ} {H : Ω → ℝ}

omit [NeZero n] [IsProbabilityMeasure P] in
lemma Clocks.pos (h : Clocks P D M r E Z H) (C : Nets D N) :
    0 < radiusSq N n M r E := by
  have hn := C.positive (r/√E) (div_pos h.rpos (sqrt_pos.2 h.epos))
  have hl := log_nonneg (show 1 ≤ (N (r/√E) : ℝ) by exact_mod_cast Nat.succ_le_of_lt hn)
  have := h.rpos
  unfold radiusSq
  positivity

omit [IsProbabilityMeasure P] in
lemma Clocks.bdd (h : Clocks P D M r E Z H) (ω : Ω) :
    BddAbove (range fun j => sample Z j ω) := by
  refine ⟨M^2, forall_mem_range.2 fun j => ?_⟩
  exact (avg_mono fun i => (h.bound j i ω).2).trans (avg_const _).le

omit [IsProbabilityMeasure P] in
lemma Clocks.nn (h : Clocks P D M r E Z H) (ω : Ω) : 0 ≤ fastest Z ω :=
  (avg_nn fun i => (h.bound 0 i ω).1).trans (le_ciSup (h.bdd ω) 0)

lemma Clocks.int (h : Clocks P D M r E Z H) : Integrable (fastest Z) P := by
  have hm (j) : Measurable (sample Z j) :=
    (Finset.measurable_fun_sum _ fun i _ => h.measurable j i).div_const _
  refine Integrable.of_bound (Measurable.iSup hm).aestronglyMeasurable (M^2) ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nn ω)]
  exact ciSup_le fun j => (avg_mono fun i => (h.bound j i ω).2).trans (avg_const _).le

private lemma exp_chord {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : exp x ≤ 1 + 2*x := by
  have he := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ 1)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, exp_zero] at he
  nlinarith [Real.exp_one_lt_three, hx.1]

private lemma Clocks.one_mgf (h : Clocks P D M r E Z H) (hm : 0 < M^2)
    (j : ℕ) :
    let l := (n : ℝ) / M^2
    Integrable (fun ω => exp (l * sample Z j ω)) P ∧
      (∫ ω, exp (l * sample Z j ω) ∂P) ≤ exp (2 * l * r^2) := by
  intro l
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let f (i : Fin n) (ω : Ω) := Z j i ω / M^2
  have hf (i ω) : f i ω ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (h.bound j i ω).1 hm.le, (div_le_one hm).2 (h.bound j i ω).2⟩
  have hfm (i) : Measurable (f i) := (h.measurable _ _).div_const _
  have hfi (i) : Integrable (f i) P := Integrable.of_bound
    (hfm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf i ω).1]; exact (hf i ω).2)
  have hfe (i) : Integrable (fun ω => exp (f i ω)) P :=
    Integrable.of_bound (hfm i).exp.aestronglyMeasurable (exp 1)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (hf i ω).2)
  have he (ω) : l * sample Z j ω = ∑ i, f i ω := by
    unfold l sample avg f
    rw [← Finset.sum_div]
    field_simp
  constructor
  · simp_rw [he]
    apply Integrable.of_bound (C := exp n)
    · exact (Finset.measurable_fun_sum _ fun i _ => hfm i).exp.aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hf i ω).2
  · have hprod : iIndepFun (fun i ω => exp (f i ω)) P :=
      (h.indep j).comp (fun _ x => exp (x / M^2)) (by intro; fun_prop)
    simp_rw [he, Real.exp_sum]
    rw [hprod.integral_fun_prod_eq_prod_integral (fun i => (hfe i).aestronglyMeasurable)]
    calc
      _ ≤ ∏ i, exp (2 * ∫ ω, f i ω ∂P) := by
        refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun ω => (exp_pos _).le)
          (fun i _ => ?_)
        have hh := integral_mono (hfe i) ((integrable_const (1:ℝ)).add ((hfi i).const_mul 2))
          (fun ω => exp_chord (hf i ω))
        simp only [Pi.add_apply] at hh
        rw [integral_add (integrable_const _) ((hfi i).const_mul 2), integral_const_mul,
          integral_const, probReal_univ, one_smul, add_comm] at hh
        exact hh.trans (add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_sum, exp_le_exp, ← Finset.mul_sum,
          ← integral_finsetSum _ (fun i _ => hfi i)]
        simp_rw [← he]
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.mean j)
          (div_nonneg hn.le hm.le)) (by norm_num)

/-- Part 1. Exponential comparison at the single radius r / √E. -/
theorem clock_bound (C : Nets D N) (h : Clocks P D M r E Z H) :
    (∫ ω, fastest Z ω ∂P) ≤ radiusSq N n M r E := by
  rcases (sq_nonneg M).eq_or_lt with hm | hm
  · refine le_trans (b := 0) ?_ (h.pos C).le
    apply integral_nonpos
    intro ω
    apply ciSup_le
    intro j
    exact (avg_mono fun i => (h.bound j i ω).2).trans ((avg_const _).le.trans hm.ge)
  let u := r / √E
  let l := (n:ℝ) / M^2
  have he := h.epos
  have hu : 0 < u := div_pos h.rpos (sqrt_pos.2 he)
  have hn := C.positive _ hu
  have nt : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hl : 0 < l := div_pos nt hm
  let f (i : Fin (N u)) (ω : Ω) := exp (l * sample Z (C.center u i) ω)
  have hfi (i) : Integrable (f i) P := (h.one_mgf hm _).1
  let Y (ω : Ω) := l * (fastest Z ω / 2 - u^2 * H ω)
  have hY : Integrable Y P := ((h.int.div_const _).sub (h.weight_int.const_mul _)).const_mul _
  have hsum : exp (∫ ω, Y ω ∂P) ≤ (N u : ℝ) * exp (2*l*r^2) := by
    refine (exp_mean_le hY (integrable_finsetSum Finset.univ fun i _ => hfi i) ?_).trans ?_
    · filter_upwards [ae_all_iff.mpr fun j => h.cover _ _ _ hu (C.covers u hu j)] with ω hw
      have : NeZero (N u) := ⟨hn.ne'⟩
      obtain ⟨i,hmax⟩ := exists_eq_ciSup_of_finite (f := fun i => sample Z (C.center u i) ω)
      have htop : fastest Z ω ≤ 2 * sample Z (C.center u i) ω + 2*u^2*H ω := by
        refine ciSup_le fun j => (hw j).trans ?_
        rw [hmax]
        gcongr
        exact le_ciSup (f := fun i => sample Z (C.center u i) ω)
          (finite_range _).bddAbove (C.index u hu j)
      refine le_trans (b := f i ω) ?_ (Finset.single_le_sum
        (f := fun j => f j ω) (fun _ _ => (exp_pos _).le) (Finset.mem_univ i))
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hl.le)
    · rw [integral_finsetSum _ fun i _ => hfi i]
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i : Fin (N u) =>
        fun _ => (h.one_mgf hm (C.center u i)).2))
  have hnu : (0:ℝ) < N u := by positivity
  rw [← exp_log hnu, ← exp_add, exp_le_exp] at hsum
  unfold Y at hsum
  rw [integral_const_mul, integral_sub (h.int.div_const _) (h.weight_int.const_mul _),
    integral_div, integral_const_mul] at hsum
  have hw : u^2 * (∫ ω, H ω ∂P) ≤ r^2 := by
    refine (mul_le_mul_of_nonneg_left h.budget (sq_nonneg u)).trans ?_
    unfold u
    rw [div_pow, sq_sqrt he.le, div_mul_cancel₀ _ he.ne']
  have ht : l * (2 * M^2 * log (N u) / n) = 2 * log (N u) := by
    have hM : M ≠ 0 := by intro hz; simp [hz] at hm
    unfold l; field_simp
  change _ ≤ 6*r^2 + 2 * M^2 * log (N u) / n
  apply le_of_mul_le_mul_left _ hl
  linarith [mul_le_mul_of_nonneg_left hw hl.le]

end Clocks


section Signs
open UnequalRowSymmetrization
variable {n : ℕ}
abbrev Signs (n : ℕ) := Fin n → Bool
def cube (n : ℕ) : Measure (Signs n) :=
  (Fintype.card (Signs n) : ℝ≥0∞)⁻¹ • Measure.count

instance cube_prob (n : ℕ) : IsProbabilityMeasure (cube n) := by
  constructor
  simp [cube, Measure.count_apply_finite, ENNReal.inv_mul_cancel]

lemma cube_mean (f : Signs n → ℝ) :
    (∫ e, f e ∂cube n) = (∑ e, f e) / Fintype.card (Signs n) := by
  rw [cube, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul]

def rad (x : Fin n → ℝ) (e : Signs n) := ∑ i, sgn (e i) * x i

lemma rad_sg (x : Fin n → ℝ) : SG (cube n) (rad x) (∑ i, x i ^ 2) := by
  intro l
  refine ⟨Integrable.of_finite, ?_⟩
  let p (i : Fin n) (b : Bool) := exp (l * (sgn b * x i)) / 2
  have eq (e : Signs n) :
      ∏ i, p i (e i) = exp (l * rad x e) / Fintype.card (Signs n) := by
    unfold p rad
    rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun]
    simp
  have hc (i : Fin n) : (∑ b, p i b) = cosh (l * x i) := by
    simp [p, sgn, Real.cosh_eq]
    ring
  calc
    _ = ∏ i, cosh (l * x i) := by
      rw [cube_mean, Finset.sum_div]
      simp_rw [← eq, ← hc]
      exact (Fintype.prod_sum p).symm
    _ ≤ ∏ i, exp ((l * x i)^2 / 2) :=
      Finset.prod_le_prod₀ (fun _ _ => (cosh_pos _).le) (fun _ _ => cosh_le_exp_half_sq _)
    _ = _ := by
      simp_rw [← Real.exp_sum, mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

lemma rad_diff (x y : Fin n → ℝ) :
    (fun e => rad x e - rad y e) = rad (fun i => x i - y i) := by
  funext e
  simp only [rad, Finset.sum_sub_distrib, mul_sub]

variable [NeZero n]
def centered (P : Measure Ω) (X : ℕ → Fin n → Ω → ℝ) (j : ℕ) (ω : Ω) :=
  ∑ i, (X j i ω - ∫ z, X j i z ∂P)

/-- Symmetrization on the common probability space. Transfer only the
vector of observations of each subject to the product of its marginal laws. -/
private lemma symm (X : ℕ → Fin n → Ω → ℝ)
    (hm : ∀ j i, Measurable (X j i)) (hi : ∀ j i, Integrable (X j i) P)
    (hind : iIndepFun (fun i ω j => X j i ω) P)
    (k : ℕ) {B : Ω → ℝ} (hB : Integrable B P)
    (hR : ∀ᵐ ω ∂P, (∫ e, peak (fun j : Fin (k+1) => rad (fun i => X j.val i ω)) e
      ∂cube n) ≤ B ω) :
    (∫ ω, peak (fun j : Fin (k+1) => centered P X j.val) ω ∂P) ≤ 2 * ∫ ω, B ω ∂P := by
  let Y (i : Fin n) (ω : Ω) (j : ℕ) := X j i ω
  let Q (i) := P.map (Y i)
  let F (ω : Ω) (i : Fin n) := Y i ω
  have hY (i) : Measurable (Y i) := Measurable.of_eval fun j => hm j i
  have hF : Measurable F := Measurable.of_eval hY
  have hpQ : ∀ i, IsProbabilityMeasure (Q i) := fun _ => by unfold Q; infer_instance
  have hmap : P.map F = Measure.pi Q := hind.map_fun_eq_pi_map fun i => (hY i).aemeasurable
  let I := Fin (2 * (k+1))
  let e : I ≃ Fin 2 × Fin (k+1) := finProdFinEquiv.symm
  let j (p : I) := (e p).2
  let c (p : I) : ℝ := if (e p).1 = 0 then -1 else 1
  let g (p : I) (_i : Fin n) (y : ℕ → ℝ) := (n:ℝ) * c p * y (j p).val
  have gm (p i) : Measurable (g p i) := measurable_const.mul (measurable_pi_apply _)
  have gi (p i) : Integrable (g p i) (Q i) :=
    (integrable_map_measure (gm p i).aestronglyMeasurable (hY i).aemeasurable).2
      ((hi (j p).val i).const_mul _)
  have : NeZero (2 * (k+1)) := ⟨by omega⟩
  have hs := symmetrize Q g gm gi
  let U (p : I) (x : Fin n → ℕ → ℝ) := (∑ i, g p i (x i)) / n
  let V (x : Fin n → ℕ → ℝ) := signSum (fun p i => g p i (x i))
  have um (p) : Measurable (U p) := (Finset.measurable_fun_sum _
    fun i _ => (gm p i).comp (measurable_pi_apply i)).div_const _
  have vm : Measurable V := by
    unfold V signSum
    exact Finset.measurable_fun_sum _ fun b _ => Measurable.iSup fun p =>
      Finset.measurable_fun_sum _ fun i _ =>
        measurable_const.mul ((gm p i).comp (measurable_pi_apply _))
  have ui (p) : Integrable (fun ω => U p (F ω)) P :=
    (integrable_finsetSum _ fun i _ => (hi (j p).val i).const_mul _).div_const _
  have vi : Integrable (fun ω => V (F ω)) P := by
    unfold V signSum
    exact integrable_finsetSum _ fun b _ => integrable_max fun p =>
      integrable_finsetSum _ fun i _ => ((hi (j p).val i).const_mul _).const_mul _
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ue (p ω) : U p (F ω) = c p * ∑ i, X (j p).val i ω := by
    change (∑ i, (n:ℝ) * c p * X (j p).val i ω) / n = _
    rw [← Finset.mul_sum, mul_assoc, mul_div_cancel_left₀ _ hn.ne']
  let A (p : I) := ∫ x, U p x ∂Measure.pi Q
  have ua (p ω) : A p - U p (F ω) = -c p * centered P X (j p).val ω := by
    unfold A
    rw [← hmap, integral_map hF.aemeasurable (um p).aestronglyMeasurable]
    simp_rw [ue]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi _ i), centered,
      Finset.sum_sub_distrib]
    ring
  change (∫ x, ⨆ p, A p - U p x ∂Measure.pi Q) ≤ 2 * (∫ x, V x ∂Measure.pi Q) /
    Fintype.card (Signs n) / n at hs
  have lm : Measurable (fun x => ⨆ p, A p - U p x) :=
    Measurable.iSup fun p => measurable_const.sub (um p)
  rw [← hmap, integral_map hF.aemeasurable lm.aestronglyMeasurable,
    integral_map hF.aemeasurable vm.aestronglyMeasurable] at hs
  have ci (j) : Integrable (centered P X j) P :=
    integrable_finsetSum _ fun i _ => (hi j i).sub (integrable_const _)
  refine le_trans (integral_mono (peak_int fun i : Fin (k+1) => ci i.val)
    (integrable_max fun p => (integrable_const (A p)).sub (ui p)) ?_) (hs.trans ?_)
  · intro ω
    refine ciSup_le fun i => ?_
    let z := centered P X i.val ω
    have h (b : Fin 2) := le_ciSup (f := fun p : I => A p - U p (F ω))
      (finite_range _).bddAbove (e.symm (b,i))
    rcases le_total 0 z with hz | hz
    · refine le_trans (b := A (e.symm (0,i)) - U (e.symm (0,i)) (F ω)) ?_ (h 0)
      rw [ua]
      simpa [c,j,z] using (abs_of_nonneg hz).le
    · refine le_trans (b := A (e.symm (1,i)) - U (e.symm (1,i)) (F ω)) ?_ (h 1)
      rw [ua]
      simpa [c,j,z] using (abs_of_nonpos hz).le
  · have hc : (0:ℝ) < Fintype.card (Signs n) := by positivity
    have bound : (∫ ω, V (F ω) ∂P) ≤
        (n:ℝ) * (Fintype.card (Signs n) * ∫ ω, B ω ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae vi ((hB.const_mul _).const_mul _) ?_
      filter_upwards [hR] with ω hw
      rw [cube_mean, div_le_iff₀ hc, mul_comm (B ω)] at hw
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hn.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ciSup_le fun p => ?_
      let y := rad (fun i => X (j p).val i ω) b
      have hh : c p * y ≤ |y| := by
        unfold c; split <;> simp [neg_le_abs, le_abs_self]
      refine le_trans (b := (n:ℝ) * (c p * y)) ?_ (mul_le_mul_of_nonneg_left
        (hh.trans (peak_ge (fun i : Fin (k+1) => rad (fun t => X i.val t ω)) (j p) b)) hn.le)
      unfold y rad
      rw [Finset.mul_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      change sgn (b i) * ((n:ℝ) * c p * X (j p).val i ω) = _
      ring
    rw [div_le_iff₀ hn, div_le_iff₀ hc]
    linarith
end Signs


section Empirical
variable {n : ℕ} [NeZero n] {M r E : ℝ}
  {Z : ℕ → Fin n → Ω → ℝ} {H : Ω → ℝ}

private lemma root_mean {Y : Ω → ℝ} (hi : Integrable Y P) (hn : ∀ ω, 0 ≤ Y ω)
    {c : ℝ} (hc : 0 < c) (hy : (∫ ω, Y ω ∂P) ≤ c^2) :
    Integrable (fun ω => √(Y ω)) P ∧ (∫ ω, √(Y ω) ∂P) ≤ c := by
  have hs : Integrable (fun ω => √(Y ω)) P := by
    refine (hi.add (integrable_const 1)).mono_nonneg
      hi.aemeasurable.sqrt.aestronglyMeasurable (ae_of_all _ fun _ => sqrt_nonneg _) ?_
    refine ae_of_all _ fun ω => ?_
    simp only [Pi.add_apply]
    nlinarith [sq_sqrt (hn ω), sq_nonneg (√(Y ω) - 1)]
  refine ⟨hs, ?_⟩
  have h := integral_mono (hs.const_mul (2*c)) (hi.add (integrable_const (c^2)))
    (fun ω => by
      simp only [Pi.add_apply]
      nlinarith [sq_sqrt (hn ω), sq_nonneg (√(Y ω) - c)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hi (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  exact le_of_mul_le_mul_left (by linarith) hc

/-- Inputs are already divided by √n. -/
theorem empirical_bound (C : Nets D N) (h : Clocks P D M r E Z H)
    (hJ : IntegrableOn (height N) (Ioc 0 (radius N n M r E / √E)))
    (X : ℕ → Fin n → Ω → ℝ)
    (hm : ∀ j i, Measurable (X j i))
    (hind : iIndepFun (fun i ω j => X j i ω) P)
    (hx : ∀ j ω, (∑ i, X j i ω ^ 2) ≤ sample Z j ω)
    (hd : ∀ᵐ ω ∂P, ∀ j k u, 0 < u → D j k u →
      (∑ i, (X j i ω - X k i ω)^2) ≤ u^2 * H ω) :
    (∫ ω, peak (centered P X) ω ∂P) ≤ 24 * J N n M r E := by
  let v := radius N n M r E
  let u := v / √E
  have hv : 0 < v := sqrt_pos.2 (h.pos C)
  have he := sqrt_pos.2 h.epos
  have hu : 0 < u := div_pos hv he
  have hx' (j i ω) : |X j i ω| ≤ |M| := by
    apply sq_le_sq.mp
    exact (Finset.single_le_sum (f := fun i => X j i ω ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans
      ((hx j ω).trans ((avg_mono fun t => (h.bound j t ω).2).trans (avg_const _).le))
  have hi (j i) : Integrable (X j i) P := Integrable.of_bound (hm j i).aestronglyMeasurable
    |M| (ae_of_all _ fun ω => by simpa using hx' j i ω)
  have ci (j) : Integrable (centered P X j) P :=
    integrable_finsetSum _ fun i _ => (hi j i).sub (integrable_const _)
  have bd (j ω) : |centered P X j ω| ≤ (n:ℝ) * (|M| + |M|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh (i) : |X j i ω - ∫ z, X j i z ∂P| ≤ |M| + |M| := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans (add_le_add (hx' _ _ _) ?_)
      rw [abs_neg]
      refine (abs_integral_le_integral_abs).trans ?_
      simpa using integral_mono (hi j i).abs (integrable_const |M|) (hx' j i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  let B (ω : Ω) := cost N u (√(fastest Z ω)) (√(H ω))
  obtain ⟨hvi, hvb⟩ := root_mean h.int h.nn hv (by
    unfold v radius; rw [sq_sqrt (h.pos C).le]; exact clock_bound C h)
  obtain ⟨hei, heb⟩ := root_mean h.weight_int h.weight_nn he (by
    rw [sq_sqrt h.epos.le]; exact h.budget)
  have hBi : Integrable B P :=
    (hvi.mul_const _).add ((hei.const_mul _).mul_const _)
  have hB : (∫ ω, B ω ∂P) ≤ 12 * J N n M r E := by
    unfold B cost
    rw [integral_add (hvi.mul_const _) ((hei.const_mul _).mul_const _),
      integral_mul_const, integral_mul_const, integral_const_mul]
    have hvu : √E * u = v := mul_div_cancel₀ _ he.ne'
    refine le_trans (b := cost N u (√E * u) (√E)) ?_
      ((C.cost_le hu he.le hJ).trans (by unfold J; rw [mul_assoc]))
    rw [hvu]
    exact add_le_add (mul_le_mul_of_nonneg_right hvb (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heb (by norm_num))
        (area_nonneg _ _))
  refine UnequalRowSymmetrization.prefix_limit P _ (fun j => (ci j).abs)
    _ bd _ (fun k => (symm X hm hi hind k hBi ?_).trans (by linarith))
  filter_upwards [hd] with ω hw
  let S (j) := rad (fun i => X j i ω)
  have h0 (j) : SG (cube n) (S j) ((√(fastest Z ω))^2) := by
    rw [sq_sqrt (h.nn ω)]
    exact (rad_sg _).mono ((hx _ _).trans (le_ciSup (h.bdd ω) j))
  have hS : Increments (cube n) D S (√(H ω)) := by
    intro j l t ht htl
    unfold S
    rw [rad_diff, mul_pow, sq_sqrt (h.weight_nn ω), mul_comm (H ω)]
    exact (rad_sg _).mono (hw _ _ _ ht htl)
  obtain ⟨hb,hi',hl⟩ := chain C hu (sqrt_nonneg _) (sqrt_nonneg _) hJ hS
    (fun j => h0 (C.center u j))
  refine (integral_mono_ae (μ := cube n) Integrable.of_finite hi' ?_).trans hl
  filter_upwards [hb] with e he'
  exact ciSup_le fun i => le_ciSup he' i.val
end Empirical


/-! ## From random measures to the two empirical inequalities -/
section Tests
open ItoIntegral
variable {A : Type*} [MeasurableSpace A] {n k : ℕ} {M r E : ℝ}

/-- Use the Euclidean norm (sum of squares), including for vector tests.
Take A to be the time-state domain and w to depend only on the state. -/
structure Tests (A : Type*) [MeasurableSpace A] (k : ℕ) (M : ℝ) where
  ψ : ℕ → A → Fin k → ℝ
  w : A → ℝ
  test : ∀ j, Measurable (ψ j)
  weight : Measurable w
  one : ∀ x, 1 ≤ w x
  bound : ∀ j x, energy (ψ j x) ≤ M^2

/-- For a positive u, this is membership in the closed weighted ball of radius u. -/
def Tests.wDist (L : Tests A k M) (j l : ℕ) (u : ℝ) : Prop :=
  ∀ x, energy (L.ψ j x - L.ψ l x) ≤ u^2 * (L.w x)^2

lemma energy_nn (y : Fin k → ℝ) : 0 ≤ energy y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Tests.sq_meas (L : Tests A k M) (j) :
    Measurable (fun x => energy (L.ψ j x)) :=
  Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp (L.test j)).pow_const 2

lemma Tests.cover_sq (L : Tests A k M) {j l : ℕ} (h : L.wDist j l u) (x : A) :
    energy (L.ψ j x) ≤ 2 * energy (L.ψ l x) + 2 * u^2 * L.w x ^ 2 := by
  have he : energy (L.ψ j x) ≤ 2 * energy (L.ψ l x) + 2 * energy (L.ψ j x - L.ψ l x) := by
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (L.ψ j x i - 2 * L.ψ l x i)]
  linarith [h x]

variable [NeZero n]
def obs (μ : Fin n → Ω → Measure A) (f : A → ℝ) (i : Fin n) (ω : Ω) :=
  ∫ x, f x ∂μ i ω

def squares (L : Tests A k M) (μ : Fin n → Ω → Measure A) (j : ℕ) :=
  obs μ (fun x => energy (L.ψ j x))

def weightAvg (L : Tests A k M) (μ : Fin n → Ω → Measure A) (ω : Ω) :=
  avg (fun i => obs μ (fun x => (L.w x)^2) i ω)

/-- Only independence and measurability of the evaluations in use are needed. -/
structure Data (P : Measure Ω) (L : Tests A k M) (μ : Fin n → Ω → Measure A)
    (r E : ℝ) : Prop where
  rp : 0 < r
  ep : 0 < E
  mass : ∀ i ω, μ i ω univ ≤ 1
  squareInt : ∀ᵐ ω ∂P, ∀ i, Integrable (fun x => L.w x ^ 2) (μ i ω)
  measurable : ∀ j i, Measurable (squares L μ j i)
  indep : ∀ j, iIndepFun (squares L μ j) P
  mean : ∀ j, (∫ ω, sample (squares L μ) j ω ∂P) ≤ r^2
  weightInt : Integrable (weightAvg L μ) P
  budget : (∫ ω, weightAvg L μ ω ∂P) ≤ E

variable {L : Tests A k M} {μ : Fin n → Ω → Measure A}

omit [NeZero n] [IsProbabilityMeasure P] in
lemma Data.finite (h : Data P L μ r E) (i ω) : IsFiniteMeasure (μ i ω) :=
  ⟨(h.mass i ω).trans_lt ENNReal.one_lt_top⟩

omit [IsProbabilityMeasure P] [NeZero n] in
lemma Data.sq_int (h : Data P L μ r E) (j i ω) :
    Integrable (fun x => energy (L.ψ j x)) (μ i ω) := by
  have := h.finite i ω
  exact Integrable.of_bound (L.sq_meas j).aestronglyMeasurable (M^2)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (energy_nn _)]; exact L.bound _ _)

omit [IsProbabilityMeasure P] [NeZero n] in
lemma Data.clocks (h : Data P L μ r E) :
    Clocks P L.wDist M r E (squares L μ) (weightAvg L μ) := by
  refine ⟨h.rp,h.ep,h.measurable,h.indep,?_,h.mean,?_,h.weightInt,h.budget,?_⟩
  · intro j i ω
    have := h.finite i ω
    refine ⟨integral_nonneg (fun _ => energy_nn _), ?_⟩
    refine (integral_mono (h.sq_int j i ω) (integrable_const _) (L.bound j)).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (sq_nonneg M) (by
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (h.mass i ω))
  · exact fun ω => avg_nn fun i => integral_nonneg fun _ => sq_nonneg _
  · intro j l t _ htl
    filter_upwards [h.squareInt] with ω hw
    unfold sample weightAvg
    rw [← avg_mul, ← avg_mul, ← avg_add]
    refine avg_mono fun i => ?_
    unfold squares obs
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((h.sq_int l i ω).const_mul _) ((hw i).const_mul _)]
    exact integral_mono (h.sq_int _ _ _) (((h.sq_int l i ω).const_mul _).add
      ((hw i).const_mul _)) (L.cover_sq htl)

omit [IsProbabilityMeasure P] [NeZero n] in
/-- The sample clock of a difference is controlled by the weight clock. -/
theorem clock_lipschitz (h : Data P L μ r E) :
    ∀ᵐ ω ∂P, ∀ (j l : ℕ) (u : ℝ), L.wDist j l u →
      avg (fun i => obs μ (fun x => energy (L.ψ j x - L.ψ l x)) i ω) ≤
        u^2 * weightAvg L μ ω := by
  filter_upwards [h.squareInt] with ω hw j l t hd
  unfold weightAvg
  rw [← avg_mul]
  refine avg_mono fun i => ?_
  unfold obs
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => energy_nn _)
    ((hw i).const_mul _) (ae_of_all _ hd)

/-- Part 1 for independent, possibly non-identically distributed random measures. -/
theorem part1 (C : Nets L.wDist N) (h : Data P L μ r E) :
    (∫ ω, fastest (squares L μ) ω ∂P) ≤ radiusSq N n M r E :=
  clock_bound C h.clocks

private lemma small_mass {ν : Measure A} [IsFiniteMeasure ν] (hm : ν univ ≤ 1)
    {f : A → ℝ} (hi : Integrable f ν) (hi2 : Integrable (fun x => (f x)^2) ν) :
    (∫ x, f x ∂ν)^2 ≤ ∫ x, (f x)^2 ∂ν := by
  let a := ∫ x, f x ∂ν
  have h := integral_mono (hi.const_mul (2*a)) (hi2.add (integrable_const (a^2)))
    (fun x => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (f x - a)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hi2 (integrable_const _), integral_const, smul_eq_mul] at h
  have h' : ν.real univ ≤ 1 := by simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  change a^2 ≤ _
  change 2*a*a ≤ _ at h
  nlinarith [mul_le_of_le_one_left (sq_nonneg a) h']

def value (L : Tests A 1 M) (μ : Fin n → Ω → Measure A) (j : ℕ) :=
  obs μ (fun x => L.ψ j x 0)

variable {L₁ : Tests A 1 M}

private lemma single_energy (x : Fin 1 → ℝ) : energy x = (x 0)^2 := by
  simp [energy]

omit [IsProbabilityMeasure P] [NeZero n] in
private lemma real_int (h : Data P L₁ μ r E) (j i ω) :
    Integrable (fun x => L₁.ψ j x 0) (μ i ω) := by
  have := h.finite i ω
  refine Integrable.of_bound ((measurable_pi_apply 0).comp
    (L₁.test j)).aestronglyMeasurable |M| (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, ← sq_le_sq, ← single_energy]
  exact L₁.bound _ _

def empirical (P : Measure Ω) (X : ℕ → Fin n → Ω → ℝ) (j : ℕ) (ω : Ω) :=
  (√(n:ℝ))⁻¹ * ∑ i, (X j i ω - ∫ z, X j i z ∂P)

omit [NeZero n] in
lemma scale_sum (y : Fin n → ℝ) :
    (∑ i, ((√(n:ℝ))⁻¹ * y i)^2) = avg (fun i => (y i)^2) := by
  simp only [mul_pow, inv_pow, sq_sqrt (Nat.cast_nonneg n), ← Finset.mul_sum,
    avg, div_eq_inv_mul]

/-- Part 2 for scalar tests. -/
theorem part2 (C : Nets L₁.wDist N) (h : Data P L₁ μ r E)
    (hJ : IntegrableOn (height N) (Ioc 0 (radius N n M r E / √E)))
    (hm : ∀ j i, Measurable (value L₁ μ j i))
    (hind : iIndepFun (fun i ω j => value L₁ μ j i ω) P) :
    (∫ ω, peak (empirical P (value L₁ μ)) ω ∂P) ≤ 24 * J N n M r E := by
  let X (j i ω) := (√(n:ℝ))⁻¹ * value L₁ μ j i ω
  have he : empirical P (value L₁ μ) = centered P X := by
    funext j ω
    simp only [empirical, centered, X, integral_const_mul, Finset.mul_sum, mul_sub]
  rw [he]
  refine empirical_bound C h.clocks hJ X (fun j i => measurable_const.mul (hm j i))
    (hind.comp (fun _ y j => (√(n:ℝ))⁻¹ * y j)
      (fun _ => Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply j)))
    ?_ ?_
  · intro j ω
    unfold X
    rw [scale_sum]
    refine avg_mono fun i => ?_
    have := h.finite i ω
    unfold squares obs
    simp_rw [single_energy]
    exact small_mass (h.mass i ω) (real_int h j i ω) (by
      simpa only [single_energy] using h.sq_int j i ω)
  · filter_upwards [h.squareInt] with ω hw j l t _ htl
    unfold X weightAvg
    simp_rw [← mul_sub]
    rw [scale_sum, ← avg_mul]
    refine avg_mono fun i => ?_
    have := h.finite i ω
    unfold value obs
    rw [← integral_sub (real_int h j i ω) (real_int h l i ω), ← integral_const_mul]
    have hh (x) : (L₁.ψ j x 0 - L₁.ψ l x 0)^2 ≤ t^2 * L₁.w x ^ 2 := by
      simpa only [single_energy, Pi.sub_apply] using htl x
    have hi := (real_int h j i ω).sub (real_int h l i ω)
    have hi' : Integrable (fun x => (L₁.ψ j x 0 - L₁.ψ l x 0)^2) (μ i ω) :=
      ((hw i).const_mul (t^2)).mono_nonneg (hi.aemeasurable.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hh)
    exact (small_mass (h.mass i ω) hi hi').trans (integral_mono hi' ((hw i).const_mul _) hh)
end Tests


/-! ## The common stopping argument -/
section Stop
open ItoIntegral
variable {Ω₁ : Type*} {m : MeasurableSpace Ω₁} {F : Filtration ℝ≥0 m}
  {ν : @Measure Ω₁ m} [IsProbabilityMeasure ν] {T : ℝ≥0}
  {p : ℕ} {W : Fin p → ℝ≥0 → Ω₁ → ℝ}

private lemma peak_nonneg (X : ℕ → Ω₁ → ℝ) (ω : Ω₁) : 0 ≤ peak X ω := by
  by_cases h : BddAbove (range fun j => |X j ω|)
  · exact (abs_nonneg _).trans (le_ciSup h 0)
  · simp [peak, iSup, Real.sSup_of_not_bddAbove h]

omit [IsProbabilityMeasure ν] in
private lemma markov {Y : Ω₁ → ℝ} (hi : Integrable Y ν) (hn : ∀ ω, 0 ≤ Y ω)
    {t c : ℝ} (ht : 0 < t) (hb : (∫ ω, Y ω ∂ν) ≤ c) :
    ν.real {ω | t ≤ Y ω} ≤ c / t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi t).trans hb

omit [IsProbabilityMeasure ν] in
private lemma scaled_sg {Y : Ω₁ → ℝ} {n q : ℝ} (hn : 0 < n) (h : SG ν Y (n*q)) :
    SG ν (fun ω => (√n)⁻¹ * Y ω) q := by
  intro l
  have e : (l * (√n)⁻¹)^2 * (n*q) = l^2*q := by
    rw [mul_pow, inv_pow, sq_sqrt hn.le]
    field_simp
  simp_rw [← mul_assoc]
  exact ⟨(h _).1, (h _).2.trans (by rw [e])⟩

/-- The capped hitting rule is common to all tests and all differences.
The two bracket bounds are supplied at every time up to the horizon. -/
theorem stopped_bound (C : Nets D N) (hW : IsBrownianVec W F ν)
    (U : ℕ → Fin p → ℝ≥0 → Ω₁ → ℝ) (hp : ∀ j i, L2Pred F ν T (U j i))
    (A : ℝ≥0 → Ω₁ → ℝ) (ha : Adapted F A)
    (hc : ∀ ω, Continuous fun t => A t ω) (hm : ∀ ω, Monotone fun t => A t ω)
    (hz : ∀ ω, A 0 ω = 0) (hi : Integrable (A T) ν)
    (hmean : (∫ ω, A T ω ∂ν) ≤ 2)
    {v E n K t : ℝ} (hv : 0 < v) (he : 0 < E) (hn : 0 < n)
    (hJ : IntegrableOn (height N) (Ioc 0 (v / √E)))
    (h0 : ∀ j, ∀ᵐ ω ∂ν, ∀ s ≤ T,
      clockVec s (U j) ω ≤ n*((T:ℝ)+1)*v^2*A s ω)
    (hd : ∀ j k r, 0 < r → D j k r → ∀ᵐ ω ∂ν, ∀ s ≤ T,
      clockVec s ((-1:ℝ) • U k + U j) ω ≤ n*((T:ℝ)+1)*E*r^2*A s ω)
    (hk : 1 ≤ K) (ht : 0 < t) :
    ν.real {ω | ∃ j, t < |(√n)⁻¹ * itoIntVec hW T (U j) ω|} ≤
      2/K + 12 * √(K*((T:ℝ)+1)) * (√E * area N (v/√E)) / t := by
  have hK : 0 < K := by linarith
  let τ := hit A T K
  have hτ : Stopping F τ := hit_stopping ha hc hm T K
  let S (j) (ω : Ω₁) := (√n)⁻¹ * stopped hW T τ (U j) ω
  let b := √(K * ((T:ℝ)+1)) * √E
  have hu := div_pos hv (sqrt_pos.2 he)
  have b2 : b^2 = K*((T:ℝ)+1)*E := by
    unfold b; rw [mul_pow, sq_sqrt (by positivity), sq_sqrt he.le]
  have hsg (G : Fin p → ℝ≥0 → Ω₁ → ℝ) (hg : ∀ i, L2Pred F ν T (G i))
      (c : ℝ) (hc' : 0 < c)
      (hG : ∀ᵐ ω ∂ν, ∀ s ≤ T, clockVec s G ω ≤ c * A s ω)
      (q : ℝ) (hq : c*K = n*q) :
      SG ν (fun ω => (√n)⁻¹ * stopped hW T τ G ω) q := by
    apply scaled_sg hn
    -- Scaling both clock and threshold leaves the stopping time unchanged.
    let V (s : ℝ≥0) (ω : Ω₁) := c * A s ω
    have e : hit V T (c*K) = τ := by
      funext ω
      simp only [τ, hit, hitSet, V, mul_le_mul_iff_right₀ hc']
    have va : Adapted F V := fun s => measurable_const.mul (ha s)
    have vc (ω) : Continuous fun s => V s ω := continuous_const.mul (hc ω)
    have vm (ω) : Monotone fun s => V s ω :=
      fun _ _ h => mul_le_mul_of_nonneg_left (hm ω h) hc'.le
    have vz (ω) : V 0 ω ≤ c*K := mul_le_mul_of_nonneg_left ((hz ω).le.trans hK.le) hc'.le
    rw [← hq, ← e]
    exact hit_mgf hW hg va vc vm vz hG
  have hs (j) : SG ν (S j) ((b*(v/√E))^2) := by
    refine hsg _ (hp j) _ ?_ (h0 j) _ ?_
    · positivity
    rw [mul_pow, b2, div_pow, sq_sqrt he.le]
    field_simp
  have hx : Increments ν D S b := by
    intro j k r hr hjk
    let G := (-1:ℝ) • U k + U j
    have hg (i) : L2Pred F ν T (G i) := (hp k i).combine (hp j i) (-1)
    refine (hsg G hg (n*((T:ℝ)+1)*E*r^2) (by positivity) (hd j k r hr hjk) ((b*r)^2) (by
      rw [mul_pow, b2]; ring)).congr ?_
    unfold G
    rw [stopped_linear hW hτ (hp k) (hp j)]
    let x := stopped hW T τ (U k)
    let y := stopped hW T τ (U j)
    filter_upwards [Lp.coeFn_add ((-1:ℝ) • x) y, Lp.coeFn_smul (-1:ℝ) x] with ω h1 h2
    change (√n)⁻¹ * ((-1:ℝ) • x + y) ω = (√n)⁻¹ * y ω - (√n)⁻¹ * x ω
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    ring
  have hb0 : 0 ≤ b := by unfold b; positivity
  obtain ⟨hbd,hsi,hraw⟩ := chain C hu (mul_nonneg hb0 hu.le) hb0 hJ hx
    (fun i => hs (C.center _ i))
  have hsl := hraw.trans (C.cost_le hu hb0 hJ)
  have hmark := markov hi (fun ω => (hz ω).ge.trans (hm ω zero_le)) hK hmean
  have hsmark := markov hsi (peak_nonneg S) ht hsl
  let W' (j) (ω : Ω₁) := (√n)⁻¹ * itoIntVec hW T (U j) ω
  have heq : {ω | ∃ j, t < |W' j ω|} ≤ᵐ[ν] {ω | K ≤ A T ω} ∪ {ω | t ≤ peak S ω} := by
    filter_upwards [hbd,ae_all_iff.mpr fun j => stopped_eq hW (hp j) hτ] with ω hωb hw hω
    by_cases h : τ ω < T
    · exact Or.inl (((hit_iff hc hm h ω).mp le_rfl).trans (hm ω h.le))
    · obtain ⟨j,hj⟩ := hω
      have e : S j ω = W' j ω := by unfold S W'; rw [hw j (not_lt.mp h)]
      exact Or.inr (hj.le.trans ((congrArg abs e.symm).le.trans (le_ciSup hωb j)))
  refine (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae heq)).trans
    ((measureReal_union_le _ _).trans (add_le_add hmark (hsmark.trans ?_)))
  unfold b
  exact le_of_eq (by ring)
end Stop


/-! ## Occupation clocks for the time-state model -/
section Occupation
open ItoIntegral
variable {Ω₁ : Type*} {m : MeasurableSpace Ω₁} {F : Filtration ℝ≥0 m}
  {ν : Measure Ω₁} [IsProbabilityMeasure ν] {T : ℝ≥0} {n d : ℕ} {M r E : ℝ}

abbrev Point (d : ℕ) := ℝ≥0 × (Fin d → ℝ)

structure Cohort (F : Filtration ℝ≥0 m) (n d : ℕ) where
  X : Fin n → ℝ≥0 → Ω₁ → Fin d → ℝ
  R : Fin n → ℝ≥0 → Ω₁ → ℝ
  xa : ∀ i, Adapted F (X i)
  xc : ∀ i ω, Continuous fun s => X i s ω
  ra : ∀ i, Adapted F (R i)
  rc : ∀ i ω t, ContinuousWithinAt (fun s => R i s ω) (Iic t) t
  rv : ∀ i t ω, R i t ω = 0 ∨ R i t ω = 1

namespace Cohort
variable (G : Cohort F n d) (L : Tests (Point d) d M)
def row (f : Point d → ℝ) (i : Fin n) (ω : Ω₁) (s : ℝ≥0) :=
  G.R i s ω * f (s,G.X i s ω)

def readAt (T t : ℝ≥0) (f : Point d → ℝ) (i : Fin n) (ω : Ω₁) :=
  (∫ s, G.row f i ω s ∂dt (min T t)) / ((T:ℝ) + 1)

def V (T t : ℝ≥0) (j : ℕ) := G.readAt T t (fun x => energy (L.ψ j x))
def H (T t : ℝ≥0) (ω : Ω₁) :=
  avg fun i => G.readAt T t (fun x => L.w x ^ 2) i ω
def Good (T : ℝ≥0) (ω : Ω₁) :=
  ∀ i, Integrable (G.row (fun x => L.w x ^ 2) i ω) (dt T)

private lemma rjoint (i : Fin n) (t : ℝ≥0) :
    @Measurable (Ω₁ × ℝ≥0) ℝ ((F t).prod inferInstance) _
      (fun z => G.R i (min z.2 t) z.1) := by
  let : MeasurableSpace Ω₁ := F t
  let f (k : ℕ) (z : Ω₁ × ℕ) := G.R i (min ((z.2 : ℝ≥0) / 2^k) t) z.1
  have hf (k) : Measurable (f k) := measurable_from_prod_countable_left
    fun j => (G.ra i (min ((j : ℝ≥0) / 2^k) t)).mono (F.mono (min_le_right _ t)) le_rfl
  let b (k : ℕ) (z : Ω₁ × ℝ≥0) := (z.1, ⌈min z.2 t * 2^k⌉₊ - 1)
  refine measurable_of_tendsto_metrizable (f := fun k => f k ∘ b k)
    (fun k => (hf k).comp (by unfold b; fun_prop)) ?_
  rw [tendsto_pi_nhds]
  intro z
  let u := min z.2 t
  have hle : u ≤ t := min_le_right _ _
  have hb (k : ℕ) : (f k ∘ b k) z = G.R i (left k u) z.1 := by
    change G.R i (min (left k u) t) z.1 = _
    rw [min_eq_left]
    rcases eq_or_lt_of_le (show 0 ≤ u from zero_le) with hh | hh
    · simp [← hh, left]
    exact ((left_cell k hh _).mpr rfl).1.le.trans hle
  simp_rw [hb]
  change Tendsto _ _ (𝓝 (G.R i u z.1))
  rcases eq_or_lt_of_le (show 0 ≤ u from zero_le) with hh | hh
  · simp [← hh,left]
  exact (G.rc i z.1 u).tendsto.comp (left_limit hh)

private lemma joint (i : Fin n) (t : ℝ≥0) {f : Point d → ℝ} (hf : Measurable f) :
    @Measurable (Ω₁ × ℝ≥0) ℝ ((F t).prod inferInstance) _
      (fun z => G.row f i z.1 (min z.2 t)) := by
  let : MeasurableSpace Ω₁ := F t
  have hx : Measurable (fun z : ℝ≥0 × Ω₁ => G.X i (min z.1 t) z.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (G.xc i ω).comp (continuous_id.min continuous_const))
      (fun s => (G.xa i _).mono (F.mono (min_le_right _ _)) le_rfl)
  exact (G.rjoint i t).mul (hf.comp ((measurable_snd.min measurable_const).prodMk
    (hx.comp measurable_swap)))

lemma read_meas (T t : ℝ≥0) (i : Fin n) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[F t] (G.readAt T t f i) := by
  let : MeasurableSpace Ω₁ := F t
  have e : G.readAt T t f i = fun ω =>
      (∫ s, G.row f i ω (min s t) ∂dt (min T t)) / ((T:ℝ)+1) := by
    funext ω
    unfold readAt
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := time) measurableSet_Ioc] with s hs
    rw [min_eq_left (hs.2.trans (min_le_right _ _))]
  rw [e]
  exact (G.joint i t hf).stronglyMeasurable.integral_prod_right'.measurable.div_const _

lemma row_int {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x, |f x| ≤ B) (i : Fin n) (ω : Ω₁) (t : ℝ≥0) :
    Integrable (G.row f i ω) (dt t) := by
  have hm : Measurable (fun s => G.row f i ω (min s t)) :=
    (G.joint i t hf).comp (measurable_const.prodMk measurable_id)
  have ha : (fun s => G.row f i ω (min s t)) =ᵐ[dt t] G.row f i ω := by
    filter_upwards [ae_restrict_mem (μ := time) measurableSet_Ioc] with s hs
    rw [min_eq_left hs.2]
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr ha) B ?_
  refine ae_of_all _ fun s => ?_
  rcases G.rv i s ω with e | e
  · simpa [row,e] using hb
  · simpa [row,e] using h (s,G.X i s ω)

private lemma time_ne (T t : ℝ≥0) : ∀ᵐ s ∂dt T, s ≠ t := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [not_not, ofPred_eq_eq_singleton]
  rw [time, Measure.restrict_apply (measurableSet_singleton t),
    Measure.map_apply (by fun_prop) ((measurableSet_singleton t).inter measurableSet_Ioi)]
  refine measure_mono_null (t := {(t:ℝ)}) ?_ (measure_singleton _)
  rintro x ⟨hx,hp⟩
  have e : x.toNNReal = t := hx
  have hp' : 0 < x := Real.toNNReal_pos.mp hp
  exact mem_singleton_iff.mpr (by rw [← e, Real.coe_toNNReal _ hp'.le])

lemma primitive {y : ℝ≥0 → ℝ} (hi : Integrable y (dt T)) :
    Continuous (fun t => ∫ s, y s ∂dt (min T t)) := by
  let f (t : ℝ≥0) := (Ioc 0 t).indicator y
  have h (t) : (∫ s, y s ∂dt (min T t)) = ∫ s, f t s ∂dt T := by
    unfold f
    rw [integral_indicator measurableSet_Ioc,
      dt, Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_comm]
  simp_rw [h]
  apply continuous_iff_continuousAt.2
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖y s‖)
    (Eventually.of_forall fun u => (hi.indicator measurableSet_Ioc).aestronglyMeasurable)
    (Eventually.of_forall fun u => ae_of_all _ fun s => norm_indicator_le_norm_self _ _) hi.norm
  filter_upwards [time_ne T t] with s hs
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hs with hl | hl
  · filter_upwards [Ioi_mem_nhds hl] with u hu
    simp [f,indicator,hl.le,(show s < u from hu).le]
  · filter_upwards [Iio_mem_nhds hl] with u hu
    simp [f,indicator,hl.not_ge,(show u < s from hu).not_ge]

lemma row_nn {f : Point d → ℝ} (h : ∀ x, 0 ≤ f x) (i ω s) :
    0 ≤ G.row f i ω s := by
  rcases G.rv i s ω with e | e
  · simp [row,e]
  · simpa [row,e] using h (s,G.X i s ω)

lemma read_nn (T t) {f : Point d → ℝ} (h : ∀ x, 0 ≤ f x) (i ω) :
    0 ≤ G.readAt T t f i ω :=
  div_nonneg (integral_nonneg (G.row_nn h i ω)) (by positivity)

lemma read_mono {f : Point d → ℝ} (h : ∀ x, 0 ≤ f x) (i ω)
    (hi : Integrable (G.row f i ω) (dt T)) :
    Monotone (fun t => G.readAt T t f i ω) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact integral_mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Ioc le_rfl (min_le_min_left T hst)))
    (ae_of_all _ (G.row_nn h i ω))
    (hi.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl (min_le_left T t))))

lemma sqInt (j i ω t) : Integrable (G.row (fun x => energy (L.ψ j x)) i ω) (dt t) :=
  G.row_int (L.sq_meas j) (sq_nonneg M)
    (fun _ => (abs_of_nonneg (energy_nn _)).le.trans (L.bound j _)) i ω t

lemma V_bound (T t j i ω) : G.V L T t j i ω ∈ Icc 0 (M^2) := by
  have ht : 0 < (T:ℝ)+1 := by positivity
  refine ⟨G.read_nn _ _ (fun _ => energy_nn _) _ _, ?_⟩
  apply (div_le_iff₀ ht).2
  refine (integral_mono (G.sqInt L j i ω (min T t)) (integrable_const (M^2)) ?_).trans ?_
  · intro s
    rcases G.rv i s ω with e | e
    · simpa [row,e] using sq_nonneg M
    · simpa [row,e] using L.bound j (s,G.X i s ω)
  · rw [integral_const, smul_eq_mul, measureReal_def, dt, Measure.restrict_apply_univ,
      time_Ioc, NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left ((NNReal.coe_le_coe.mpr (min_le_left T t)).trans
      (le_add_of_nonneg_right zero_le_one)) (sq_nonneg M)


variable [NeZero n]

lemma Vbdd (T t ω) : BddAbove (range fun j => sample (G.V L T t) j ω) :=
  ⟨M^2, forall_mem_range.2 fun j =>
    (avg_mono fun i => (G.V_bound L T t j i ω).2).trans (avg_const _).le⟩

lemma Vnn (T t ω) : 0 ≤ fastest (G.V L T t) ω :=
  (avg_nn fun i => (G.V_bound L T t 0 i ω).1).trans (le_ciSup (G.Vbdd L T t ω) 0)

lemma Vmono (T ω) : Monotone (fun t => fastest (G.V L T t) ω) := by
  intro s t hst
  refine ciSup_le fun j => le_trans ?_ (le_ciSup (G.Vbdd L T t ω) j)
  exact avg_mono fun i => G.read_mono (fun _ => energy_nn _) _ _ (G.sqInt L j i ω T) hst

lemma Vcont (T ω) : Continuous (fun t => fastest (G.V L T t) ω) := by
  let y (i : Fin n) := G.row (fun _ => M^2) i ω
  have hy (i) : Integrable (y i) (dt T) := G.row_int measurable_const (sq_nonneg M)
    (fun x => (abs_of_nonneg (sq_nonneg _)).le) i ω T
  let B (t : ℝ≥0) := avg fun i => G.readAt T t (fun _ => M^2) i ω
  have hB : Continuous B :=
    (continuous_finsetSum _ fun i _ => (primitive (hy i)).div_const _).div_const _
  let V' (t) := fastest (G.V L T t) ω
  have hh {s t : ℝ≥0} (hst : s ≤ t) : V' t - V' s ≤ B t - B s := by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun j => le_trans ?_ (add_le_add le_rfl (le_ciSup (G.Vbdd L T s ω) j))
    have hd (i) : G.readAt T s (fun _ => M^2) i ω - G.V L T s j i ω ≤
        G.readAt T t (fun _ => M^2) i ω - G.V L T t j i ω := by
      let z := G.row (fun x => energy (L.ψ j x)) i ω
      have hsub : ∀ a, G.readAt T a (fun _ => M^2) i ω - G.V L T a j i ω =
          (∫ u, y i u - z u ∂dt (min T a)) / ((T:ℝ)+1) := by
        intro a
        have ha : dt (min T a) ≤ dt T :=
          Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl (min_le_left _ _))
        rw [integral_sub ((hy i).mono_measure ha) ((G.sqInt L j i ω T).mono_measure ha), sub_div]
        rfl
      rw [hsub,hsub]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply integral_mono_measure (Measure.restrict_mono_set _
        (Ioc_subset_Ioc le_rfl (min_le_min_left _ hst))) _
        (((hy i).sub (G.sqInt L j i ω T)).mono_measure
          (Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl (min_le_left T t))))
      refine ae_of_all _ fun u => sub_nonneg.mpr ?_
      rcases G.rv i u ω with e | e
      · simp [y,row,e]
      · simpa [y,z,row,e] using L.bound j (u,G.X i u ω)
    have hi := avg_mono (fun i =>
      show G.V L T t j i ω + G.readAt T s (fun _ => M^2) i ω ≤
        G.readAt T t (fun _ => M^2) i ω + G.V L T s j i ω by linarith [hd i])
    rw [avg_add,avg_add] at hi
    unfold B sample
    linarith
  apply Metric.continuous_iff.2
  intro t ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.continuous_iff.mp hB t ε hε
  refine ⟨δ,hδ,fun s hs => lt_of_le_of_lt ?_ (hb s hs)⟩
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (G.Vmono L T ω h)), neg_sub]
    exact (hh h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr (G.Vmono L T ω h))]
    exact (hh h).trans (le_abs_self _)

omit [NeZero n] in
lemma Hnn (T t ω) : 0 ≤ G.H L T t ω :=
  avg_nn fun _ => G.read_nn _ _ (fun _ => sq_nonneg _) _ _

omit [NeZero n] in
lemma Hcont {ω} (hg : G.Good L T ω) : Continuous (fun t => G.H L T t ω) :=
  (continuous_finsetSum _ fun i _ => (primitive (hg i)).div_const _).div_const _

omit [NeZero n] in
lemma Hmono {ω} (hg : G.Good L T ω) : Monotone (fun t => G.H L T t ω) :=
  fun _ _ h => avg_mono fun i => G.read_mono (fun _ => sq_nonneg _) i ω (hg i) h

omit [NeZero n] in
lemma Vmeas (T t j i) : Measurable[F t] (G.V L T t j i) :=
  G.read_meas T t i (L.sq_meas j)

omit [NeZero n] in
lemma fastest_meas (T t) : Measurable[F t] (fastest (G.V L T t)) :=
  Measurable.iSup fun j =>
    (Finset.measurable_fun_sum _ fun i _ => G.Vmeas L T t j i).div_const _

omit [NeZero n] in
lemma Hmeas (T t) : Measurable[F t] (G.H L T t) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    G.read_meas T t i (L.weight.pow_const 2)).div_const _

/-- The moment assumptions for the occupation measures. The explicit path
integrability in `good` prevents zero defaults for divergent Bochner integrals. -/
structure Budget (T : ℝ≥0) (ν : Measure Ω₁) (r E : ℝ) : Prop where
  rpos : 0 < r
  epos : 0 < E
  good : ∀ᵐ ω ∂ν, G.Good L T ω
  indep : ∀ j, iIndepFun (G.V L T T j) ν
  mean : ∀ j, (∫ ω, sample (G.V L T T) j ω ∂ν) ≤ r^2
  weight : Integrable (G.H L T T) ν
  budget : (∫ ω, G.H L T T ω ∂ν) ≤ E

omit [IsProbabilityMeasure ν] [NeZero n] in
lemma clocks (h : G.Budget L T ν r E) :
    Clocks ν L.wDist M r E (G.V L T T) (G.H L T T) := by
  refine ⟨h.rpos,h.epos,fun j i => (G.Vmeas L T T j i).mono (F.le _) le_rfl,
    h.indep, G.V_bound L T T, h.mean, G.Hnn L T T, h.weight,h.budget,?_⟩
  intro j k u _ hd
  filter_upwards [h.good] with ω hw
  unfold sample H
  rw [← avg_mul, ← avg_mul, ← avg_add]
  refine avg_mono fun i => ?_
  unfold V readAt
  rw [min_self, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((G.sqInt L k i ω T).const_mul _) ((hw i).const_mul _)]
  refine div_le_div_of_nonneg_right (integral_mono (G.sqInt L j i ω T)
    (((G.sqInt L k i ω T).const_mul _).add ((hw i).const_mul _)) ?_) (by positivity)
  intro s
  rcases G.rv i s ω with e | e
  · simp [row,e]
  · simpa [row,e] using L.cover_sq hd (s,G.X i s ω)

open Classical in
/-- Normalize each clock by its expectation bound. On the exceptional
null set of nonintegrable paths use the zero clock at all times. -/
def combined (T : ℝ≥0) (v E : ℝ) (t : ℝ≥0) (ω : Ω₁) :=
  if G.Good L T ω then fastest (G.V L T t) ω / v^2 + G.H L T t ω / E else 0

omit [IsProbabilityMeasure ν] [NeZero n] in
lemma combined_adapted [F.IsComplete ν] (h : G.Budget L T ν r E) (v : ℝ) :
    Adapted F (G.combined L T v E) := by
  classical
  intro t
  have hm : MeasurableSet[F t] {ω | G.Good L T ω} :=
    by simpa only [compl_ofPred,not_not] using
      (Filtration.IsComplete.measurableSet_of_null (𝓕 := F) (μ := ν)
      (ae_iff.mp h.good) t).compl
  exact (((G.fastest_meas L T t).div_const _).add
    ((G.Hmeas L T t).div_const _)).ite hm measurable_const

lemma combined_cont (T v E) (ω) : Continuous (fun t => G.combined L T v E t ω) := by
  by_cases hg : G.Good L T ω
  · simp only [combined,ite_eq_left hg]
    exact ((G.Vcont L T ω).div_const _).add ((G.Hcont L hg).div_const _)
  · simp [combined,hg]; exact continuous_const

lemma combined_mono (T v) (he : 0 < E) (ω) :
    Monotone (fun t => G.combined L T v E t ω) := by
  intro s t hst
  by_cases hg : G.Good L T ω
  · simp only [combined,ite_eq_left hg]
    exact add_le_add (div_le_div_of_nonneg_right (G.Vmono L T ω hst) (sq_nonneg _))
      (div_le_div_of_nonneg_right (G.Hmono L hg hst) he.le)
  · simp [combined,hg]

omit [NeZero n] in
lemma combined_zero (T v E ω) : G.combined L T v E 0 ω = 0 := by
  simp [combined,fastest,sample,V,H,readAt,dt,avg]

lemma combined_terminal (C : Nets L.wDist N) (h : G.Budget L T ν r E) :
    let v := radius N n M r E
    Integrable (G.combined L T v E T) ν ∧
    (∫ ω, G.combined L T v E T ω ∂ν) ≤ 2 := by
  intro v
  have ha := G.clocks L h
  have he : G.combined L T v E T =ᵐ[ν]
      fun ω => fastest (G.V L T T) ω / v^2 + G.H L T T ω / E := by
    filter_upwards [h.good] with ω hw
    simp [combined,hw]
  refine ⟨((ha.int.div_const _).add (h.weight.div_const _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add (ha.int.div_const _) (h.weight.div_const _),
    integral_div, integral_div]
  have hv : v^2 = radiusSq N n M r E := sq_sqrt (ha.pos C).le
  rw [hv]
  linarith [(div_le_one (ha.pos C)).2 (clock_bound C ha), (div_le_one h.epos).2 h.budget]


/-- Flatten the independent coordinates in subject-major order. -/
def field (φ : Point d → Fin d → ℝ) (p : Fin (n*d)) (s : ℝ≥0) (ω : Ω₁) :=
  let ij := (finProdFinEquiv : Fin n × Fin d ≃ Fin (n*d)).symm p
  G.R ij.1 s ω * φ (s,G.X ij.1 s ω) ij.2

omit [NeZero n] in
lemma field_pred (T : ℝ≥0) (j p) : L2Pred F ν T (G.field (L.ψ j) p) := by
  let ij := (finProdFinEquiv : Fin n × Fin d ≃ Fin (n*d)).symm p
  apply pred_atRisk_borel (G.ra ij.1) (G.rc ij.1) (G.rv ij.1) (G.xa ij.1)
    (G.xc ij.1) ((measurable_pi_apply ij.2).comp (L.test j)) (abs_nonneg M)
  intro t _ x
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp ((Finset.single_le_sum
    (f := fun l => (L.ψ j (t,x) l)^2) (fun l _ => sq_nonneg _) (Finset.mem_univ ij.2)).trans
    (L.bound j (t,x)))

private lemma bracket (T : ℝ≥0) {s} (hs : s ≤ T) (ω : Ω₁)
    (φ : Point d → Fin d → ℝ) (hm : Measurable φ)
    {a : ℝ} (hb : ∀ x, energy (φ x) ≤ a) :
    clockVec s (G.field φ) ω = (n:ℝ)*((T:ℝ)+1) *
      avg (fun i => G.readAt T s (fun x => energy (φ x)) i ω) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ht : 0 < (T:ℝ)+1 := by positivity
  let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  rw [clockVec, ← e.sum_comp, Fintype.sum_prod_type, avg]
  simp only [readAt, min_eq_right hs]
  rw [← Finset.sum_div, mul_comm (n:ℝ), mul_assoc, mul_div_cancel₀ _ hn.ne',
    mul_div_cancel₀ _ ht.ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfi (l : Fin d) :
      Integrable (fun t => (G.R i t ω * φ (t,G.X i t ω) l)^2) (dt s) := by
    have hi := G.row_int (((measurable_pi_apply l).comp hm).pow_const 2) (abs_nonneg a)
      (fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (f := fun k => (φ x k)^2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ l)).trans ((hb x).trans (le_abs_self _))) i ω s
    refine hi.congr (ae_of_all _ fun t => ?_)
    rcases G.rv i t ω with h | h <;> simp [row,h]
  unfold clock
  simp only [field, e, Equiv.symm_apply_apply]
  rw [← integral_finsetSum _ (fun l _ => hfi l)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  rcases G.rv i t ω with h | h <;> simp [h,row,energy]

lemma bracket_start {v : ℝ} (hv : 0 < v) (he : 0 < E) (j)
    {ω} (hg : G.Good L T ω) {s} (hs : s ≤ T) :
    clockVec s (G.field (L.ψ j)) ω ≤
      (n:ℝ)*((T:ℝ)+1)*v^2*G.combined L T v E s ω := by
  rw [G.bracket T hs ω _ (L.test j) (L.bound j), combined, ite_eq_left hg, mul_assoc _ (v^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hv.ne')]
  exact (le_ciSup (G.Vbdd L T s ω) j).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg v) (div_nonneg (G.Hnn L T s ω) he.le)))

lemma bracket_diff {v : ℝ} (he : 0 < E) {j k u} (hd : L.wDist j k u)
    {ω} (hg : G.Good L T ω) {s} (hs : s ≤ T) :
    clockVec s ((-1:ℝ) • G.field (L.ψ k) + G.field (L.ψ j)) ω ≤
      (n:ℝ)*((T:ℝ)+1)*E*u^2*G.combined L T v E s ω := by
  let φ := L.ψ j - L.ψ k
  have hφ : (-1:ℝ) • G.field (L.ψ k) + G.field (L.ψ j) = G.field φ := by
    funext p t x
    simp only [field,φ,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have hb (x) : energy (φ x) ≤ 4*M^2 := by
    have h : energy (φ x) ≤ 2 * energy (L.ψ j x) + 2 * energy (L.ψ k x) := by
      unfold energy
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [φ,Pi.sub_apply]
      nlinarith [sq_nonneg (L.ψ j x i + L.ψ k x i)]
    linarith [L.bound j x,L.bound k x]
  rw [hφ,G.bracket T hs ω φ ((L.test j).sub (L.test k)) hb, combined, ite_eq_left hg]
  let y := fastest (G.V L T s) ω / v^2
  have hy : 0 ≤ y := div_nonneg (G.Vnn L T s ω) (sq_nonneg _)
  have eq : (n:ℝ)*((T:ℝ)+1)*E*u^2*(y+G.H L T s ω/E) =
      (n:ℝ)*((T:ℝ)+1)*(u^2*G.H L T s ω) + (n:ℝ)*((T:ℝ)+1)*E*u^2*y := by
    field_simp
    ring
  rw [eq]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  unfold H
  rw [← avg_mul]
  refine avg_mono fun i => ?_
  unfold readAt
  rw [min_eq_right hs, ← mul_div_assoc, ← integral_const_mul]
  have hi := (hg i).mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Ioc le_rfl hs))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ (G.row_nn (fun _ => energy_nn _) i ω))
    (hi.const_mul _) (ae_of_all _ fun t => ?_)
  rcases G.rv i t ω with h | h
  · simp [row,h]
  · simpa [row,φ,h] using hd (t,G.X i t ω)

end Cohort

/-- Part 3. The joint Brownian vector and the integrand use the same
Fin n × Fin d ordering. The sum of coordinate integrals is the sum of the
n subject integrals. The two clocks are normalized by T+1. -/
theorem part3_joint [NeZero n] [F.IsComplete ν] (G : Cohort F n d) (L : Tests (Point d) d M)
    (C : Nets L.wDist N) (h : G.Budget L T ν r E)
    (hJ : IntegrableOn (height N) (Ioc 0 (radius N n M r E / √E)))
    {W : Fin (n*d) → ℝ≥0 → Ω₁ → ℝ} (hW : IsBrownianVec W F ν)
    {K t : ℝ} (hk : 1 ≤ K) (ht : 0 < t) :
    ν.real {ω | ∃ j, t < |(√(n:ℝ))⁻¹ * itoIntVec hW T (G.field (L.ψ j)) ω|} ≤
    2/K + 12 * √(K*((T:ℝ)+1)) * J N n M r E / t := by
  let v := radius N n M r E
  have hv : 0 < v := sqrt_pos.2 ((G.clocks L h).pos C)
  obtain ⟨hi,hmean⟩ := G.combined_terminal L C h
  refine stopped_bound C hW (fun j => G.field (L.ψ j)) (G.field_pred L T)
    (G.combined L T v E) (G.combined_adapted L h v) (G.combined_cont L T v E)
    (G.combined_mono L T v h.epos) (G.combined_zero L T v E) hi hmean
    hv h.epos (Nat.cast_pos.mpr (NeZero.pos n)) hJ ?_ ?_ hk ht
  · intro j
    filter_upwards [h.good] with ω hg s hs
    exact G.bracket_start L hv h.epos j hg hs
  · intro j k u _ hd
    filter_upwards [h.good] with ω hg s hs
    exact G.bracket_diff L h.epos hd hg hs

variable {B : Fin n × Fin d → ℝ≥0 → Ω₁ → ℝ}

def flatten (B : Fin n × Fin d → ℝ≥0 → Ω₁ → ℝ) (p : Fin (n*d)) :=
  B (finProdFinEquiv.symm p)

omit [IsProbabilityMeasure ν] in
lemma subject (h : IsBrownianVec (flatten B) F ν) (i : Fin n) :
    IsBrownianVec (fun l => B (i,l)) F ν := by
  let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  let a (l : Fin d) := e (i,l)
  have hinj : Function.Injective a := fun _ _ he => congrArg Prod.snd (e.injective he)
  have eq : (fun l => B (i,l)) = (fun l => flatten B (a l)) := by
    funext l; simp [flatten,a,e]
  rw [eq]
  refine ⟨fun l => h.coord _,fun s t hst => (h.indep s t hst).precomp hinj,?_⟩
  intro s t hst
  exact indep_of_indep_of_le_right (h.future s t hst)
    (MeasurableSpace.comap_le_comap_of_eq_comp (fun x l => x (a l))
      (Measurable.of_eval fun l => measurable_pi_apply _) rfl)

def subjectField (G : Cohort F n d) (L : Tests (Point d) d M) (j : ℕ) (i : Fin n)
    (l : Fin d) (s : ℝ≥0) (ω : Ω₁) := G.R i s ω * L.ψ j (s,G.X i s ω) l

lemma group_subjects (G : Cohort F n d) (L : Tests (Point d) d M)
    (h : IsBrownianVec (flatten B) F ν) (T : ℝ≥0) (j : ℕ) :
    itoIntVec h T (G.field (L.ψ j)) =
      ∑ i, itoIntVec (subject h i) T (subjectField G L j i) := by
  let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  unfold itoIntVec
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have eq : flatten B (e (i,l)) = B (i,l) := by simp [flatten,e]
  have ef : G.field (L.ψ j) (e (i,l)) = subjectField G L j i l := by
    funext s ω
    simp [Cohort.field,e,subjectField]
  rw [ef]
  exact (show ∀ (x y : ℝ≥0 → Ω₁ → ℝ) (hx : IsAdaptedBrownian x F ν)
    (hy : IsAdaptedBrownian y F ν), x = y →
      itoInt hx T (subjectField G L j i l) = itoInt hy T (subjectField G L j i l)
    from fun x y hx hy hxy => by subst y; rfl) _ _ _ _ eq

/-- Part 3 in subject coordinates. The joint form above also controls the
union of the exceedance events without any boundedness convention for sSup. -/
theorem part3 [NeZero n] [F.IsComplete ν] (G : Cohort F n d) (L : Tests (Point d) d M)
    (C : Nets L.wDist N) (h : G.Budget L T ν r E)
    (hJ : IntegrableOn (height N) (Ioc 0 (radius N n M r E / √E)))
    (hB : IsBrownianVec (flatten B) F ν)
    {K t : ℝ} (hk : 1 ≤ K) (ht : 0 < t) :
    ν.real {ω | t < ⨆ j, |(√(n:ℝ))⁻¹ *
      ∑ i, itoIntVec (subject hB i) T (subjectField G L j i) ω|} ≤
      2/K + 12 * √(K*((T:ℝ)+1)) * J N n M r E / t := by
  have he (j) : ∀ᵐ ω ∂ν, itoIntVec hB T (G.field (L.ψ j)) ω =
      ∑ i, itoIntVec (subject hB i) T (subjectField G L j i) ω := by
    rw [group_subjects G L hB T j]
    exact Lp.coeFn_fun_finsetSum _ _
  refine le_trans ?_ (part3_joint G L C h hJ hB hk ht)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr he] with ω hw hω
  by_contra bad
  apply (not_le.mpr hω)
  apply ciSup_le
  intro j
  rw [← hw j]
  exact le_of_not_gt fun hj => bad ⟨j,hj⟩

end Occupation
end StoppedClockChaining

#print axioms StoppedClockChaining.chain
#print axioms StoppedClockChaining.chain_J
#print axioms StoppedClockChaining.clock_bound
#print axioms StoppedClockChaining.empirical_bound
#print axioms StoppedClockChaining.clock_lipschitz
#print axioms StoppedClockChaining.part1
#print axioms StoppedClockChaining.part2
#print axioms StoppedClockChaining.stopped_bound
#print axioms StoppedClockChaining.Cohort.bracket_start
#print axioms StoppedClockChaining.Cohort.bracket_diff
#print axioms StoppedClockChaining.part3_joint
#print axioms StoppedClockChaining.group_subjects
#print axioms StoppedClockChaining.part3
