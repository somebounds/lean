import SomeBounds.Chaining.GenericChaining.Width

/-!
# Gaussian width of the product embedding for Chevet's inequality

For bounded sets `S ⊆ ℝ^m` and `T ⊆ ℝ^n`, embed a pair as
`y(v, w) = (rad(T) v, rad(S) w) ∈ ℝ^(m+n)`. Squared distances add across
the two blocks, so the diameter of the range is at most
`2√2 rad(S) rad(T)`. A standard Gaussian vector on `ℝ^(m+n)` splits
into independent standard Gaussian blocks, and its inner product with
`y(v, w)` splits the same way. Hence the support function of the range
is the weighted sum of the two support functions, and the width of the
range is exactly `rad(T) w(S) + rad(S) w(T)`.

This is the Gaussian process `Y_{uv} = ⟨g, u⟩ rad(S) + ⟨h, v⟩ rad(T)` in
the proof of Vershynin, *High-Dimensional Probability* (2018), Theorem
8.7.1, realized on a single Gaussian vector in `ℝ^(m+n)`. Support
functions of nonempty bounded sets are integrable by `integrable_support`,
so no integrability hypotheses are needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace GenericChaining

variable {m n : ℕ}

/-- The scaled concatenation `(a v, b w)` in `ℝ^(m+n)`. -/
def prodEmbed (a b : ℝ) (v : V m) (w : V n) : V (m + n) :=
  (EuclideanSpace.equiv (Fin (m + n)) ℝ).symm
    (Fin.append (fun i : Fin m ↦ a * v i) (fun j : Fin n ↦ b * w j))

/-- The first `m` coordinates of a vector in `ℝ^(m+n)`. -/
def projLeft (m n : ℕ) (g : V (m + n)) : V m :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ g (Fin.castAdd n i))

/-- The last `n` coordinates of a vector in `ℝ^(m+n)`. -/
def projRight (m n : ℕ) (g : V (m + n)) : V n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ g (Fin.natAdd m j))

/-- The range of `y(v, w) = (rad(T) v, rad(S) w)` over `S × T`. -/
def productRange (S : Set (V m)) (T : Set (V n)) : Set (V (m + n)) :=
  Set.image2 (prodEmbed (setRad T) (setRad S)) S T

theorem setRad_nonneg {d : ℕ} (T : Set (V d)) : 0 ≤ setRad T :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x)

/-- Squared distances add across the two blocks. -/
theorem norm_prodEmbed_sub_sq (a b : ℝ) (v v' : V m) (w w' : V n) :
    ‖prodEmbed a b v w - prodEmbed a b v' w'‖ ^ 2 =
      a ^ 2 * ‖v - v'‖ ^ 2 + b ^ 2 * ‖w - w'‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [prodEmbed, Real.norm_eq_abs]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [prodEmbed, Real.norm_eq_abs]; ring

theorem dist_prodEmbed_sq (a b : ℝ) (v v' : V m) (w w' : V n) :
    dist (prodEmbed a b v w) (prodEmbed a b v' w') ^ 2 =
      a ^ 2 * dist v v' ^ 2 + b ^ 2 * dist w w' ^ 2 := by
  simp only [dist_eq_norm]
  exact norm_prodEmbed_sub_sq a b v v' w w'

/-- The inner product with `y(v, w)` splits across the two blocks. -/
theorem inner_prodEmbed (g : V (m + n)) (a b : ℝ) (v : V m) (w : V n) :
    ⟪g, prodEmbed a b v w⟫ = a * ⟪projLeft m n g, v⟫ + b * ⟪projRight m n g, w⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [prodEmbed, projLeft]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [prodEmbed, projRight]; ring

theorem measurable_projLeft (m n : ℕ) : Measurable (projLeft m n) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (EuclideanSpace.proj (Fin.castAdd n i)).continuous.measurable)

theorem measurable_projRight (m n : ℕ) : Measurable (projRight m n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun j ↦ (EuclideanSpace.proj (Fin.natAdd m j)).continuous.measurable)

/-- The first block of a standard Gaussian vector is standard Gaussian. -/
theorem map_projLeft_stdGaussian (m n : ℕ) :
    (stdGaussian (V (m + n))).map (projLeft m n) = stdGaussian (V m) := by
  show (stdGaussian (V (m + n))).map
      (fun g : V (m + n) ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ g (Fin.castAdd n i))) =
      stdGaussian (V m)
  let eL : (Fin m → ℝ) → V m := (EuclideanSpace.equiv (Fin m) ℝ).symm
  rw [← map_pi_eq_stdGaussian (ι := Fin (m + n)), ← map_pi_eq_stdGaussian (ι := Fin m)]
  have hmeas_p : Measurable (fun g : V (m + n) ↦ eL (fun i ↦ g (Fin.castAdd n i))) :=
    measurable_projLeft m n
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin (m + n) → ℝ) → V (m + n)) :=
    (EuclideanSpace.equiv (Fin (m + n)) ℝ).symm.continuous.measurable
  have hmeas_toLp_m : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → V m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.measurable
  rw [Measure.map_map hmeas_p hmeas_toLp]
  have hcomp : (fun g : V (m + n) ↦ eL (fun i ↦ g (Fin.castAdd n i))) ∘ (WithLp.toLp 2) =
      (WithLp.toLp 2) ∘ (fun f : Fin (m + n) → ℝ ↦ fun i : Fin m ↦ f (Fin.castAdd n i)) := by
    ext f i; rfl
  rw [hcomp, ← Measure.map_map hmeas_toLp_m (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)]
  congr 1
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castAdd n i))
    (MeasurableSet.univ_pi hs)]
  let t : Fin (m + n) → Set ℝ := Fin.addCases s (fun _ ↦ Set.univ)
  have hpre : (fun f : Fin (m + n) → ℝ ↦ fun i : Fin m ↦ f (Fin.castAdd n i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hf k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa [t] using hf i
      · simp [t]
    · intro hf i
      simpa [t] using hf (Fin.castAdd n i)
  rw [hpre, Measure.pi_pi, Fin.prod_univ_add]
  simp [t]

/-- The second block of a standard Gaussian vector is standard Gaussian. -/
theorem map_projRight_stdGaussian (m n : ℕ) :
    (stdGaussian (V (m + n))).map (projRight m n) = stdGaussian (V n) := by
  show (stdGaussian (V (m + n))).map
      (fun g : V (m + n) ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ g (Fin.natAdd m j))) =
      stdGaussian (V n)
  let eR : (Fin n → ℝ) → V n := (EuclideanSpace.equiv (Fin n) ℝ).symm
  rw [← map_pi_eq_stdGaussian (ι := Fin (m + n)), ← map_pi_eq_stdGaussian (ι := Fin n)]
  have hmeas_p : Measurable (fun g : V (m + n) ↦ eR (fun j ↦ g (Fin.natAdd m j))) :=
    measurable_projRight m n
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin (m + n) → ℝ) → V (m + n)) :=
    (EuclideanSpace.equiv (Fin (m + n)) ℝ).symm.continuous.measurable
  have hmeas_toLp_n : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → V n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable
  rw [Measure.map_map hmeas_p hmeas_toLp]
  have hcomp : (fun g : V (m + n) ↦ eR (fun j ↦ g (Fin.natAdd m j))) ∘ (WithLp.toLp 2) =
      (WithLp.toLp 2) ∘ (fun f : Fin (m + n) → ℝ ↦ fun j : Fin n ↦ f (Fin.natAdd m j)) := by
    ext f j; rfl
  rw [hcomp, ← Measure.map_map hmeas_toLp_n (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)]
  congr 1
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.natAdd m j))
    (MeasurableSet.univ_pi hs)]
  let t : Fin (m + n) → Set ℝ := Fin.addCases (fun _ ↦ Set.univ) s
  have hpre : (fun f : Fin (m + n) → ℝ ↦ fun j : Fin n ↦ f (Fin.natAdd m j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hf k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [t]
      · simpa [t] using hf j
    · intro hf j
      simpa [t] using hf (Fin.natAdd m j)
  rw [hpre, Measure.pi_pi, Fin.prod_univ_add]
  simp [t]

/- A nonnegative multiple of a support function, bounded through its points. -/
private theorem mul_support_le {d : ℕ} {T : Set (V d)} (hne : T.Nonempty) {a c : ℝ}
    (ha : 0 ≤ a) {x : V d} (h : ∀ t ∈ T, a * ⟪x, t⟫ ≤ c) : a * support T x ≤ c := by
  rcases ha.eq_or_lt with rfl | hpos
  · obtain ⟨t, ht⟩ := hne
    simpa using h t ht
  · rw [mul_comm, ← le_div_iff₀ hpos]
    refine support_le hne fun t ht ↦ ?_
    rw [le_div_iff₀ hpos, mul_comm]
    exact h t ht

/-- The support function of the embedded product is the weighted sum of
the two support functions, evaluated on the two blocks. -/
theorem support_image2_prodEmbed {S : Set (V m)} {T : Set (V n)}
    (hS : S.Nonempty) (hSb : Bornology.IsBounded S)
    (hT : T.Nonempty) (hTb : Bornology.IsBounded T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g : V (m + n)) :
    support (Set.image2 (prodEmbed a b) S T) g =
      a * support S (projLeft m n g) + b * support T (projRight m n g) := by
  have hle : ∀ v ∈ S, ∀ w ∈ T, ⟪g, prodEmbed a b v w⟫ ≤
      a * support S (projLeft m n g) + b * support T (projRight m n g) := by
    intro v hv w hw
    rw [inner_prodEmbed]
    exact add_le_add (mul_le_mul_of_nonneg_left (inner_le_support hSb hv _) ha)
      (mul_le_mul_of_nonneg_left (inner_le_support hTb hw _) hb)
  have hbdd : BddAbove ((fun x ↦ ⟪g, x⟫) '' Set.image2 (prodEmbed a b) S T) := by
    refine ⟨a * support S (projLeft m n g) + b * support T (projRight m n g), ?_⟩
    rintro _ ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
    exact hle v hv w hw
  have hmem (v : V m) (hv : v ∈ S) (w : V n) (hw : w ∈ T) :
      a * ⟪projLeft m n g, v⟫ + b * ⟪projRight m n g, w⟫ ≤
        support (Set.image2 (prodEmbed a b) S T) g := by
    rw [← inner_prodEmbed]
    exact le_csSup hbdd ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀, hv₀⟩ := hS
    obtain ⟨w₀, hw₀⟩ := hT
    refine support_le (T := Set.image2 (prodEmbed a b) S T)
      ⟨_, v₀, hv₀, w₀, hw₀, rfl⟩ fun x hx ↦ ?_
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    exact hle v hv w hw
  · have h₁ (w : V n) (hw : w ∈ T) : a * support S (projLeft m n g) ≤
        support (Set.image2 (prodEmbed a b) S T) g - b * ⟪projRight m n g, w⟫ :=
      mul_support_le hS ha fun v hv ↦ by linarith [hmem v hv w hw]
    have h₂ : b * support T (projRight m n g) ≤
        support (Set.image2 (prodEmbed a b) S T) g - a * support S (projLeft m n g) :=
      mul_support_le hT hb fun w hw ↦ by linarith [h₁ w hw]
    linarith

/-- The width of the embedded product is exactly the weighted sum of
the two widths. -/
theorem gaussWidth_image2_prodEmbed {S : Set (V m)} {T : Set (V n)}
    (hS : S.Nonempty) (hSb : Bornology.IsBounded S)
    (hT : T.Nonempty) (hTb : Bornology.IsBounded T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gaussWidth (Set.image2 (prodEmbed a b) S T) = a * gaussWidth S + b * gaussWidth T := by
  have hL := map_projLeft_stdGaussian m n
  have hR := map_projRight_stdGaussian m n
  have hIL : Integrable (fun g ↦ support S (projLeft m n g)) (stdGaussian (V (m + n))) := by
    have h := integrable_support hS hSb
    rw [← hL] at h
    exact h.comp_measurable (measurable_projLeft m n)
  have hIR : Integrable (fun g ↦ support T (projRight m n g)) (stdGaussian (V (m + n))) := by
    have h := integrable_support hT hTb
    rw [← hR] at h
    exact h.comp_measurable (measurable_projRight m n)
  have hEL : ∫ g, support S (projLeft m n g) ∂stdGaussian (V (m + n)) = gaussWidth S := by
    rw [gaussWidth, ← hL, integral_map (measurable_projLeft m n).aemeasurable]
    exact (support_lipschitz hS hSb).continuous.aestronglyMeasurable
  have hER : ∫ g, support T (projRight m n g) ∂stdGaussian (V (m + n)) = gaussWidth T := by
    rw [gaussWidth, ← hR, integral_map (measurable_projRight m n).aemeasurable]
    exact (support_lipschitz hT hTb).continuous.aestronglyMeasurable
  show ∫ g, support (Set.image2 (prodEmbed a b) S T) g ∂stdGaussian (V (m + n)) = _
  simp_rw [support_image2_prodEmbed hS hSb hT hTb ha hb]
  rw [integral_add (hIL.const_mul a) (hIR.const_mul b), integral_const_mul, integral_const_mul,
    hEL, hER]

/-- **Width of the product range.** For nonempty bounded `S` and `T`,
the range of `y(v, w) = (rad(T) v, rad(S) w)` has width exactly
`rad(T) w(S) + rad(S) w(T)`. -/
theorem gaussWidth_productRange {S : Set (V m)} {T : Set (V n)}
    (hS : S.Nonempty) (hSb : Bornology.IsBounded S)
    (hT : T.Nonempty) (hTb : Bornology.IsBounded T) :
    gaussWidth (productRange S T) = setRad T * gaussWidth S + setRad S * gaussWidth T :=
  gaussWidth_image2_prodEmbed hS hSb hT hTb (setRad_nonneg T) (setRad_nonneg S)

/-- The width bound in the form used for Chevet's inequality. -/
theorem gaussWidth_productRange_le {S : Set (V m)} {T : Set (V n)}
    (hS : S.Nonempty) (hSb : Bornology.IsBounded S)
    (hT : T.Nonempty) (hTb : Bornology.IsBounded T) :
    gaussWidth (productRange S T) ≤ gaussWidth S * setRad T + setRad S * gaussWidth T := by
  rw [gaussWidth_productRange hS hSb hT hTb, mul_comm (setRad T)]

/-- **Diameter of the product range.** Each block moves by at most twice
its radius, so distances in the range are at most `2√2 rad(S) rad(T)`. -/
theorem dist_productRange_le {S : Set (V m)} {T : Set (V n)}
    (hSb : Bornology.IsBounded S) (hTb : Bornology.IsBounded T)
    {y y' : V (m + n)} (hy : y ∈ productRange S T) (hy' : y' ∈ productRange S T) :
    dist y y' ≤ 2 * Real.sqrt 2 * setRad S * setRad T := by
  obtain ⟨v, hv, w, hw, rfl⟩ := hy
  obtain ⟨v', hv', w', hw', rfl⟩ := hy'
  have hv_le : ‖v - v'‖ ≤ 2 * setRad S :=
    (norm_sub_le _ _).trans (by linarith [norm_le_setRad hSb hv, norm_le_setRad hSb hv'])
  have hw_le : ‖w - w'‖ ≤ 2 * setRad T :=
    (norm_sub_le _ _).trans (by linarith [norm_le_setRad hTb hw, norm_le_setRad hTb hw'])
  have h1 : ‖v - v'‖ ^ 2 ≤ (2 * setRad S) ^ 2 := by
    nlinarith [hv_le, norm_nonneg (v - v')]
  have h2 : ‖w - w'‖ ^ 2 ≤ (2 * setRad T) ^ 2 := by
    nlinarith [hw_le, norm_nonneg (w - w')]
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs : (2 * Real.sqrt 2 * setRad S * setRad T) ^ 2 =
      8 * setRad S ^ 2 * setRad T ^ 2 := by
    calc _ = 4 * (Real.sqrt 2 ^ 2) * setRad S ^ 2 * setRad T ^ 2 := by ring
      _ = _ := by rw [hrt2]; ring
  have hsq : dist (prodEmbed (setRad T) (setRad S) v w) (prodEmbed (setRad T) (setRad S) v' w') ^ 2
      ≤ (2 * Real.sqrt 2 * setRad S * setRad T) ^ 2 := by
    rw [dist_eq_norm, norm_prodEmbed_sub_sq, hrhs]
    nlinarith [h1, h2, sq_nonneg (setRad S), sq_nonneg (setRad T)]
  have hnn : 0 ≤ 2 * Real.sqrt 2 * setRad S * setRad T := by
    have := setRad_nonneg S
    have := setRad_nonneg T
    positivity
  nlinarith [hsq, dist_nonneg (x := prodEmbed (setRad T) (setRad S) v w)
    (y := prodEmbed (setRad T) (setRad S) v' w'), hnn]

theorem diam_productRange_le {S : Set (V m)} {T : Set (V n)}
    (hSb : Bornology.IsBounded S) (hTb : Bornology.IsBounded T) :
    Metric.diam (productRange S T) ≤ 2 * Real.sqrt 2 * setRad S * setRad T := by
  have hnn : 0 ≤ 2 * Real.sqrt 2 * setRad S * setRad T := by
    have := setRad_nonneg S
    have := setRad_nonneg T
    positivity
  exact Metric.diam_le_of_forall_dist_le hnn fun _ hy _ hy' ↦ dist_productRange_le hSb hTb hy hy'

theorem isBounded_productRange {S : Set (V m)} {T : Set (V n)}
    (hSb : Bornology.IsBounded S) (hTb : Bornology.IsBounded T) :
    Bornology.IsBounded (productRange S T) := by
  refine Metric.isBounded_iff.mpr ⟨2 * Real.sqrt 2 * setRad S * setRad T, ?_⟩
  intro y hy y' hy'
  exact dist_productRange_le hSb hTb hy hy'

end GenericChaining
