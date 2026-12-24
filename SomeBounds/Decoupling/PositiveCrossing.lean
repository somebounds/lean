module

public import SomeBounds.Decoupling.Rows

/-!
# A first crossing for a positive function of independent entries

Start with a set of labels, and remove one label at a time. At each
removal the paths that cease to cross pay for the new entry only once.
The other entries can then be resampled independently.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Crossing
open Rows

variable {I E : Type*} [Fintype I] [MeasurableSpace E]
  {F : Finset I → (I → E) → ℝ} {q : ℝ}

structure Positive (F : Finset I → (I → E) → ℝ) : Prop where
  empty : ∀ x, F ∅ x = 0
  mono : ∀ ⦃s t⦄, s ⊆ t → ∀ x, F s x ≤ F t x
  sub : ∀ s t x, F (s ∪ t) x ≤ F s x + F t x
  uses : ∀ s x y, (∀ i ∈ s, x i = y i) → F s x = F s y
  meas : ∀ s, Measurable (F s)

omit [Fintype I] in
lemma Positive.nn (h : Positive F) (s x) : 0 ≤ F s x :=
  (h.empty x).symm.le.trans (h.mono (empty_subset s) x)

variable {P : I → Measure E} [∀ i, IsProbabilityMeasure (P i)]

/-- If the expected cost over all the unused entries is nonpositive at
a crossing, the expected cost on paths crossing by any given set is too. -/
lemma first (h : Positive F) {a : ℝ} (ha : 0 ≤ a)
    {g : (I → E) → ℝ} (hg : Integrable g (Measure.pi P))
    (step : ∀ s i x, F s x ≤ a → a < F (insert i s) x →
      marginal P (insert i s)ᶜ g x ≤ 0) (t : Finset I) :
    (∫ x, {y | a < F t y}.indicator g x ∂Measure.pi P) ≤ 0 := by
  induction t using Finset.induction_on with
  | empty => simp [h.empty,not_lt.mpr ha]
  | @insert i s _ ih =>
    let A := {x | F s x ≤ a ∧ a < F (insert i s) x}
    have mA : MeasurableSet A := (measurableSet_le (h.meas s) measurable_const).inter
      (measurableSet_lt measurable_const (h.meas _))
    have hA : (∫ x, A.indicator g x ∂Measure.pi P) ≤ 0 := by
      rw [← integral_marginal (insert i s)ᶜ (hg.indicator mA)]
      apply integral_nonpos
      intro x
      have mem (y) : draw (insert i s)ᶜ x y ∈ A ↔ x ∈ A := by
        have eq (u : Finset I) (hu : u ⊆ insert i s) : F u (draw (insert i s)ᶜ x y) = F u x :=
          h.uses u _ _ fun j hj => by
            rw [draw,ite_eq_right (show j ∉ (insert i s)ᶜ by simpa only [mem_compl,not_not] using hu hj)]
        simp only [A,Set.mem_ofPred_eq,eq s (subset_insert _ _),eq (insert i s) (Subset.refl _)]
      by_cases hx : x ∈ A
      · change marginal P (insert i s)ᶜ (A.indicator g) x ≤ 0
        refine le_trans (le_of_eq ?_) (step s i x hx.1 hx.2)
        exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
          Set.indicator_of_mem ((mem y).mpr hx) _)
      · change marginal P (insert i s)ᶜ (A.indicator g) x ≤ 0
        apply integral_nonpos
        intro y
        exact (Set.indicator_of_notMem ((mem y).not.mpr hx) g).le
    have split : {x | a < F (insert i s) x}.indicator g =
        (fun x => {y | a < F s y}.indicator g x + A.indicator g x) := by
      funext x
      by_cases hx : a < F s x
      · simp [Set.indicator,A,hx,not_le.mpr hx,hx.trans_le (h.mono (subset_insert i s) x)]
      · simp [Set.indicator,A,hx,le_of_not_gt hx]
    rw [split, integral_add (hg.indicator (measurableSet_lt measurable_const (h.meas _)))
      (hg.indicator mA)]
    exact add_nonpos ih hA

lemma three {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (h : t ≤ a + b + c) (hq : 0 ≤ q) :
    t^q ≤ 3^q * (a^q + b^q + c^q) := by
  let z := max a (max b c)
  have h₁ : a ≤ z := le_max_left _ _
  have h₂ : b ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : c ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  have hu := Real.rpow_le_rpow ht (show t ≤ 3 * z by linarith) hq
  rw [Real.mul_rpow (by norm_num) (ha.trans h₁)] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hna := Real.rpow_nonneg ha q
  have hnb := Real.rpow_nonneg hb q
  have hnc := Real.rpow_nonneg hc q
  unfold z
  rcases max_choice a (max b c) with he|he
  · rw [he]; linarith
  rw [he]
  rcases max_choice b c with he'|he' <;> rw [he'] <;> linarith

def constant (q : ℝ) : ℝ := (2*3^q) * ((2*3^q)^q + 1)

lemma constant_one (hq : 0 ≤ q) : 1 ≤ constant q := by
  have h : 1 ≤ (3:ℝ)^q := Real.one_le_rpow (by norm_num) hq
  exact one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_left (by positivity))

/-- The mean and an upper bound on every singleton control the qth moment.
The constant is independent of the number of entries. -/
theorem moment (h : Positive F) {D : (I → E) → ℝ} (hd : ∀ x, 0 ≤ D x)
    (hs : ∀ i x, F {i} x ≤ D x) (hq : 0 < q)
    (hf : Integrable (F univ) (Measure.pi P))
    (hfq : Integrable (fun x => F univ x ^ q) (Measure.pi P))
    (hdq : Integrable (fun x => D x ^ q) (Measure.pi P)) :
    (∫ x, F univ x ^ q ∂Measure.pi P) ≤
      constant q * ((∫ x, F univ x ∂Measure.pi P)^q + ∫ x, D x ^ q ∂Measure.pi P) := by
  let μ := Measure.pi P
  let m := ∫ x, F univ x ∂μ
  let H := ∫ x, F univ x ^ q ∂μ
  let c := (3:ℝ)^q
  have hc : 0 < c := by unfold c; positivity
  have hm : 0 ≤ m := integral_nonneg (h.nn univ)
  have hH : 0 ≤ H := integral_nonneg fun x => Real.rpow_nonneg (h.nn _ _) _
  have hD : 0 ≤ ∫ x, D x ^ q ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hd _) _
  rcases hm.eq_or_lt with hm|hm
  · have hz : F univ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (h.nn univ) hf).mp hm.symm
    have he : H = 0 := by
      refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [hz] with x hx
      simp [hx,Real.zero_rpow hq.ne']
    change H ≤ constant q * (m^q + ∫ x, D x ^ q ∂μ)
    rw [he,← hm]
    exact mul_nonneg (zero_le_one.trans (constant_one hq.le))
      (add_nonneg (Real.rpow_nonneg le_rfl _) hD)
  let a := 2*c*m
  let b := H/(2*m)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hba : b*a = c*H := by unfold a b; field_simp
  let g := fun x => F univ x ^ q - c * (a^q + D x ^ q) - b * F univ x
  have h1 : Integrable (fun x => a^q + D x ^ q) μ := (integrable_const _).add hdq
  have h2 : Integrable (fun x => F univ x ^ q - c * (a^q + D x ^ q)) μ :=
    hfq.sub (h1.const_mul c)
  have hg : Integrable g μ := h2.sub (hf.const_mul b)
  have step (s : Finset I) (i : I) (x : I → E) (hx : F s x ≤ a) (hi : a < F (insert i s) x) :
      marginal P (insert i s)ᶜ g x ≤ 0 := by
    let A := insert i s
    let z := draw Aᶜ x
    have bound (y : I → E) : g (z y) ≤ c * F univ y ^ q - b*a := by
      have eq (u : Finset I) (hu : u ⊆ A) : F u (z y) = F u x :=
        h.uses u _ _ fun j hj => by simp [z,draw,hu hj]
      have ht : F Aᶜ (z y) = F Aᶜ y :=
        h.uses _ _ _ fun j hj => by simp [z,draw,hj]
      have he : F univ (z y) ≤ a + D (z y) + F univ y := by
        calc
          _ = F (A ∪ Aᶜ) (z y) := by rw [union_compl]
          _ ≤ F A (z y) + F Aᶜ (z y) := h.sub _ _ _
          _ ≤ _ := by
            rw [ht]
            refine add_le_add ?_ (h.mono (subset_univ _) _)
            rw [show A = s ∪ {i} by ext; simp [A]]
            exact (h.sub _ _ _).trans (add_le_add
              ((eq _ (subset_insert i s)).le.trans hx) (hs _ _))
      have hu : a ≤ F univ (z y) := hi.le.trans
        ((eq A (Subset.refl _)).symm.le.trans (h.mono (subset_univ _) _))
      have hw := three ha.le (hd _) (h.nn _ _) (h.nn _ _) he hq.le
      change _ ≤ c * _ at hw
      dsimp only [g]
      linarith only [hw,mul_le_mul_of_nonneg_left hu hb]
    change (∫ y, g (z y) ∂μ) ≤ 0
    by_cases hz : Integrable (fun y => g (z y)) μ
    · refine (integral_mono hz ((hfq.const_mul c).sub (integrable_const (b*a))) bound).trans ?_
      change (∫ y, c * F univ y ^ q - b*a ∂Measure.pi P) ≤ 0
      rw [integral_sub (hfq.const_mul c) (integrable_const (b*a)),integral_const_mul]
      simpa only [integral_const,probReal_univ,one_smul,hba,H,μ,sub_self] using (le_refl (0:ℝ))
    exact (integral_undef hz).le
  have hn : (∫ x, g x ∂μ) ≤ 0 := by
    have hi := first h ha.le hg step univ
    refine (integral_mono hg (hg.indicator (measurableSet_lt measurable_const (h.meas univ)))
      ?_).trans hi
    intro x
    by_cases hx : a < F univ x
    · exact (Set.indicator_of_mem (show x ∈ {y | a < F univ y} from hx) g).symm.le
    rw [Set.indicator_of_notMem (show x ∉ {y | a < F univ y} from hx)]
    have hw := three ha.le (hd x) (le_refl 0) (h.nn univ x)
      ((le_of_not_gt hx).trans (show a ≤ a + D x + 0 by simpa using hd x)) hq.le
    rw [Real.zero_rpow hq.ne',add_zero] at hw
    exact sub_nonpos.mpr ((sub_nonpos.mpr hw).trans (mul_nonneg hb (h.nn _ _)))
  unfold g at hn
  rw [integral_sub h2 (hf.const_mul b),integral_sub hfq (h1.const_mul c),
    integral_const_mul,integral_add (integrable_const _) hdq,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hn
  change H - c * (a^q + (∫ x, D x ^ q ∂μ)) - b*m ≤ 0 at hn
  have hbm : b*m = H/2 := by unfold b; field_simp
  rw [hbm,show a^q = (2*c)^q * m^q from Real.mul_rpow (by positivity) hm.le] at hn
  change H ≤ (2*c) * ((2*c)^q+1) * (m^q + ∫ x, D x ^ q ∂μ)
  linarith only [hn,mul_nonneg hc.le (Real.rpow_nonneg hm.le q),
    mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (show 0 ≤ 2*c by positivity) q)) hD]

end SomeBounds.Decoupling.LargeTerms.Crossing
end
