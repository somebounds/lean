import SomeBounds.Decoupling.TableTransfer.SliceNext

/-!
# Charge the terminal term to the sum over partitions

The partition used for a section can depend on the outer coordinates.
There is no factor for the number of possible labels or observations.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

variable (p R : ℝ)

def budget := ∑ i ∈ terms (univ : Finset D), summedTerm P h p i

def priceFactor (k r : ℕ) := (p ^ ((k : ℝ) + (r : ℝ) / 2)) ^ p

def amount (k : ℕ) (ds ms ws : List D) :=
  priceFactor p k ws.length * accumulated P z p h ds ms ws

variable {p R} {ms ws : List D}

lemma term_nn (hp : 2 ≤ p) (i : Index D) : 0 ≤ summedTerm P h p i := by
  have hp₀ : 0 < p := by linarith
  exact sum_nonneg fun x _ => mul_nonneg (outer_nn _ _)
    (Real.rpow_nonneg (mul_nonneg (by positivity) (slice_nn _ _ _ _)) _)

lemma budget_nn (hp : 2 ≤ p) : 0 ≤ budget P h p :=
  sum_nonneg fun i _ => term_nn P h hp i

lemma one_subset (hp : 2 ≤ p) (I : Finset D) :
    ∑ J : Finpartition I, summedTerm P h p ⟨I,J⟩ ≤ budget P h p := by
  unfold budget terms
  rw [Finset.sum_sigma]
  exact single_le_sum (fun i _ => sum_nonneg fun J _ => term_nn P h hp ⟨i,J⟩)
    (mem_powerset.mpr (subset_univ I))

lemma price_bound {k r : ℕ} {a b : ℝ} {s : ℕ} (hp : 2 ≤ p) (ha : 0 ≤ a)
    (he : p ^ ((r : ℝ) / 2) * a ≤ R * (p ^ ((s : ℝ) / 2) * b)) (hr : 1 ≤ R) (hb : 0 ≤ b) :
    priceFactor p k r * a ^ p ≤ R ^ p * (p ^ ((k : ℝ) + (s : ℝ) / 2) * b) ^ p := by
  have hp₀ : 0 < p := by linarith
  have hr₀ : 0 ≤ R := by linarith
  rw [priceFactor,← Real.mul_rpow (by positivity) ha,
    ← Real.mul_rpow hr₀ (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp₀.le
  rw [Real.rpow_add hp₀,Real.rpow_add hp₀,mul_assoc,mul_assoc _ _ b,
    mul_left_comm R]
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma weighted_cover {T U : Type*} [Fintype T] [Fintype U]
    (a b : ℝ) (w f : U → ℝ) (g : T → U → ℝ) (hb : 0 ≤ b)
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ j x, 0 ≤ g j x)
    (hfg : ∀ x, 0 < w x → ∃ j, a * f x ≤ b * g j x) :
    a * ∑ x, w x * f x ≤ b * ∑ j, ∑ x, w x * g j x := by
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum,mul_left_comm a,mul_left_comm b]
  rcases (hw x).eq_or_lt with hx | hx
  · rw [← hx,zero_mul,zero_mul]
  obtain ⟨j,hj⟩ := hfg x hx
  exact mul_le_mul_of_nonneg_left (hj.trans
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hg j x) (mem_univ j)) hb)) hx.le

def sectionCost (I : Finset D) (p : ℝ) (J : Finpartition I) (x : Outside I L C) :=
  (p ^ (((univ \ I).card : ℝ) + (J.parts.card : ℝ) / 2) * sliceNorm P J h x) ^ p

lemma sectionSum (I : Finset D) (p : ℝ) (J : Finpartition I) :
    summedTerm P h p ⟨I,J⟩ = ∑ x, outerWeight P I x * sectionCost P h I p J x := rfl


theorem terminal_bound (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h)
    (hm : ms.Nodup) (hw : ws.Nodup) (hd : ∀ j ∈ ms, j ∉ ws)
    (hf : ms ≠ [] → 2 ≤ ws.length → Fits P h p R) :
    amount P h z p (univ \ active ms ws).card [] ms ws ≤ R ^ p * budget P h p := by
  have hp₀ : 0 < p := by linarith
  have hr₀ : 0 ≤ R := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_subset P h hp (active ms ws)) (by positivity))
  rw [amount,terminal_sum]
  simp_rw [sectionSum P h]
  refine weighted_cover _ _ (outerWeight P (active ms ws)) _
    (sectionCost P h (active ms ws) p) (by positivity) (outer_nn P)
    (fun J x => Real.rpow_nonneg (mul_nonneg (by positivity) (slice_nn P J h x)) _) ?_
  intro x hx
  obtain ⟨J,hJ⟩ := choose_block P h z hp hr hc hf hm hw hd x hx
  exact ⟨J,price_bound hp (value_nn P h _ _ _) hJ hr (slice_nn P J h x)⟩

end SomeBounds.Decoupling.ScalarSections
end

/-!
# Reduction to the splits with at least one mean and two tests

Keep the powers of p already incurred in the recursion. The number
of slots not yet processed falls by one in each of the three branches.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

variable (p R : ℝ)

def Mixed : Prop :=
  ∀ ms ws : List D, ms.Nodup → ws.Nodup → (∀ j ∈ ms, j ∉ ws) →
    ms ≠ [] → 2 ≤ ws.length →
    amount P h z p (univ \ active ms ws).card [] ms ws ≤ R ^ p * budget P h p

variable {p R} {ms ws ds : List D} {d : D}

theorem fits_mixed (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h)
    (hf : Fits P h p R) : Mixed P h z p R :=
  fun _ _ hm hw hd _ _ => terminal_bound P h z hp hr hc hm hw hd (fun _ _ => hf)

lemma at_end (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h)
    (hm : ms.Nodup) (hw : ws.Nodup) (hd : ∀ j ∈ ms, j ∉ ws)
    (hu : Mixed P h z p R) :
    amount P h z p (univ \ active ms ws).card [] ms ws ≤ R ^ p * budget P h p := by
  by_cases he : ms ≠ [] ∧ 2 ≤ ws.length
  · exact hu ms ws hm hw hd he.1 he.2
  exact terminal_bound P h z hp hr hc hm hw hd fun hm' hw' => (he ⟨hm',hw'⟩).elim

lemma price_test (hp : 0 < p) (k r : ℕ) :
    priceFactor p k (r+1) = priceFactor p k r * p ^ (p/2) := by
  unfold priceFactor
  rw [← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_add hp]
  push_cast
  congr 1
  ring

lemma price_fixed (hp : 0 < p) (k r : ℕ) :
    priceFactor p (k+1) r = priceFactor p k r * p ^ p := by
  unfold priceFactor
  rw [← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_add hp]
  push_cast
  congr 1
  ring

lemma amount_step (hp : 0 < p) (k : ℕ) (hd : d ∉ ds) (hm : d ∉ ms) (hw : d ∉ ws) :
    amount P h z p k (d :: ds) ms ws =
      amount P h z p k ds (d :: ms) ws + amount P h z p k ds ms (d :: ws) +
        amount P h z p (k+1) ds ms ws := by
  unfold amount
  rw [GeneralMoment.step _ _ _ _ hd hm hw,List.length_cons,price_test hp,price_fixed hp]
  simp only [mul_add,mul_assoc]

set_option maxHeartbeats 800000 in
theorem count_splits (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h)
    (hu : Mixed P h z p R) (k : ℕ) (ds ms ws : List D) (hn : ds.Nodup)
    (hm : ms.Nodup) (hw : ws.Nodup) (h₁ : ∀ j ∈ ds, j ∉ ms) (h₂ : ∀ j ∈ ds, j ∉ ws)
    (h₃ : ∀ j ∈ ms, j ∉ ws)
    (hc₀ : k + ds.length + ms.length + ws.length = Fintype.card D) :
    amount P h z p k ds ms ws ≤ 3 ^ ds.length * (R ^ p * budget P h p) := by
  induction ds generalizing k ms ws with
  | nil =>
    have he : k = (univ \ active ms ws).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,card_active ms ws hm hw h₃]
      simp only [List.length_nil] at hc₀
      omega
    rw [List.length_nil,pow_zero,one_mul,he]
    exact at_end P h z hp hr hc hm hw h₃ hu
  | cons d ds ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hn
    have dm := h₁ d List.mem_cons_self
    have dw := h₂ d List.mem_cons_self
    have tm : ∀ j ∈ ds, j ∉ ms := fun j hj => h₁ j (List.mem_cons_of_mem _ hj)
    have tw : ∀ j ∈ ds, j ∉ ws := fun j hj => h₂ j (List.mem_cons_of_mem _ hj)
    have ha : ∀ j ∈ ds, j ∉ d :: ms := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun he => hd (he ▸ hj),tm j hj⟩
    have hb : ∀ j ∈ d :: ms, j ∉ ws := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hx
      · exact dw
      exact h₃ j hx
    have hv : ∀ j ∈ ds, j ∉ d :: ws := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun he => hd (he ▸ hj),tw j hj⟩
    have he : ∀ j ∈ ms, j ∉ d :: ws := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun hh => dm (hh ▸ hj),h₃ j hj⟩
    rw [List.length_cons] at hc₀
    rw [amount_step _ _ _ (by linarith : 0 < p) k hd dm dw,List.length_cons,pow_succ]
    have f := ih k _ _ ht (List.nodup_cons.mpr ⟨dm,hm⟩) hw ha tw hb (by rw [List.length_cons]; omega)
    have g := ih k _ _ ht hm (List.nodup_cons.mpr ⟨dw,hw⟩) tm hv he (by rw [List.length_cons]; omega)
    have a := ih (k+1) _ _ ht hm hw tm tw h₃ (by omega)
    exact (add_le_add (add_le_add f g) a).trans_eq (by ring)

end SomeBounds.Decoupling.ScalarSections
end
