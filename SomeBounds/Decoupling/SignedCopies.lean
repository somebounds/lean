module

public import SomeBounds.Decoupling.SignedSlots

/-!
# Observation signs and independent samples in each position

For the upper bound, allocate one copy per observation. Keep a tuple
only when the observation in each position was allocated that position's
copy. Its chance of being kept is m to the power -m, and each allocation
uses only 2m colors. For the lower bound, first recover the original
sum from observation signs, then decouple the data with the signs fixed.
-/

open MeasureTheory Finset
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Partial
open Hoeffding

variable {I S C : Type*} [Fintype I] {m : ℕ} [MeasurableSpace S] [Fintype C]
    {ν : Measure S} [IsProbabilityMeasure ν] {K : Type*} [Countable K] {p : ℝ}

def copySigned (R : Finset (Fin m)) (h : (Fin m → S) → ℝ) (e : I → Bool)
    (y : I → Fin m → S) :=
  ∑ i : Fin m ↪ I, (∏ l ∈ R.map i, sign (e l)) * h (fun j => y (i j) j)

def copyWeight (R : Finset (Fin m)) (z : Fin m → Fin m × Bool) :=
  if (fun j => (z j).1) = id then slotSign R (fun j => (z j).2) else 0

lemma copyWeight_le (R : Finset (Fin m)) (z : Fin m → Fin m × Bool) :
    |copyWeight R z| ≤ 1 := by
  unfold copyWeight
  split
  · exact (slotSign_abs _ _).le
  · simp

def pickOne (a : I → Fin m) (y : I → Fin m → S) (i : I) := y i (a i)

def copyBlock (R : Finset (Fin m)) (e : I → Bool) (a : I → Fin m) (h : (Fin m → S) → ℝ)
    (y : I → Fin m → S) :=
  weightedSum (copyWeight R) h (fun i => (a i,e i)) (pickOne a y)

def blockWeight (m : ℕ) (_a : I → Fin m) := (m : ℝ)^m * (Fintype.card (I → Fin m) : ℝ)⁻¹

lemma block_count (hm : 0 < m) (i : Fin m ↪ I) :
    (∑ a : I → Fin m, blockWeight m a * if a ∘ i = id then 1 else 0) = 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  have h := uniform_tuple i (fun c : Fin m → Fin m => if c = id then (1:ℝ) else 0)
  simp only [smul_eq_mul, sum_ite_eq', mem_univ, ite_true, mul_one] at h
  simp only [blockWeight, mul_assoc, ← mul_sum]
  rw [h]
  simp

omit [MeasurableSpace S] in
lemma copy_formula (hm : 0 < m) (R : Finset (Fin m)) (e : I → Bool)
    (h : (Fin m → S) → ℝ) (y : I → Fin m → S) :
    copySigned R h e y = ∑ a, blockWeight m a * copyBlock R e a h y := by
  simp only [copySigned, copyBlock, weightedSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let b := (∏ l ∈ R.map i, sign (e l)) * h (fun j => y (i j) j)
  have he (a : I → Fin m) :
      copyWeight R ((fun l => (a l, e l)) ∘ i) * h (pickOne a y ∘ i) =
      (if a ∘ i = id then 1 else 0) * b := by
    have ht : (fun j => ((fun l => (a l, e l)) ∘ i) j |>.1) = a ∘ i := rfl
    unfold copyWeight
    rw [ht]
    split
    · rename_i ha
      have hg : pickOne a y ∘ i = fun j => y (i j) j := by
        funext j
        change y (i j) ((a ∘ i) j) = _
        rw [ha]
        rfl
      simp only [b, hg, one_mul, slotSign, prod_map, Function.comp_apply]
    · simp
  simp_rw [he, ← mul_assoc, ← sum_mul, block_count hm, one_mul]
  rfl

lemma pick_law (a : I → Fin m) :
    MeasurePreserving (pickOne a) (law I (law (Fin m) ν)) (law I ν) :=
  measurePreserving_pi _ _ fun i => measurePreserving_eval (fun _ => ν) (a i)

omit [Fintype C] in
lemma weight_measurable (R : (Fin m → C) → ℝ) (e : I → C)
    {h : (Fin m → S) → ℝ} (hh : Measurable h) : Measurable (weightedSum R h e) :=
  Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (hh.comp (Measurable.of_eval fun j => measurable_pi_apply (i j)))

lemma block_moment (R : Finset (Fin m)) (e : I → Bool) (a : I → Fin m)
    (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k)) :
    moment p (law I (law (Fin m) ν)) (fun k => copyBlock R e a (H k)) =
    moment p (law I ν) (fun k => weightedSum (copyWeight R) (H k) (fun i => (a i,e i))) := by
  let f (k : K) := weightedSum (copyWeight R) (H k) (fun i => (a i,e i))
  have he : Measurable (fun x => ⨆ k, ENNReal.ofReal (|f k x|^p)) :=
    Measurable.iSup fun k => ((weight_measurable _ _ (hm k)).norm.pow_const p).ennreal_ofReal
  exact (pick_law (ν := ν) a).lintegral_comp he

lemma block_mass (I : Type*) [Fintype I] (ho : 0 < m) :
    (∑ a : I → Fin m, |blockWeight m a|) = (m : ℝ)^m := by
  let : NeZero m := ⟨ho.ne'⟩
  have hp : 0 < (Fintype.card (I → Fin m) : ℝ) := by positivity
  simp only [blockWeight, abs_of_nonneg (show 0 ≤ (m:ℝ)^m * (Fintype.card (I → Fin m):ℝ)⁻¹
    by positivity), sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Allocate one copy to each observation. An ordered tuple uses the
requested copy at every position with probability m to the power -m.
Within an allocation the slot and sign give only 2m colors. -/
theorem copies_upper_fixed (R : Finset (Fin m)) (ho : 0 < m) (e : I → Bool)
    (hp : 1 ≤ p) (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k))
    (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k x (q : Equiv.Perm (Fin m)), H k (x ∘ q) = H k x) :
    moment p (law I (law (Fin m) ν)) (fun k => copySigned R (H k) e) ≤
      ENNReal.ofReal (((m:ℝ)^m)^p) *
        (ENNReal.ofReal ((colorConstant (Fin m × Bool) m)^p) *
          moment p (law I ν) (fun k => U (H k))) := by
  let F (a : I → Fin m) (k : K) := copyBlock R e a (H k)
  have he (k : K) : copySigned R (H k) e = (fun y => ∑ a, blockWeight m a * F a k y) :=
    funext (copy_formula ho R e (H k))
  simp_rw [he]
  rw [← block_mass I ho]
  refine bound_with_signs _ hp _ F ?_ ?_
  · exact fun a k => (weight_measurable (copyWeight R) (fun i => (a i,e i)) (hm k)).comp
      (pick_law (ν := ν) a).measurable
  · intro a
    unfold F
    rw [block_moment R e a H hm]
    exact weighted_upper _ (copyWeight_le R) _ hp _ hm hi hs

theorem to_copies (R : Finset (Fin m)) (ho : 0 < m) (e : I → Bool)
    (hp : 1 ≤ p) (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k)) :
    moment p (law I ν) (fun k => randomized R (H k) e) ≤
      ENNReal.ofReal (((2 * (m : ℝ) - 1)^m)^p) *
        moment p (law I (law (Fin m) ν)) (fun k => copySigned R (H k) e) := by
  let g (k : K) (i : Fin m ↪ I) (z : Fin m → S) :=
    (∏ l ∈ R.map i, sign (e l)) * H k z
  have hg (k i) : Measurable (g k i) := measurable_const.mul (hm k)
  have hc : 0 ≤ (2 * (m : ℝ) - 1)^m :=
    pow_nonneg (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast ho]) _
  rw [← real_scale hc]
  have h := Maxima.forward (fun _ : I => ν) g hg (Φ := fun t => t^p)
    (fun _ ht => Real.rpow_nonneg ht _)
    (fun _ ha _ _ hab => Real.rpow_le_rpow ha hab (by linarith)) (convexOn_rpow hp) ho
  simpa only [moment, law, coupled, decoupled, orderedSum, g, randomized, copySigned,
    Real.norm_eq_abs, Function.comp_def] using h

def copiesMoment (p : ℝ) (ν : Measure S) (R : Finset (Fin m)) (I : Type*) [Fintype I]
    (H : K → (Fin m → S) → ℝ) :=
  randomizedMoment (I := I) p (law I (law (Fin m) ν)) (fun e k => copySigned R (H k) e)

/-- Under partial degeneracy the signed sum on independent samples
controls the original process. The signs are shared across samples. -/
theorem copies_lower (R : Finset (Fin m)) (ho : 0 < m) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k))
    (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k x (q : Equiv.Perm (Fin m)), H k (x ∘ q) = H k x)
    (hz : ∀ k, degenerate ν R.card (H k)) :
    moment p (law I ν) (fun k => U (H k)) ≤
      ENNReal.ofReal ((recoveryCost m R.card)^p) *
        (ENNReal.ofReal (((2 * (m : ℝ) - 1)^m)^p) * copiesMoment p ν R I H) := by
  refine (lower R hp H hm hi hs hz).trans (mul_le_mul_right ?_ _)
  unfold copiesMoment randomizedMoment
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm (ENNReal.ofReal (((2 * (m : ℝ) - 1)^m)^p))]
  exact mul_le_mul_right (to_copies R ho e hp H hm) _

theorem copies_upper (R : Finset (Fin m)) (ho : 0 < m) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k))
    (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k x (q : Equiv.Perm (Fin m)), H k (x ∘ q) = H k x) :
    copiesMoment p ν R I H ≤
      ENNReal.ofReal (((m:ℝ)^m)^p) *
        (ENNReal.ofReal ((colorConstant (Fin m × Bool) m)^p) *
          moment p (law I ν) (fun k => U (H k))) := by
  let q := fun _ : I → Bool => (Fintype.card (I → Bool) : ℝ)⁻¹
  have hq : ∑ e, q e = 1 := by simp [q]
  exact weighted_le q (fun _ => by unfold q; positivity) hq _
    (fun e => copies_upper_fixed R ho e hp H hm hi hs)

end SomeBounds.Decoupling.Partial
