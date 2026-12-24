import SomeBounds.Decoupling.ArrayMoment

/-!
# A strict tail for the Banach-valued sum

If the moment bound vanishes, the statistic vanishes at every
outcome of positive mass. This also covers rows with zero masses.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace SomeBounds.Decoupling.BanachMoments

variable {L S V : Type*} [Fintype L] [Fintype S] [AddCommGroup V] [Module ℝ V]
variable {v : V} {p : ℝ}

lemma Row.total_law (r : Row L S V) : ∑ x, r.law x = 1 := by
  unfold Row.law
  rw [← Fintype.prod_sum]
  simp [r.total]

lemma average_mono (rs : List (Row L S V)) {f g : V → ℝ} (h : ∀ y, f y ≤ g y) :
    average rs f v ≤ average rs g v := by
  induction rs generalizing f g with
  | nil => exact h _
  | cons t ts ih =>
    simp only [average]
    exact ih fun y => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (t.law_nn _)

lemma average_const (rs : List (Row L S V)) (a : ℝ) : average rs (fun _ => a) v = a := by
  induction rs with
  | nil => rfl
  | cons t ts ih => simpa only [average,← sum_mul,t.total_law, one_mul] using ih

/-- An implication on the support survives the iterated product average. -/
lemma average_support (rs : List (Row L S V)) {f g : V → ℝ}
    (hg : ∀ y, 0 ≤ g y) (h : ∀ y, g y ≤ 0 → f y ≤ 0) :
    average rs g v ≤ 0 → average rs f v ≤ 0 := by
  induction rs generalizing f g with
  | nil => exact h _
  | cons t ts ih =>
    simp only [average]
    apply ih (fun y => sum_nonneg fun x _ => mul_nonneg (t.law_nn _) (hg _))
    intro y hy
    refine sum_nonpos fun x _ => ?_
    rcases (t.law_nn x).eq_or_lt with hx | hx
    · rw [← hx,zero_mul]
    have hi := (single_le_sum (f := fun z => t.law z * g (t.sumMap z y))
      (fun z _ => mul_nonneg (t.law_nn z) (hg _)) (mem_univ x)).trans hy
    exact mul_nonpos_of_nonneg_of_nonpos hx.le (h _ (nonpos_of_mul_nonpos_right hi hx))

lemma strict_tail (rs : List (Row L S V)) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hp : 0 < p) {b : ℝ} (hb : average rs (fun y => f y ^ p) v ≤ b) :
    average rs (fun y => if exp 1 * b ^ p⁻¹ < f y then 1 else 0) v ≤ exp (-p) := by
  have hn (y : V) : 0 ≤ f y ^ p := Real.rpow_nonneg (hf _) _
  have hb₀ := (average_const (v := v) rs 0).symm.le.trans ((average_mono rs hn).trans hb)
  rcases hb₀.eq_or_lt with he | hb'
  · rw [← he,Real.zero_rpow (inv_ne_zero hp.ne'),mul_zero]
    apply le_trans _ (exp_pos (-p)).le
    apply average_support rs hn _ (hb.trans_eq he.symm)
    intro y hy
    split
    · next ht => exact False.elim (hy.not_gt (Real.rpow_pos_of_pos ht _))
    · exact le_rfl
  · let t := exp 1 * b ^ p⁻¹
    have ht : 0 < t := mul_pos (exp_pos _) (Real.rpow_pos_of_pos hb' _)
    have ht' : t ^ p = exp p * b := by
      rw [show t = exp 1 * b ^ p⁻¹ from rfl,Real.mul_rpow (exp_pos _).le (Real.rpow_nonneg hb₀ _),
        Real.exp_one_rpow,Real.rpow_inv_rpow hb₀ hp.ne']
    have h (y : V) : t^p * (if t < f y then 1 else 0) ≤ f y ^ p := by
      split
      · next hlt => rw [mul_one]; exact Real.rpow_le_rpow ht.le hlt.le hp.le
      · rw [mul_zero]; exact hn _
    have hi := (average_mono rs h).trans hb
    rw [average_scale] at hi
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht p)
    refine hi.trans_eq ?_
    rw [ht',exp_neg,mul_right_comm, mul_inv_cancel₀ (exp_pos _).ne',one_mul]

variable {n : ℕ} {D E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_tail (P : Marginals D (Fin n) S) (ds : List D) (hd : ds.Nodup)
    (hp : 2 ≤ p) (h : ArraySpace D (Fin n) S E)
    (hc : ∀ d ∈ ds, ∀ i z, ∑ s, P.mass d i s • h (Function.update z d (i,s)) = 0)
    (z : D → Fin n × S) :
    let rs := ds.map (P.row (E := E))
    let b := ((1024:ℝ)^p)^ds.length * expand p rs ((normSeminorm ℝ E).comp (LinearMap.proj z)) h
    average rs (fun g => if exp 1 * b ^ p⁻¹ < ‖g z‖ then 1 else 0) h ≤ exp (-p) :=
  strict_tail (v := h) (p := p) (ds.map (P.row (E := E)))
    (fun g : ArraySpace D (Fin n) S E => ‖g z‖) (fun _ => norm_nonneg _) (by linarith)
    (finite_moment P ds hd hp h hc z)

end SomeBounds.Decoupling.BanachMoments
end
