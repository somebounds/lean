import SomeBounds.Decoupling.BanachExpansion
import SomeBounds.Decoupling.ConvexContraction
import SomeBounds.Concentration.LqEfronStein

/-!
# Symmetrization with an increasing power loss

A fresh row and a coordinatewise exchange turn a centered supremum
into the positive part of a signed difference. The exchange works
also in reverse to remove the signs from the linear process.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical
namespace SomeBounds.Decoupling.SignContraction

variable {q : ℝ} {n : ℕ} {S H : Type*} [Finite H] [Nonempty H]

def loss (q t : ℝ) := (max t 0)^q

lemma loss_mono (hq : 1 ≤ q) : Monotone (loss q) :=
  fun _ _ h => Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) (by linarith)

lemma loss_convex (hq : 1 ≤ q) : ConvexOn ℝ Set.univ (loss q) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  apply le_trans _ ((convexOn_rpow hq).2 (show max x 0 ∈ Set.Ici 0 from Set.mem_Ici.mpr (le_max_right _ _))
    (show max y 0 ∈ Set.Ici 0 from Set.mem_Ici.mpr (le_max_right _ _)) ha hb hab)
  simp only [loss,smul_eq_mul]
  refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ ?_) (by linarith)
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · positivity

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a+b)^q ≤ 2^q * (a^q + b^q) := by
  have hp : 0 ≤ q := by linarith
  rcases le_total a b with h | h
  · refine (Real.rpow_le_rpow (by positivity) (show a+b ≤ 2*b by linarith) hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hb]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · refine (Real.rpow_le_rpow (by positivity) (show a+b ≤ 2*a by linarith) hp).trans ?_
    rw [Real.mul_rpow (by norm_num) ha]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

def sums (g : H → Fin n → S → ℝ) (e : Fin n → Bool) (x : Fin n → S) :=
  signed (fun t i => g t i (x i)) e

def gap (g : H → Fin n → S → ℝ) (e : Fin n → Bool)
    (z : (Fin n → S) × (Fin n → S)) :=
  signed (fun t i => g t i (z.1 i) - g t i (z.2 i)) e

variable [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]

lemma coord_integral (i : Fin n) (f : S → ℝ) :
    (∫ x, f (x i) ∂Measure.pi P) = ∫ y, f y ∂P i :=
  by
    have h := measurePreserving_eval P i
    change (∫ x, f (Function.eval i x) ∂Measure.pi P) = _
    rw [← integral_map h.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
      h.map_eq]

omit [Finite H] [Nonempty H] in
lemma exchange (g : H → Fin n → S → ℝ) (e : Fin n → Bool) (q : ℝ) :
    let μ := Measure.pi P
    (∫ z, loss q (gap g e z) ∂μ.prod μ) =
      ∫ z, loss q (gap g (fun _ => true) z) ∂μ.prod μ := by
  intro μ
  let ν := Measure.pi fun i => (P i).prod (P i)
  let F := MeasurableEquiv.arrowProdEquivProdArrow S S (Fin n)
  let T (z : Fin n → S × S) (i : Fin n) := if e i then z i else (z i).swap
  have hT : MeasurePreserving T ν ν := by
    refine measurePreserving_pi (fun i => (P i).prod (P i)) (fun i => (P i).prod (P i))
      (f := fun i (a : S × S) => if e i then a else a.swap) ?_
    intro i
    cases e i
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have hF : MeasurePreserving F ν (μ.prod μ) :=
    measurePreserving_arrowProdEquivProdArrow S S (Fin n) P P
  let f (z) := loss q (gap g (fun _ => true) (F z))
  have he (z) : loss q (gap g e (F z)) = f (T z) := by
    unfold f gap signed
    congr 2
    funext t
    refine sum_congr rfl fun i _ => ?_
    change sign (e i) * (g t i (z i).1 - g t i (z i).2) =
      sign true * (g t i (T z i).1 - g t i (T z i).2)
    cases h : e i <;> simp [T,h,sign]
  rw [← hF.integral_comp',← hF.integral_comp']
  simp_rw [he]
  rw [← integral_map hT.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    hT.map_eq]

lemma ghost (g : H → Fin n → S → ℝ) (e : Fin n → Bool)
    (hq : 1 ≤ q) {b : ℝ} (hb : ∀ t, ∑ i, sign (e i) * (∫ a, g t i a ∂P i) ≤ b) :
    let μ := Measure.pi P
    (∫ x, loss q (sums g e x - b) ∂μ) ≤ ∫ z, loss q (gap g e z) ∂μ.prod μ := by
  intro μ
  rw [integral_prod _ Integrable.of_finite]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
  have h : sums g e x - b ≤ ∫ y, gap g e (x,y) ∂μ := by
    unfold sums signed
    apply sub_le_iff_le_add.mpr
    refine ciSup_le fun t => ?_
    have ht : (∫ y, ∑ i, sign (e i) * (g t i (x i) - g t i (y i)) ∂μ) ≤
        ∫ y, gap g e (x,y) ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite fun y =>
        le_ciSup (f := fun j => ∑ i, sign (e i) * (g j i (x i) - g j i (y i)))
          (Finite.bddAbove_range _) t
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at ht
    simp only [integral_const_mul,integral_sub (integrable_const _) Integrable.of_finite,
      integral_const,probReal_univ,one_smul,μ,coord_integral,mul_sub,sum_sub_distrib] at ht
    exact sub_le_iff_le_add.mp ((sub_le_sub_left (hb t) _).trans ht)
  refine (loss_mono hq h).trans ?_
  exact (loss_convex hq).map_integral_le
    (by unfold loss; fun_prop (disch := positivity)) isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) Integrable.of_finite Integrable.of_finite

end SomeBounds.Decoupling.SignContraction

end

/-! # Moment control of the random sum of squares -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical ENNReal
open SomeBounds.Decoupling.BanachMoments
namespace SomeBounds.Decoupling.SignContraction

variable {q p : ℝ} {n : ℕ} {S H : Type*} [Finite H] [Nonempty H]
variable [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
local notation "μ" => Measure.pi P

def flipAll (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun e i := !e i
  invFun e i := !e i
  left_inv e := by simp
  right_inv e := by simp

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
lemma gap_le (g : H → Fin n → S → ℝ) (e : Fin n → Bool)
    (z : (Fin n → S) × (Fin n → S)) :
    gap g e z ≤ sums g e z.1 + sums g (flipAll n e) z.2 := by
  refine ciSup_le fun t => ?_
  have h (i) : sign (flipAll n e i) = -sign (e i) := by
    change sign (!(e i)) = _
    cases e i <;> simp [sign]
  have h₁ := le_ciSup (f := fun j => ∑ i, sign (e i) * g j i (z.1 i))
    (Finite.bddAbove_range _) t
  have h₂ := le_ciSup (f := fun j => ∑ i, sign (flipAll n e i) * g j i (z.2 i))
    (Finite.bddAbove_range _) t
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [h];exact le_of_eq (by ring)

lemma gap_int (g : H → Fin n → S → ℝ) (e : Fin n → Bool) (hq : 1 ≤ q) :
    (∫ z, loss q (gap g e z) ∂(μ).prod (μ)) ≤ (2:ℝ)^q *
      ((∫ x, loss q (sums g e x) ∂μ) + ∫ x, loss q (sums g (flipAll n e) x) ∂μ) := by
  let f (x) := loss q (sums g e x)
  let h (x) := loss q (sums g (flipAll n e) x)
  have hpoint (z) : loss q (gap g e z) ≤ 2^q * (f z.1 + h z.2) := by
    refine (loss_mono hq (gap_le g e z)).trans ?_
    unfold loss f h
    refine le_trans ?_ (split_pow (le_max_right _ _) (le_max_right _ _) hq)
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le
      (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))) (by linarith)
  apply (integral_mono Integrable.of_finite Integrable.of_finite hpoint).trans
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_fun_fst,integral_fun_snd,probReal_univ,one_smul,one_smul]

lemma signed_linear [Nonempty (Fin n → S)] (g : (Fin n → S) → Fin n → S → ℝ)
    (hc : ∀ t i, ∫ a, g t i a ∂P i = 0) (e : Fin n → Bool) (hp : 1 ≤ p) :
    (∫ x, loss p (sums g e x) ∂μ) ≤ 2^p *
      (2 * ∫ x, highest g x ^ p ∂μ) := by
  have hg := ghost P g e hp (b := 0) (by simp [hc])
  simp only [sub_zero] at hg
  rw [exchange P g e p] at hg
  apply (hg.trans (gap_int P g _ hp)).trans
  have one (a : Bool) (f : Fin n → Bool) (hf : ∀ i, f i = a) :
      (∫ x, loss p (sums g f x) ∂μ) ≤ ∫ x, highest g x ^ p ∂μ := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
    apply Real.rpow_le_rpow (le_max_right _ _) _ (by linarith)
    refine max_le (ciSup_le fun j => ?_) (Real.iSup_nonneg fun j => abs_nonneg _)
    apply le_trans _ (le_ciSup (f := fun j => |∑ i, g j i (x i)|) (Finite.bddAbove_range _) j)
    simp_rw [hf,← mul_sum]
    exact (le_abs_self _).trans (by rw [abs_mul,show |sign a| = 1 by unfold sign;split <;> norm_num,one_mul])
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (one true _ (fun _ => rfl)) (one false _ (fun _ => rfl)))
    (by positivity)

lemma sym_square (g : H → Fin n → S → ℝ) (hq : 1 ≤ q) {b : ℝ}
    (hb : ∀ t, ∑ i, (∫ a, g t i a ∂P i) ≤ b) :
    Fintype.card (Fin n → Bool) * (∫ x, loss q (sums g (fun _ => true) x - b) ∂μ) ≤
      2^q * (2 * ∑ e, ∫ x, loss q (sums g e x) ∂μ) := by
  have hg := ghost P g (fun _ => true) hq (b := b) (by simpa [sign] using hb)
  have bound (e : Fin n → Bool) := hg.trans ((exchange P g e q).symm.le.trans (gap_int P g e hq))
  have h := sum_le_sum (s := univ) fun e _ => bound e
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib,
    (flipAll n).sum_comp (fun e => ∫ x, loss q (sums g e x) ∂μ),← two_mul] at h
  exact h

end SomeBounds.Decoupling.SignContraction

end

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.SignContraction
variable {p q : ℝ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma power_twice {a : ℝ} (ha : 0 ≤ a) (hp : p = q + q) :
    a ^ p = (a ^ q)^2 := by
  rw [← Real.rpow_two,← Real.rpow_mul ha,mul_two,hp]

lemma cs (f g : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : p = q + q) :
    (∫ x, (f x * g x)^q ∂μ) ≤
      √(∫ x, f x ^ p ∂μ) * √(∫ x, g x ^ p ∂μ) := by
  have aux (w : Ω → ℝ) : MemLp (fun x => w x ^ q) (ENNReal.ofReal 2) μ := by
    norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun x => Real.rpow_nonneg (hf x) q)
    (.of_forall fun x => Real.rpow_nonneg (hg x) q) (aux f) (aux g)
  have aux₁ (x) : ((f x)^q) ^ (2:ℝ) = f x ^ p := by
    rw [← Real.rpow_mul (hf x),mul_two,h]
  have aux₂ (x) : ((g x)^q) ^ (2:ℝ) = g x ^ p := by
    rw [← Real.rpow_mul (hg x),mul_two,h]
  simp only [Real.mul_rpow (hf _) (hg _),Real.sqrt_eq_rpow]
  simpa only [aux₁,aux₂] using hh

end SomeBounds.Decoupling.SignContraction

end

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical ENNReal
open SomeBounds.Decoupling.BanachMoments
namespace SomeBounds.Decoupling.SignContraction

variable {p q : ℝ} {n : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable [Nonempty (Fin n → S)]
variable (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]

def sqTests (g : (Fin n → S) → Fin n → S → ℝ) (t : Fin n → S) (i : Fin n) (a : S) :=
  (g t i a)^2

lemma scaled_loss {b t : ℝ} (hb : 0 ≤ b) (q : ℝ) :
    loss q (2*b*t) = 2^q * (b * max t 0)^q := by
  have he : max (2*b*t) 0 = 2 * (b * max t 0) := by
    rw [← mul_assoc,mul_max_of_nonneg _ _ (show 0 ≤ 2*b by positivity),mul_zero]
  rw [loss,he,Real.mul_rpow (by norm_num) (by positivity)]

lemma random_square (g : (Fin n → S) → Fin n → S → ℝ)
    (hc : ∀ t i, ∫ a, g t i a ∂P i = 0)
    {σ : ℝ} (hs : ∀ t, ∑ i, (∫ a, (g t i a)^2 ∂P i) ≤ σ^2)
    (M : (Fin n → S) → ℝ) (hM : ∀ x, 0 ≤ M x)
    (hB : ∀ x t i, |g t i (x i)| ≤ M x) (hq : 1 ≤ q) (hp : p = q+q) :
    (∫ x, loss q (sums (sqTests g) (fun _ => true) x - σ^2) ∂(Measure.pi P)) ≤
      2^q * (2 * (2^q * (√(∫ x, M x ^ p ∂(Measure.pi P)) *
        √(2^p * (2 * ∫ x, highest g x ^ p ∂(Measure.pi P)))))) := by
  have h (x : Fin n → S) : (∑ e, loss q (sums (sqTests g) e x)) ≤
      ∑ e, 2^q * (M x * max (sums g e x) 0)^q := by
    simp_rw [← scaled_loss (hM x)]
    exact squares (loss_convex hq) (loss_mono hq) (u := fun t i => g t i (x i))
      (hM x) (hB x)
  have hint := integral_mono (μ := Measure.pi P) Integrable.of_finite Integrable.of_finite h
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hint
  have he (e : Fin n → Bool) :
      (∫ x, 2^q * (M x * max (sums g e x) 0)^q ∂(Measure.pi P)) ≤
        2^q * (√(∫ x, M x ^ p ∂(Measure.pi P)) * √(2^p * (2 * ∫ x, highest g x ^ p ∂(Measure.pi P)))) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((cs M (fun x => max (sums g e x) 0) hM (fun x => le_max_right _ _) hp).trans
        (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (signed_linear P g hc e (by linarith : 1 ≤ p))) (sqrt_nonneg _)))
      (by positivity)
  have htotal := hint.trans (sum_le_sum fun e _ => he e)
  rw [sum_const,card_univ,nsmul_eq_mul] at htotal
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Fin n → Bool):ℝ) by positivity)
  refine (sym_square P (sqTests g) hq (b := σ^2) hs).trans ?_
  rw [mul_left_comm (Fintype.card (Fin n → Bool):ℝ) ((2:ℝ)^q),mul_left_comm (Fintype.card (Fin n → Bool):ℝ) (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htotal (by norm_num : (0:ℝ) ≤ 2)) (by positivity)

end SomeBounds.Decoupling.SignContraction

end

/-! # Positive replacement for the largest absolute sum -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter PositiveReplacement
open scoped Classical ENNReal
open SomeBounds.Decoupling.BanachMoments
namespace SomeBounds.Decoupling.SignContraction

variable {p q : ℝ} {n : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable [Nonempty (Fin n → S)]
variable (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
local notation "μ" => Measure.pi P

lemma proxy (g : (Fin n → S) → Fin n → S → ℝ)
    (hc : ∀ t i, ∫ a, g t i a ∂P i = 0)
    {σ : ℝ} (hs : ∀ t, ∑ i, (∫ a, (g t i a)^2 ∂P i) ≤ σ^2) (x : Fin n → S) :
    vPlus P (highest g) x ≤ sums (sqTests g) (fun _ => true) x + σ^2 := by
  obtain ⟨t,ht⟩ := exists_eq_ciSup_of_finite (f := fun t => |∑ i, g t i (x i)|)
  have h (i : Fin n) (a : S) :
      (max (highest g x - highest g (Function.update x i a)) 0)^2 ≤
        (g t i (x i) - g t i a)^2 := by
    let y := Function.update x i a
    have hy : |∑ j, g t j (y j)| ≤ highest g y :=
      le_ciSup (f := fun k => |∑ j, g k j (y j)|) (Finite.bddAbove_range _) t
    have eq : (∑ j, g t j (x j)) - ∑ j, g t j (y j) = g t i (x i) - g t i a := by
      rw [← sum_sub_distrib,sum_eq_single i]
      · simp [y]
      · intro j _ hj
        simp [y,hj]
      · simp
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (abs_nonneg _)
    change |∑ j, g t j (x j)| = highest g x at ht
    rw [← ht,← eq]
    exact (sub_le_sub_left hy _).trans (le_trans (le_abs_self _) (abs_abs_sub_abs_le_abs_sub _ _))
  have he (i) : (∫ a, (g t i (x i) - g t i a)^2 ∂P i) =
      (g t i (x i))^2 + ∫ a, (g t i a)^2 ∂P i := by
    simp only [sub_sq,integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul,
      integral_const,probReal_univ,one_smul,hc,mul_zero,sub_zero]
  have hsq : (∑ i, (g t i (x i))^2) ≤ sums (sqTests g) (fun _ => true) x := by
    have h := le_ciSup (f := fun a => ∑ i, sign true * (g a i (x i))^2)
      (Finite.bddAbove_range _) t
    simpa only [sums,signed,sqTests,sign,ite_true,one_mul] using h
  unfold vPlus
  refine (sum_le_sum fun i _ =>
    (integral_mono Integrable.of_finite Integrable.of_finite (h i)).trans_eq (he i)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hsq (hs t)

omit [Fintype S] [MeasurableSingletonClass S] [Nonempty (Fin n → S)] [∀ i, IsProbabilityMeasure (P i)] in
lemma proxy_nn (U : (Fin n → S) → ℝ) (x : Fin n → S) : 0 ≤ vPlus P U x :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

omit [Nonempty (Fin n → S)] in
lemma positive (U : (Fin n → S) → ℝ) (hp : 2 ≤ p) :
    (∫ x, loss p (U x - ∫ y, U y ∂μ) ∂μ) ≤
      (3*p)^(p/2) * ∫ x, vPlus P U x ^ (p/2) ∂μ := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun x => |U x|)).bddAbove
  have hp₀ : 0 < p := by linarith
  have h := lq_efronStein_pos_kappa3 P (measurable_of_finite U)
    (M := B) (fun x => hB (Set.mem_range_self x)) hp
  have hx := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _) _) h hp₀.le
  rw [one_div,Real.rpow_inv_rpow (integral_nonneg fun _ =>
    Real.rpow_nonneg (le_max_right _ _) _) hp₀.ne',
    Real.mul_rpow (sqrt_nonneg _) (Real.rpow_nonneg (integral_nonneg fun x =>
      Real.rpow_nonneg (proxy_nn P U x) _) _),
    Real.rpow_inv_rpow (integral_nonneg fun x =>
      Real.rpow_nonneg (proxy_nn P U x) _) hp₀.ne',
    Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show (1/2:ℝ)*p = p/2 by ring] at hx
  exact hx

end SomeBounds.Decoupling.SignContraction

end

noncomputable section
open Real
namespace SomeBounds.Decoupling.SignContraction

/-- Absorb the square root of the unknown moment. Here c equals
2^(p/2), t equals p^(p/2), and J bounds the moment of the largest term. -/
lemma absorb {R m J a c t V W : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hc : 2 ≤ c) (ht : 0 ≤ t)
    (hw : W ≤ c * (2 * (c * (√J * √(c^2 * (2*R))))))
    (hv : V ≤ c * (W + c*a)) (hr : R ≤ c^2 * (m + c^2 * t * V)) :
    R ≤ c^20 * (m + t*a + t^2*J) := by
  have hc₀ : 0 ≤ c := by linarith
  have hc₁ : 1 ≤ c := by linarith
  have hz : √(c^2 * (2*R)) ≤ 2*c*√R := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hR]
    nlinarith [mul_nonneg (sq_nonneg c) hR]
  have hw' : W ≤ 4*c^3*√J*√R := by
    refine hw.trans ?_
    calc
      _ ≤ c * (2 * (c * (√J * (2*c*√R)))) := by gcongr
      _ = _ := by ring
  have h' : R ≤ c^2*m + c^6*t*a + 4*c^8*t*√J*√R := by
    refine hr.trans ?_
    have ht' := hv.trans (mul_le_mul_of_nonneg_left (add_le_add hw' (le_refl (c*a))) hc₀)
    calc
      _ ≤ c^2 * (m + c^2*t * (c * (4*c^3*√J*√R + c*a))) := by gcongr
      _ = _ := by ring
  have hsq : (4*c^8*t*√J)^2 = 16*c^16*t^2*J := by
    rw [mul_pow,sq_sqrt hJ]
    ring
  have he : R ≤ 2*c^2*m + 2*c^6*t*a + 16*c^16*t^2*J := by
    have h := sq_nonneg (√R - 4*c^8*t*√J)
    rw [sub_sq,sq_sqrt hR,hsq] at h
    linarith only [h,h']
  have h16 : 16 ≤ c^4 := by
    exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hc 4)
  have hpow {k : ℕ} (hk : k ≤ 16) : 16*c^k ≤ c^20 := by
    calc
      _ ≤ c^4 * c^16 := mul_le_mul h16 (pow_le_pow_right₀ hc₁ hk) (by positivity) (by positivity)
      _ = _ := by ring
  rw [mul_add,mul_add]
  exact he.trans (by
    simp only [← mul_assoc]
    have h₂ : 2*c^2 ≤ c^20 := by linarith [hpow (k := 2) (by decide),sq_nonneg c]
    have h₆ : 2*c^6 ≤ c^20 := by linarith [hpow (k := 6) (by decide),show 0 ≤ c^6 by positivity]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂ hm)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ ht) ha))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpow le_rfl)
        (sq_nonneg _)) hJ))

lemma power_constant {p q : ℝ} (hp : p = q + q) : ((2:ℝ)^q)^20 = (1024:ℝ)^p := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show (1024:ℝ) = 2 ^ (10:ℝ) by norm_num,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [hp]
  ring_nf

end SomeBounds.Decoupling.SignContraction

end

/-! # A moment bound for the supremum of centered scalar tests -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter PositiveReplacement
open scoped Classical ENNReal
open SomeBounds.Decoupling.BanachMoments
namespace SomeBounds.Decoupling.SignContraction

variable {p q : ℝ} {n : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable [Nonempty (Fin n → S)]
variable (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
local notation "μ" => Measure.pi P

omit [Nonempty (Fin n → S)] in
private lemma shifted (U D : (Fin n → S) → ℝ) (hU : ∀ x, 0 ≤ U x)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, U x ≤ D x + b) (hq : 1 ≤ q) :
    (∫ x, U x ^ q ∂μ) ≤ 2^q * ((∫ x, loss q (D x) ∂μ) + b ^ q) := by
  have hh (x) : U x ^ q ≤ 2^q * (loss q (D x) + b ^ q) :=
    (Real.rpow_le_rpow (hU x) ((h x).trans (add_le_add (le_max_left _ 0) le_rfl))
      (by linarith : 0 ≤ q)).trans (split_pow (le_max_right _ _) hb hq)
  apply (integral_mono Integrable.of_finite Integrable.of_finite hh).trans
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
      integral_const,probReal_univ,one_smul]

omit [Nonempty (Fin n → S)] in
private lemma centered_bound (U : (Fin n → S) → ℝ) (hU : ∀ x, 0 ≤ U x)
    (hp : 2 ≤ p) (hq : q = p/2) :
    (∫ x, U x ^ p ∂μ) ≤ (2^q)^2 * ((∫ x, U x ∂μ)^p +
      (2^q)^2 * p^q * (∫ x, vPlus P U x ^ q ∂μ)) := by
  subst q
  have hr := shifted P U (fun x => U x - ∫ y, U y ∂μ) hU (integral_nonneg hU)
    (fun _ => by rw [sub_add_cancel]) (by linarith : 1 ≤ p)
  have hh := positive P U hp
  have hp₀ : 0 ≤ p := by linarith
  have h₁ : (3*p)^(p/2) ≤ ((2:ℝ)^(p/2))^2 * p^(p/2) := by
    rw [Real.mul_rpow (by norm_num) hp₀,← Real.rpow_two,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (p/2) (2:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by norm_num)
      (by positivity)) (by positivity)
  rw [power_twice (show (0:ℝ) ≤ 2 by norm_num) (show p = p/2 + p/2 by ring),
    add_comm] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hh.trans
    (mul_le_mul_of_nonneg_right h₁ (integral_nonneg fun x =>
      Real.rpow_nonneg (proxy_nn P U x) _)))) (sq_nonneg _))

theorem sup_moment (g : (Fin n → S) → Fin n → S → ℝ)
    (hc : ∀ t i, ∫ a, g t i a ∂P i = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hs : ∀ t, ∑ i, (∫ a, (g t i a)^2 ∂P i) ≤ σ^2)
    (M : (Fin n → S) → ℝ) (hM : ∀ x, 0 ≤ M x)
    (hB : ∀ x t i, |g t i (x i)| ≤ M x) (hp : 2 ≤ p) :
    (∫ x, highest g x ^ p ∂μ) ≤
      1024^p * ((∫ x, highest g x ∂μ)^p + p^(p/2) * σ^p + p^p * ∫ x, M x ^ p ∂μ) := by
  let q := p/2
  have hq : 1 ≤ q := by unfold q;linarith
  have he : p = q+q := by unfold q;ring
  have hp₀ : 0 ≤ p := by linarith
  have hU (x) : 0 ≤ highest g x := Real.iSup_nonneg fun _ => abs_nonneg _
  have hr := centered_bound P _ hU hp (show q = p/2 from rfl)
  have hw := random_square P g hc hs M hM hB hq he
  rw [power_twice (by norm_num : (0:ℝ) ≤ 2) he] at hw
  have hv := shifted P (vPlus P (highest g))
    (fun x => sums (sqTests g) (fun _ => true) x - σ^2) (proxy_nn P _)
    (show 0 ≤ 2*σ^2 by positivity)
    (fun x => (proxy P g hc hs x).trans (by linarith)) hq
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
    ← Real.rpow_two σ,← Real.rpow_mul hσ,show (2:ℝ)*q = p by linarith] at hv
  simp only [Real.rpow_two] at hv
  have h2 : (2:ℝ) ≤ 2^q := Real.self_le_rpow_of_one_le (by norm_num) hq
  rw [← power_constant he,power_twice hp₀ he]
  exact absorb (integral_nonneg fun x => Real.rpow_nonneg (hU x) p)
    (Real.rpow_nonneg (integral_nonneg hU) p)
    (integral_nonneg fun x => Real.rpow_nonneg (hM x) p) (by positivity)
    h2 (Real.rpow_nonneg hp₀ _) hw hv hr

end SomeBounds.Decoupling.SignContraction

end

/-!
# The Banach moment inequality for finite observation spaces

The scalar concentration bound, passage to seminorms and induction
over slots combine here. Neither an operator estimate nor a bound
for a lower-order statistic appears among the hypotheses.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical ENNReal
open SomeBounds.Decoupling.SignContraction
namespace SomeBounds.Decoupling.BanachMoments

variable {p : ℝ} {n : ℕ} {S D E : Type*} [Fintype S]

theorem empirical (w : Fin n → S → ℝ) (hw : ∀ i s, 0 ≤ w i s)
    (ht : ∀ i, ∑ s, w i s = 1) (hp : 2 ≤ p) : Empirical w p 1024 := by
  let : MeasurableSpace S := ⊤
  let : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  let W (i : Fin n) := PMF.ofFintype (fun s => ENNReal.ofReal (w i s))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hw i s),ht i,ENNReal.ofReal_one])
  let P i := (W i).toMeasure
  let μ := Measure.pi P
  have single (i s) : (P i).real {s} = w i s := by
    unfold Measure.real P
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hw i s)
  have marg (i : Fin n) (f : S → ℝ) :
      (∫ s, f s ∂P i) = ∑ s, w i s * f s := by
    rw [integral_fintype Integrable.of_finite]
    simp only [single,smul_eq_mul]
  have product (f : (Fin n → S) → ℝ) :
      (∫ x, f x ∂μ) = ∑ x, (∏ i, w i (x i)) * f x := by
    rw [integral_fintype Integrable.of_finite]
    refine sum_congr rfl fun x _ => ?_
    have h : μ.real {x} = ∏ i, w i (x i) := by
      rw [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod]
      exact prod_congr rfl fun i _ => single i _
    rw [h,smul_eq_mul]
  obtain ⟨x₀,_⟩ := nonempty_of_measure_ne_zero (show μ Set.univ ≠ 0 by simp [μ])
  let : Nonempty (Fin n → S) := ⟨x₀⟩
  intro g σ b hc hσ hs hb
  have hp₀ : 0 < p := by linarith
  have hpos (i s) : 0 ≤ b i s := (abs_nonneg _).trans (hb x₀ i s)
  let M (x : Fin n → S) := (∑ i, (b i (x i))^p) ^ p⁻¹
  have h₀ (x : Fin n → S) : 0 ≤ ∑ i, (b i (x i))^p :=
    sum_nonneg fun i _ => Real.rpow_nonneg (hpos i _) _
  have hm (x) : 0 ≤ M x := Real.rpow_nonneg (h₀ x) _
  have he (x) : M x ^ p = ∑ i, (b i (x i))^p := Real.rpow_inv_rpow (h₀ x) hp₀.ne'
  have bound (x t i) : |g t i (x i)| ≤ M x := by
    rw [← Real.rpow_le_rpow_iff (abs_nonneg _) (hm x) hp₀,he]
    exact (Real.rpow_le_rpow (abs_nonneg _) (hb t i _) hp₀.le).trans
      (single_le_sum (fun j _ => Real.rpow_nonneg (hpos j _) p) (mem_univ i))
  have hM : (∫ x, M x ^ p ∂μ) = ∑ i, ∑ s, w i s * b i s ^ p := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    exact sum_congr rfl fun i _ =>
      (coord_integral P i (fun s => b i s ^ p)).trans (marg i _)
  have hc' (t i) : ∫ a, g t i a ∂P i = 0 := (marg i _).trans (hc t i)
  have hs' (t) : ∑ i, (∫ a, (g t i a)^2 ∂P i) ≤ σ^2 := by
    simp_rw [marg]
    exact hs t
  have h := sup_moment P g hc' hσ hs' M hm bound hp
  rw [hM,product,product] at h
  have sets : (univ : Finset (Fin n → S)) =
      @Finset.univ (Fin n → S) (@Pi.instFintype (Fin n) (fun _ => S)
        (fun i j => Classical.propDecidable (i=j)) (Fin.fintype n) (fun _ => inferInstance)) :=
    congrArg (@Finset.univ (Fin n → S)) (Subsingleton.elim _ _)
  rw [sets] at h
  exact h

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_moment (P : Marginals D (Fin n) S) (ds : List D) (hd : ds.Nodup)
    (hp : 2 ≤ p) (h : ArraySpace D (Fin n) S E)
    (hc : ∀ d ∈ ds, ∀ i z, ∑ s, P.mass d i s • h (Function.update z d (i,s)) = 0)
    (z : D → Fin n × S) :
    average (ds.map (P.row (E := E))) (fun g => ‖g z‖^p) h ≤
      ((1024:ℝ)^p)^ds.length * expand p (ds.map (P.row (E := E)))
        ((normSeminorm ℝ E).comp (LinearMap.proj z)) h :=
  banach_moment P ds hd hp (by norm_num) (fun d _ => empirical _ (P.pos d) (P.total d) hp) h hc z

end SomeBounds.Decoupling.BanachMoments

end
