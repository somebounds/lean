module

public import SomeBounds.Decoupling.ConvexDecoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.MeanInequalities

/-!
# Moment comparison for polynomials in independent fair signs

Prove the two-point inequality by differentiating a ratio, and then
condition successively on a sign. The conditional mean keeps the order
and the coefficient of the sign has one lower order.
-/
open Finset
open scoped Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.FiniteOrder

variable {p q a b : ℝ}

private lemma reduce_power {x : ℝ} (hx : 0 < x) (q : ℝ) : x^q = x^(q-1)*x := by
  rw [← Real.rpow_add_one hx.ne', sub_add_cancel]

-- The derivative of the ratio below has the sign of the difference
-- between these two products. Differentiate this difference once.
private lemma ratio_sign (hq : 1 ≤ q) (hb : 0 ≤ b) (h : b ≤ a) :
    (a-q*b)*(a+b)^q ≤ (a+q*b)*(a-b)^q := by
  let F (x : ℝ) := (a+q*x)*(a-x)^q - (a-q*x)*(a+x)^q
  let G (x : ℝ) := q*(q+1)*x*((a+x)^(q-1)-(a-x)^(q-1))
  have hd (x : ℝ) (hx : x ∈ Set.Ioo 0 a) : HasDerivAt F (G x) x := by
    have hp : 0 < a+x := by linarith [hx.1,hx.2]
    have hn := sub_pos.mpr hx.2
    have d := hasDerivAt_id' x
    have h1 := (d.const_mul q).const_add a
    have h2 := (d.const_mul q).const_sub a
    have h3 := (d.const_sub a).rpow_const (p := q) (Or.inr hq)
    have h4 := (d.const_add a).rpow_const (p := q) (Or.inr hq)
    unfold F G
    convert (h1.mul h3).sub (h2.mul h4) using 1
    rw [reduce_power hp q, reduce_power hn q]
    ring
  have hf : Continuous F := by
    have hq0 : q ≠ 0 := by linarith
    unfold F
    fun_prop (disch := intro x; exact Or.inr hq0)
  have hm : MonotoneOn F (Set.Icc 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf.continuousOn
      (f' := G) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx.1.le)
        (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
          (sub_nonneg.mpr hq)))
  have he := hm (Set.left_mem_Icc.mpr (hb.trans h)) ⟨hb,h⟩ hb
  simpa [F] using he

private lemma ratio_deriv {x : ℝ} (hp : 2 ≤ p) (hx : 0 < x) (ha : x < a) :
    ∃ z ≤ (0:ℝ), HasDerivAt
      (fun y : ℝ => ((a+y)^p + (a-y)^p) / (a^2+(p-1)*y^2)^(p/2)) z x := by
  have hq : 1 ≤ p-1 := by linarith
  have hn := sub_pos.mpr ha
  have hpa : 0 < a := hx.trans ha
  have hpx : 0 < a + x := by positivity
  have hq0 : 0 < p-1 := by linarith
  have hD : 0 < a^2+(p-1)*x^2 := by positivity
  have d := hasDerivAt_id' x
  have h1 := (d.const_add a).rpow_const (p := p) (Or.inr (by linarith))
  have h2 := (d.const_sub a).rpow_const (p := p) (Or.inr (by linarith))
  have h3 := (((d.pow 2).const_mul (p-1)).const_add (a^2)).rpow_const
    (p := p/2) (Or.inr (by linarith))
  refine ⟨_,?_, (h1.add h2).div h3 (Real.rpow_pos_of_pos hD _).ne'⟩
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hh := sub_nonpos.mpr (ratio_sign hq hx.le ha.le)
  have hp0 : 0 < p := by linarith
  have ht := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ p*a*(a^2+(p-1)*x^2)^(p/2-1) by positivity) hh
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [reduce_power hpx p, reduce_power hn p, reduce_power hD (p/2)]
  convert ht using 1
  ring

private lemma power_sq {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : (a^2)^(p/2) = a^p := by
  rw [← Real.rpow_natCast_mul ha]
  norm_num
  congr 1
  ring

private lemma pair_pos (hp : 2 ≤ p) (hb : 0 ≤ b) (h : b ≤ a) :
    ((a+b)^p + (a-b)^p) / 2 ≤ (a^2+(p-1)*b^2)^(p/2) := by
  have hq : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  rcases (hb.trans h).eq_or_lt with h0|ha
  · have : b = 0 := by linarith
    subst b
    subst a
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p/2 ≠ 0)]
  let F (y : ℝ) := ((a+y)^p + (a-y)^p) / (a^2+(p-1)*y^2)^(p/2)
  have hc : Continuous F := by
    unfold F
    refine Continuous.div ?_ ?_ (fun x => by positivity)
    · fun_prop (disch := intro x; exact Or.inr hp0.ne')
    · fun_prop (disch := intro x; exact Or.inr (by linarith))
  have hm : AntitoneOn F (Set.Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,_,hd⟩ := ratio_deriv hp hx.1 hx.2
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨z,hz,hd⟩ := ratio_deriv hp hx.1 hx.2
      exact hd.deriv.symm ▸ hz
  have hf : F 0 = 2 := by
    simp only [F, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, power_sq ha.le]
    field_simp
    ring
  have hd := (hm (Set.left_mem_Icc.mpr ha.le) ⟨hb,h⟩ hb).trans_eq hf
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hd)

private lemma pair_nonneg (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a+b)^p + |a-b|^p) / 2 ≤ (a^2+(p-1)*b^2)^(p/2) := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact pair_pos hp hb h
  rw [add_comm a b, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  refine (pair_pos hp ha h).trans (Real.rpow_le_rpow ?_ ?_ (by linarith))
  · have : 0 < p-1 := by linarith
    positivity
  · nlinarith only [mul_nonneg (show 0 ≤ p-2 by linarith)
      (sub_nonneg.mpr (pow_le_pow_left₀ ha h 2))]

/-- The scalar inequality for one fair sign. -/
theorem two_point (hp : 2 ≤ p) (a b : ℝ) :
    (|a+b|^p + |a-b|^p) / 2 ≤ (a^2+(p-1)*b^2)^(p/2) := by
  have h := pair_nonneg hp (abs_nonneg a) (abs_nonneg b)
  rw [sq_abs,sq_abs] at h
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h
    rwa [abs_of_nonneg (add_nonneg ha hb)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, sub_neg_eq_add, ← sub_eq_add_neg] at h
    rwa [abs_of_nonneg (sub_nonneg.mpr (hb.trans ha)), add_comm]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, neg_add_eq_sub,
      show -a-b = -(a+b) by ring, abs_neg] at h
    rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)), neg_sub, add_comm]
    exact h
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, ← neg_add, neg_sub_neg, abs_sub_comm] at h
    rwa [abs_of_nonpos (add_nonpos ha hb)]

variable {X : Type*} [Fintype X]

def powerMean (q : ℝ) (f : X → ℝ) := (𝔼 x, f x ^ q) ^ q⁻¹

lemma mean_minkowski (hq : 1 ≤ q) {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    powerMean q (fun x => f x + g x) ≤ powerMean q f + powerMean q g := by
  have hx := Real.Lp_add_le_of_nonneg univ (f := f) (g := g) hq (fun i _ => hf i) (fun i _ => hg i)
  simp only [one_div] at hx
  have ha : 0 ≤ ∑ i, (f i + g i)^q :=
    sum_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) _
  have hb : 0 ≤ ∑ i, f i^q := sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  have hc : 0 ≤ ∑ i, g i^q := sum_nonneg fun i _ => Real.rpow_nonneg (hg i) _
  unfold powerMean
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, Real.div_rpow ha (by positivity),
    Real.div_rpow hb (by positivity), Real.div_rpow hc (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right hx (by positivity)

lemma mean_scale (hq : 1 ≤ q) {u : ℝ} (hu : 0 ≤ u) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    powerMean q (fun x => u * f x) = u * powerMean q f := by
  have hh : 0 ≤ 𝔼 x, f x ^ q := expect_nonneg fun x _ => Real.rpow_nonneg (hf x) _
  unfold powerMean
  simp_rw [Real.mul_rpow hu (hf _), ← mul_expect]
  rw [Real.mul_rpow (Real.rpow_nonneg hu _) hh, Real.rpow_rpow_inv hu (by linarith)]

variable {I : Type*} [Fintype I] {m : ℕ}
lemma fair_pair (g : Bool → ℝ) : (𝔼 a, g a) = (g true + g false) / 2 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

lemma sign_join (g : (Option I → Bool) → ℝ) :
    (𝔼 z, g z) = 𝔼 x : I → Bool, (g (join true x) + g (join false x)) / 2 := by
  let e := Equiv.piOptionEquivProd (α := I) (β := fun _ => Bool)
  rw [← Fintype.expect_equiv e.symm (fun z => g (join z.1 z.2)) g (fun _ => rfl)]
  rw [← univ_product_univ, expect_product, expect_comm]
  exact expect_congr rfl fun x _ => fair_pair (fun a => g (join a x))

lemma sign_second (f : (Option I → Bool) → ℝ) :
    second f = second (mean f) + second (rest f true) := by
  unfold second
  rw [sign_join, ← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  simp only [rest, mean, fair_pair]
  ring

def squareMean (p : ℝ) (f : X → ℝ) := powerMean (p/2) (fun x => (f x)^2)

lemma squareMean_eq (p : ℝ) (f : X → ℝ) :
    squareMean p f = (𝔼 x, |f x| ^ p) ^ (p/2)⁻¹ := by
  have he (x) : (f x ^ 2)^(p/2) = |f x|^p := by
    rw [← power_sq (abs_nonneg (f x)) p, sq_abs]
  simp only [squareMean, powerMean, he]

/-- Use the two-point inequality at each assignment of the remaining
signs, then apply Minkowski with exponent p/2 to the squares. -/
lemma peel_step (hp : 2 ≤ p) (f : (Option I → Bool) → ℝ) :
    squareMean p f ≤ squareMean p (mean f) + (p-1) * squareMean p (rest f true) := by
  have hq : 1 ≤ p/2 := by linarith
  have hp1 : 0 ≤ p-1 := by linarith
  unfold squareMean
  rw [← mean_scale hq hp1 (fun x => sq_nonneg (rest f true x))]
  refine le_trans ?_ (mean_minkowski hq (fun x => sq_nonneg (mean f x))
    (fun x => mul_nonneg hp1 (sq_nonneg (rest f true x))))
  change squareMean p f ≤ _
  rw [squareMean_eq, sign_join]
  refine Real.rpow_le_rpow (expect_nonneg (fun _ _ => by positivity)) ?_ (inv_nonneg.mpr (by linarith))
  refine expect_le_expect fun x _ => ?_
  have ha : mean f x + rest f true x = f (join true x) := by unfold rest; ring
  have hb : mean f x - rest f true x = f (join false x) := by
    simp only [rest,mean,fair_pair]
    ring
  simpa only [ha,hb] using two_point hp (mean f x) (rest f true x)

private lemma constant_mean [Nonempty X] (hp : 2 ≤ p) (c : ℝ) (m : ℕ) :
    squareMean p (fun _ : X => c) ≤ (p-1)^m * second (fun _ : X => c) := by
  have h : 1 ≤ (p-1)^m := one_le_pow₀ (by linarith : 1 ≤ p-1)
  simp only [second, squareMean, powerMean, Fintype.expect_const,
    Real.rpow_rpow_inv (sq_nonneg c) (show p/2 ≠ 0 by linarith)]
  exact le_mul_of_one_le_left (sq_nonneg _) h

theorem bonami_squared (hp : 2 ≤ p) (f : (I → Bool) → ℝ) (hf : OrderLE m f) :
    squareMean p f ≤ (p-1)^m * second f := by
  refine Fintype.induction_empty_option (P := fun J => ∀ (t : Fintype (J → Bool)) (k : ℕ)
    (g : (J → Bool) → ℝ), OrderLE k g → @squareMean _ t p g ≤ (p-1)^k * @second _ t g)
    ?_ ?_ ?_ I inferInstance m f hf
  · intro J L _ e ih t k g hg
    let := Fintype.ofEquiv _ e.symm
    let d := e.arrowCongr (Equiv.refl Bool)
    have h := ih inferInstance k _ (hg.relabel e.symm)
    unfold squareMean powerMean second at h ⊢
    rw [← Fintype.expect_equiv d (fun x => (g (x ∘ e.symm)^2)^(p/2))
          (fun x => (g x^2)^(p/2)) (fun _ => rfl),
        ← Fintype.expect_equiv d (fun x => g (x ∘ e.symm)^2) (fun x => g x^2) (fun _ => rfl)]
    exact h
  · intro t k g _
    let x : PEmpty → Bool := PEmpty.elim
    have he : g = fun _ => g x := funext fun y => congrArg g (Subsingleton.elim y x)
    rw [he]
    exact constant_mean hp _ _
  · intro J _ ih
    let std : Fintype (Option J → Bool) := inferInstance
    intro t k g hg
    rw [Subsingleton.elim t std]
    clear t
    cases k with
    | zero =>
      let x : Option J → Bool := fun _ => true
      have he : g = fun _ => g x := funext fun y => hg.order_zero y x
      rw [he]
      exact constant_mean hp _ _
    | succ k =>
      obtain ⟨ha,hb⟩ := hg.peel
      refine (peel_step hp g).trans ((add_le_add (ih inferInstance _ _ ha)
        (mul_le_mul_of_nonneg_left (ih inferInstance _ _ (hb true)) (by linarith : 0 ≤ p-1))).trans_eq ?_)
      rw [sign_second, pow_succ]
      ring

/-- Bonami–Beckner for real degree at most m on the uniform sign cube. -/
theorem bonami (hp : 2 ≤ p) (f : (I → Bool) → ℝ) (hf : OrderLE m f) :
    (𝔼 x, |f x| ^ p) ^ (1 / p) ≤ (p-1)^((m:ℝ)/2) * Real.sqrt (second f) := by
  have h := bonami_squared hp f hf
  rw [squareMean_eq] at h
  have hq : 0 ≤ p-1 := by linarith
  have hn := second_nn f
  have hz : 0 ≤ 𝔼 x, |f x|^p := expect_nonneg fun _ _ => by positivity
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hz, ← Real.rpow_natCast_mul hq] at h1
  rw [show (p/2)⁻¹ * (1/2:ℝ) = 1 / p by ring, ← div_eq_mul_one_div] at h1
  exact h1

theorem bonami_fourth (f : (I → Bool) → ℝ) (hf : OrderLE m f) :
    fourth f ≤ ((3:ℝ)^m * second f)^2 := by
  have h := bonami_squared (p := 4) (by norm_num) f hf
  unfold squareMean powerMean at h
  norm_num at h
  have he (x) : ((f x)^2)^2 = (f x)^4 := by ring
  simp only [he] at h
  have hn : 0 ≤ fourth f := expect_nonneg fun _ _ => by positivity
  have ht : (fourth f)^((2:ℝ)⁻¹) ≤ 3^m * second f := by simpa only [one_div, fourth] using h
  have hz := pow_le_pow_left₀ (Real.rpow_nonneg hn _) ht 2
  rwa [← Real.rpow_mul_natCast hn, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_one] at hz

/-- Paley–Zygmund at one quarter of the mean of the square, using
the strict inequality at half the root mean square. -/
theorem bonami_lower (f : (I → Bool) → ℝ) (hf : OrderLE m f)
    (hp : 0 < second f) :
    9 / (16 * (9:ℝ)^m) ≤ 𝔼 x, hit (Real.sqrt (second f) / 2) |f x| := by
  let t := Real.sqrt (second f) / 2
  let b := fun x => hit t |f x|
  have he : 0 ≤ 𝔼 x, b x := expect_nonneg fun _ _ => hit_nn _ _
  have h : second f ≤ t^2 + 𝔼 x, (f x)^2 * b x := by
    rw [← Fintype.expect_const (ι := I → Bool) (t^2), ← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    dsimp [b, hit]
    split
    · rw [mul_one]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rename_i hc
      rw [mul_zero, add_zero]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hc) 2
  have ht : t^2 = second f / 4 := by
    unfold t
    rw [div_pow, Real.sq_sqrt hp.le]
    norm_num
  have hsq : (3 * second f / 4)^2 ≤ (𝔼 x, (f x)^2 * b x)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [h,ht]) _
  have hcs := expect_mul_sq_le_sq_mul_sq univ (fun x => (f x)^2) b
  have hid (x) : b x ^ 2 = b x := by unfold b hit; split <;> simp
  simp only [hid, ← pow_mul, show 2*2 = 4 by rfl] at hcs
  have hu := hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right (bonami_fourth f hf) he))
  rw [mul_pow, pow_right_comm, show (3:ℝ)^2 = 9 by norm_num] at hu
  change 9 / (16 * (9:ℝ)^m) ≤ 𝔼 x, b x
  apply (div_le_iff₀ (by positivity : 0 < 16 * (9:ℝ)^m)).mpr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hu]

def walshSum (s : Finset (Finset I)) (c : Finset I → ℝ) (x : I → Bool) : ℝ :=
  ∑ a ∈ s, c a * ∏ i ∈ a, (if x i then (1:ℝ) else -1)

omit [Fintype I] in
lemma walsh_order (s : Finset (Finset I)) (c : Finset I → ℝ) (hs : ∀ a ∈ s, a.card ≤ m) :
    OrderLE m (walshSum s c) := by
  refine OrderLE.sum (m := m) s (fun a (x : I → Bool) => c a * ∏ i ∈ a, if x i then (1:ℝ) else -1) ?_
  intro a ha
  refine .term _ a (hs a ha) fun x y hxy => ?_
  exact congrArg (c a * ·) (prod_congr rfl fun i hi => by rw [hxy i hi])

lemma second_positive (f : (I → Bool) → ℝ) (hn : ∃ x, f x ≠ 0) : 0 < second f := by
  obtain ⟨x,hx⟩ := hn
  rw [second, Fintype.expect_eq_sum_div_card]
  exact div_pos (sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero hx⟩)
    (by positivity)

/-- The degree is bounded by the sizes of the monomials' supports.
Probability here is the fraction of sign assignments in the event. -/
theorem walsh_bounds (s : Finset (Finset I)) (c : Finset I → ℝ) (hs : ∀ a ∈ s, a.card ≤ m)
    (hn : ∃ x, walshSum s c x ≠ 0) :
    let f := walshSum s c
    fourth f ≤ ((3:ℝ)^m * second f)^2 ∧
      9 / (16 * (9:ℝ)^m) ≤
        ((univ.filter (fun x => Real.sqrt (second f) / 2 < |f x|)).card : ℝ) /
          Fintype.card (I → Bool) := by
  have hd := walsh_order s c hs
  refine ⟨bonami_fourth _ hd, ?_⟩
  have h := bonami_lower _ hd (second_positive _ hn)
  rw [Fintype.expect_eq_sum_div_card] at h
  simpa only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using h

/-- The moment inequality directly in terms of a finite multilinear
polynomial with real coefficients and independent fair signs. -/
theorem walsh_moment (hp : 2 ≤ p)
    (s : Finset (Finset I)) (c : Finset I → ℝ) (hs : ∀ a ∈ s, a.card ≤ m) :
    (𝔼 x, |walshSum s c x| ^ p) ^ (1 / p) ≤
      (p-1)^((m:ℝ)/2) * Real.sqrt (second (walshSum s c)) :=
  bonami hp _ (walsh_order s c hs)

end SomeBounds.Decoupling.FiniteOrder
