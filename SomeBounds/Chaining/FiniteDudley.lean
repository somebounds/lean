module

public import Mathlib

/-!
# Chaining on a finite sign cube

We bound the root mean square of the supremum. Each of the m new centers
at a given scale has one parent. The maximum over these m increments costs
a factor of √log(2m). We take a smallest net at the upper endpoint of each
dyadic interval so the bound on net sizes need not be monotone.

A zero row and a diameter bound give Dudley's packing integral. A coordinate
envelope gives the conditional bound used in Pollard's inequality (7.10).
-/

@[expose] public noncomputable section

open Finset Set MeasureTheory Filter Topology
open scoped ENNReal

namespace FiniteDudley

variable {Ω ι A : Type*}

def signRow (I : Finset ι) (e : ι → Bool) (z : ι → ℝ) :=
  ∑ i ∈ I, (if e i then (1 : ℝ) else -1) * z i

def distSq (I : Finset ι) (v : A → ι → ℝ) (a b : A) :=
  ∑ i ∈ I, (v a i - v b i)^2

def packSizes (I : Finset ι) (v : A → ι → ℝ) (t : ℝ) : Set ℕ :=
  {k | ∃ S : Finset A, S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → t^2 < distSq I v a b}

def packing (I : Finset ι) (v : A → ι → ℝ) (t : ℝ) : ℕ := sSup (packSizes I v t)

def HasNet (d₂ : A → A → ℝ) (r₂ : ℝ) (N : ℕ) : Prop :=
  ∃ c : Finset A, c.card ≤ N ∧ ∀ a, ∃ b ∈ c, d₂ a b ≤ r₂

def entropyHeight (N : ℝ → ℕ) (t : ℝ) := Real.sqrt (Real.log (N t))

def bernProb [Fintype ι] (q : ι → ℝ) (B : ι → Bool) :=
  ∏ i, if B i then q i else 1 - q i

/-! ## Second moments of finite maxima -/

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ e, 0 ≤ w e
  mass : (∑ e, w e) = 1

namespace Law

variable [Fintype Ω]

def avg (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ e, P.w e * f e
def rms (P : Law Ω) (f : Ω → ℝ) : ℝ := Real.sqrt (P.avg fun e => (f e)^2)

variable (P : Law Ω)

private lemma mono {f g : Ω → ℝ} (h : ∀ e, f e ≤ g e) : P.avg f ≤ P.avg g :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (P.nonneg e)

private lemma const (x : ℝ) : P.avg (fun _ => x) = x := by
  rw [avg, ← sum_mul, P.mass, one_mul]

private lemma add (f g : Ω → ℝ) :
    P.avg (fun e => f e + g e) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

private lemma scale (c : ℝ) (f : Ω → ℝ) :
    P.avg (fun e => c * f e) = c * P.avg f := by
  simp only [avg, mul_sum, mul_left_comm c]

private lemma rms_sq (f : Ω → ℝ) : P.rms f ^ 2 = P.avg (fun e => (f e)^2) :=
  Real.sq_sqrt (sum_nonneg fun e _ => mul_nonneg (P.nonneg e) (sq_nonneg _))

private lemma rms_const {x : ℝ} (hx : 0 ≤ x) : P.rms (fun _ => x) = x := by
  rw [rms, P.const, Real.sqrt_sq hx]

private lemma cauchy (f g : Ω → ℝ) :
    P.avg (fun e => f e * g e) ≤ P.rms f * P.rms g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun e => Real.sqrt (P.w e) * f e) (fun e => Real.sqrt (P.w e) * g e)
  have eq (e : Ω) : Real.sqrt (P.w e) * f e * (Real.sqrt (P.w e) * g e) =
      P.w e * (f e * g e) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (P.nonneg e)]
  simpa only [eq, mul_pow, Real.sq_sqrt (P.nonneg _), rms, avg] using h

private lemma mean_le (f : Ω → ℝ) : P.avg f ≤ P.rms f := by
  simpa only [mul_one, P.rms_const zero_le_one] using P.cauchy f (fun _ => 1)

private lemma triangle {f g h : Ω → ℝ} (hf : ∀ e, 0 ≤ f e)
    (le : ∀ e, f e ≤ g e + h e) : P.rms f ≤ P.rms g + P.rms h := by
  have hg : 0 ≤ P.rms g := Real.sqrt_nonneg _
  have hh : 0 ≤ P.rms h := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hg hh, ?_⟩
  calc
    _ ≤ P.avg (fun e => (g e)^2 + (h e)^2 + 2 * (g e * h e)) := P.mono fun e =>
      (pow_le_pow_left₀ (hf e) (le e) 2).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [P.add, P.add, P.scale, ← P.rms_sq, ← P.rms_sq]
      linarith [P.cauchy g h]

/-- Exponential control above a threshold gives a second moment without
integrating a tail bound. -/
private lemma sq_le_exp {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    x^2 ≤ 2 * a^2 + 8 * Real.exp (x - a) := by
  have le : x ≤ a + 2 * Real.exp ((x - a) / 2) := by
    linarith [Real.add_one_le_exp ((x - a) / 2)]
  have id : Real.exp (x - a) = Real.exp ((x - a) / 2)^2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [id]
  nlinarith [pow_le_pow_left₀ hx le 2, sq_nonneg (a - 2 * Real.exp ((x - a) / 2))]

/-- Use the exponential moment at λ = √log(2m) / R. -/
private lemma moment {f : Ω → ℝ} (hf : ∀ e, 0 ≤ f e) {R m : ℝ}
    (hR : 0 < R) (hm : 1 ≤ m)
    (mg : ∀ l : ℝ, 0 ≤ l → P.avg (fun e => Real.exp (l * f e)) ≤
      2 * m * Real.exp ((l * R)^2)) :
    P.rms f ≤ 8 * R * Real.sqrt (Real.log (2 * m)) := by
  let a := Real.log (2 * m)
  have ha : 1/2 ≤ a := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 2*m by linarith)
    dsimp [a]
    linarith [Real.log_two_gt_d9]
  have ha0 : 0 < a := by linarith
  let l := Real.sqrt a / R
  have hl : 0 < l := by unfold l; positivity
  have hscale : l * R = Real.sqrt a := div_mul_cancel₀ _ hR.ne'
  have bound : P.avg (fun e => Real.exp (l * f e - 2 * a)) ≤ 1 := by
    simp_rw [sub_eq_add_neg, Real.exp_add, mul_comm _ (Real.exp (-(2 * a)))]
    rw [P.scale]
    refine (mul_le_mul_of_nonneg_left (mg l hl.le) (Real.exp_pos _).le).trans ?_
    rw [hscale, Real.sq_sqrt ha0.le,
      show 2 * m = Real.exp a from (Real.exp_log (by linarith : 0 < 2 * m)).symm,
      ← Real.exp_add, ← Real.exp_add]
    simp [two_mul]
  have sqle : (l * P.rms f)^2 ≤ (8 * a)^2 := by
    rw [mul_pow, P.rms_sq, ← P.scale]
    refine (P.mono (g := fun e => 2 * (2 * a)^2 + 8 * Real.exp (l * f e - 2 * a))
      fun e => by rw [← mul_pow]; exact sq_le_exp (mul_nonneg hl.le (hf e)) _).trans ?_
    rw [P.add, P.const, P.scale]
    nlinarith [sq_nonneg (a - 1/2)]
  apply le_of_mul_le_mul_left _ hl
  calc
    _ ≤ 8 * a := (le_of_sq_le_sq sqle (by positivity))
    _ = l * (8 * R * Real.sqrt a) := by
      rw [show l * (8 * R * Real.sqrt a) = 8 * (l * R) * Real.sqrt a by ring,
        hscale, mul_assoc, ← sq, Real.sq_sqrt ha0.le]

end Law

section Cube

variable [Fintype ι] [DecidableEq ι] {I : Finset ι} {G : ℝ}
  {P : Law (ι → Bool)}

private def Subgaussian (P : Law (ι → Bool)) (I : Finset ι) (G : ℝ) : Prop :=
  ∀ z : ι → ℝ, P.avg (fun e => Real.exp (signRow I e z)) ≤ Real.exp (G * ∑ i ∈ I, (z i)^2)

private lemma mgf_scaled (hG : 0 < G) (mg : Subgaussian P I G)
    (z : ι → ℝ) {r : ℝ} (hz : ∑ i ∈ I, (z i)^2 ≤ r^2) (l : ℝ) :
    P.avg (fun e => Real.exp (l * signRow I e z)) ≤
      Real.exp ((l * (Real.sqrt G * r))^2) := by
  have eq (e : ι → Bool) : signRow I e (fun i => l * z i) = l * signRow I e z := by
    simp only [signRow, mul_sum, mul_left_comm l]
  simp_rw [← eq]
  refine (mg _).trans (Real.exp_le_exp.mpr ?_)
  simp only [mul_pow, ← mul_sum, Real.sq_sqrt hG.le]
  calc
    _ ≤ G * (l^2 * r^2) := by gcongr
    _ = _ := by ring

/-- The two signs of each increment contribute one term each to the sum of
exponential moments. -/
private lemma maximum (hG : 0 < G) (mg : Subgaussian P I G) {r : ℝ} (hr : 0 < r)
    {C : Finset A} (hne : C.Nonempty) (z : A → ι → ℝ)
    (hz : ∀ a ∈ C, ∑ i ∈ I, (z a i)^2 ≤ r^2) :
    ∃ M : (ι → Bool) → ℝ, (∀ e, 0 ≤ M e) ∧
      (∀ a ∈ C, ∀ e, |signRow I e (z a)| ≤ M e) ∧
      P.rms M ≤ 8 * (Real.sqrt G * r) * Real.sqrt (Real.log (2 * C.card)) := by
  choose j mem best using fun e : ι → Bool =>
    exists_max_image C (fun a => |signRow I e (z a)|) hne
  let M e := |signRow I e (z (j e))|
  have nn (e) : 0 ≤ M e := abs_nonneg _
  refine ⟨M, nn, fun a ha e => best e a ha, P.moment nn (by positivity) ?_ ?_⟩
  · exact_mod_cast hne.card_pos
  intro l _hl
  let Y a e := Real.exp (l * signRow I e (z a)) + Real.exp (-l * signRow I e (z a))
  have row (a) (ha : a ∈ C) : P.avg (Y a) ≤ 2 * Real.exp ((l * (Real.sqrt G * r))^2) := by
    unfold Y
    rw [P.add, two_mul]
    refine add_le_add (mgf_scaled hG mg _ (hz a ha) l) ?_
    simpa only [neg_mul, neg_sq] using mgf_scaled hG mg _ (hz a ha) (-l)
  have le (e) : Real.exp (l * M e) ≤ ∑ a ∈ C, Y a e := by
    refine le_trans ?_ (single_le_sum (f := fun a => Y a e)
      (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mem e))
    dsimp [M, Y]
    rcases le_total 0 (signRow I e (z (j e))) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (P.mono le).trans ?_
  rw [Law.avg]
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum row).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-! ## Dyadic approximation -/

private def Nets (I : Finset ι) (v : A → ι → ℝ) (L d : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) (d / 2), ∃ m : ℕ, HasNet (distSq I v) ((L * t)^2) m ∧
    Real.sqrt (Real.log (2 * m)) ≤ 2 * h t

omit [Fintype ι] [DecidableEq ι] in
/-- The minimum number of centers at radius Lr/2 is bounded by every
available net size for t in (r/4, r/2]. -/
private lemma choose_net [Nonempty A] {v : A → ι → ℝ} {L d r : ℝ} {h : ℝ → ℝ}
    (nets : Nets I v L d h) (hL : 0 ≤ L) (hr : 0 < r) (rd : r ≤ d) :
    ∃ C : Finset A, C.Nonempty ∧
      (∀ a, ∃ b ∈ C, distSq I v a b ≤ (L * (r/2))^2) ∧
      ∀ t ∈ Ioc (r/4) (r/2), Real.sqrt (Real.log (2 * C.card)) ≤ 2 * h t := by
  classical
  have ex : ∃ m, HasNet (distSq I v) ((L * (r/2))^2) m := by
    obtain ⟨m, hm, _⟩ := nets (r/2) ⟨by linarith, by linarith⟩
    exact ⟨m, hm⟩
  obtain ⟨C, hc, cov⟩ := Nat.find_spec ex
  obtain ⟨b, hb, _⟩ := cov (Classical.arbitrary A)
  have ne : C.Nonempty := ⟨b, hb⟩
  refine ⟨C, ne, cov, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith [ht.1]
  obtain ⟨m, ⟨S, hs, cover⟩, hm⟩ := nets t ⟨ht0, by linarith [ht.2]⟩
  have le : C.card ≤ m := by
    refine hc.trans (Nat.find_min' ex ⟨S, hs, fun a => ?_⟩)
    obtain ⟨b, hb, hdist⟩ := cover a
    exact ⟨b, hb, hdist.trans (pow_le_pow_left₀ (mul_nonneg hL ht0.le)
      (mul_le_mul_of_nonneg_left ht.2 hL) 2)⟩
  have pos : 0 < (C.card : ℝ) := by exact_mod_cast ne.card_pos
  exact (Real.sqrt_le_sqrt (Real.log_le_log (by positivity : (0 : ℝ) < 2 * C.card)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)))).trans hm

private def area (h : ℝ → ℝ) (a b : ℝ) :=
  ∫⁻ t in Ioc a b, ENNReal.ofReal (h t)

/-- The length r/4 of the interval pays for the scale r in the increment. -/
private lemma increment_cost {X r L b : ℝ} {h : ℝ → ℝ}
    (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hx : X ≤ 8 * (Real.sqrt G * (L * r)) * b)
    (le : ∀ t ∈ Ioc (r/4) (r/2), b ≤ 2 * h t) :
    ENNReal.ofReal X ≤ ENNReal.ofReal (64 * Real.sqrt G * L) * area h (r/4) (r/2) := by
  have lo : ENNReal.ofReal (b/2 * (r/2 - r/4)) ≤ area h (r/4) (r/2) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ b/2), ← Real.volume_Ioc, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioc fun t ht =>
      ENNReal.ofReal_le_ofReal (by linarith [le t ht])
  calc
    _ ≤ ENNReal.ofReal ((64 * Real.sqrt G * L) * (b/2 * (r/2 - r/4))) :=
      ENNReal.ofReal_le_ofReal (hx.trans (le_of_eq (by ring)))
    _ ≤ _ := by rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_of_nonneg_left lo (by positivity)

private def Approx (I : Finset ι) (v : A → ι → ℝ) (r : ℝ) (Y : (ι → Bool) → ℝ) :=
  ∀ a, ∃ z : ι → ℝ, (∑ i ∈ I, (v a i - z i)^2) ≤ r^2 ∧ ∀ e, |signRow I e z| ≤ Y e

/-- Each new center is joined to one of the previous approximants. -/
private lemma refine_net [Nonempty A] {v : A → ι → ℝ} {L d r : ℝ} {h : ℝ → ℝ}
    (hG : 0 < G) (mg : Subgaussian P I G) (hL : 0 < L)
    (nets : Nets I v L d h) (hr : 0 < r) (rd : r ≤ d)
    {Y : (ι → Bool) → ℝ} (hy : ∀ e, 0 ≤ Y e) (ap : Approx I v (L * r) Y)
    (cost : ENNReal.ofReal (P.rms Y) ≤ ENNReal.ofReal (64 * Real.sqrt G * L) * area h (r/2) d) :
    ∃ X : (ι → Bool) → ℝ, (∀ e, 0 ≤ X e) ∧ Approx I v (L * (r/2)) X ∧
      ENNReal.ofReal (P.rms X) ≤ ENNReal.ofReal (64 * Real.sqrt G * L) * area h (r/2/2) d := by
  obtain ⟨C, ne, cov, height⟩ := choose_net nets hL.le hr rd
  choose z near small using ap
  obtain ⟨M, nn, dom, bound⟩ := maximum hG mg (mul_pos hL hr) ne
    (fun a i => v a i - z a i) (fun a _ => near a)
  have pos (e) := add_nonneg (nn e) (hy e)
  refine ⟨fun e => M e + Y e, pos, fun a => ?_, ?_⟩
  · obtain ⟨b, hb, close⟩ := cov a
    refine ⟨v b, close, fun e => ?_⟩
    have eq : signRow I e (v b) =
        signRow I e (fun i => v b i - z b i) + signRow I e (z b) := by
      simp only [signRow, mul_sub, sum_sub_distrib, sub_add_cancel]
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add (dom b hb e) (small b e))
  · have inc := increment_cost hL.le (Real.sqrt_nonneg _) bound height
    have split : area h (r/2/2) d = area h (r/4) (r/2) + area h (r/2) d := by
      unfold area
      rw [show r/2/2 = r/4 by ring, ← Ioc_union_Ioc_eq_Ioc
        (show r/4 ≤ r/2 by linarith) (show r/2 ≤ d by linarith)]
      exact lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)
    refine (ENNReal.ofReal_le_ofReal (P.triangle (g := M) (h := Y) pos fun _ => le_rfl)).trans ?_
    rw [ENNReal.ofReal_add (show 0 ≤ P.rms M from Real.sqrt_nonneg _)
      (show 0 ≤ P.rms Y from Real.sqrt_nonneg _), split, mul_add]
    exact add_le_add inc cost

private def supRow (I : Finset ι) (v : A → ι → ℝ) (e : ι → Bool) :=
  ⨆ a, |signRow I e (v a)|

private lemma residual [Nonempty A] {v : A → ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    {Y : (ι → Bool) → ℝ} (ap : Approx I v r Y) :
    P.rms (supRow I v) ≤ P.rms Y + I.card * r := by
  have le (e) : supRow I v e ≤ Y e + I.card * r := by
    refine ciSup_le fun a => ?_
    obtain ⟨z, near, bound⟩ := ap a
    have eq : signRow I e (v a) = signRow I e z + signRow I e (fun i => v a i - z i) := by
      simp only [signRow, mul_sub, sum_sub_distrib, add_sub_cancel]
    rw [eq]
    refine (abs_add_le _ _).trans (add_le_add (bound e) ?_)
    calc
      _ ≤ ∑ i ∈ I, |(if e i then (1 : ℝ) else -1) * (v a i - z i)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, r := by
        refine sum_le_sum fun i hi => ?_
        have h := (single_le_sum (f := fun j => (v a j - z j)^2)
          (fun _ _ => sq_nonneg _) hi).trans near
        have le : |v a i - z i| ≤ r := le_of_sq_le_sq (by rwa [sq_abs]) hr
        rw [abs_mul]
        split <;> simpa only [abs_neg, abs_one, one_mul] using le
      _ = _ := by simp
  simpa only [P.rms_const (show 0 ≤ (I.card : ℝ) * r by positivity)] using
    P.triangle (f := supRow I v) (g := Y) (h := fun _ => I.card * r)
      (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) le

/-- Chaining with a common radius Ld about the origin. Neither the index
type nor the entropy integral needs to be finite. -/
private lemma chaining [Nonempty A] {v : A → ι → ℝ} {L d : ℝ} {h : ℝ → ℝ}
    (hG : 0 < G) (mg : Subgaussian P I G) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (rows : ∀ a, ∑ i ∈ I, (v a i)^2 ≤ (L*d)^2) (nets : Nets I v L d h) :
    ENNReal.ofReal (P.rms (supRow I v)) ≤
      ENNReal.ofReal (64 * Real.sqrt G * L) * area h 0 d := by
  have base : Approx I v (L*d) (fun _ => 0) := by
    intro a
    exact ⟨fun _ => 0, by simpa using rows a, fun e => by simp [signRow]⟩
  rcases (mul_nonneg hL hd).eq_or_lt with zero | pos
  · have le := residual (P := P) (mul_nonneg hL hd) base
    rw [P.rms_const le_rfl, ← zero, mul_zero, add_zero] at le
    rw [ENNReal.ofReal_of_nonpos le]
    exact bot_le
  have lp : 0 < L := lt_of_le_of_ne hL fun e => by rw [← e, zero_mul] at pos; exact lt_irrefl _ pos
  have dp : 0 < d := lt_of_le_of_ne hd fun e => by rw [← e, mul_zero] at pos; exact lt_irrefl _ pos
  let r (n : ℕ) := d * (1/2 : ℝ)^n
  have rp (n) : 0 < r n := by dsimp [r]; positivity
  have rd (n) : r n ≤ d :=
    mul_le_of_le_one_right hd (pow_le_one₀ (by norm_num) (by norm_num))
  have build (n : ℕ) : ∃ Y : (ι → Bool) → ℝ, (∀ e, 0 ≤ Y e) ∧ Approx I v (L * r n) Y ∧
      ENNReal.ofReal (P.rms Y) ≤ ENNReal.ofReal (64 * Real.sqrt G * L) * area h (r n/2) d := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0, fun _ => le_rfl, by simpa [r] using base, ?_⟩
      rw [P.rms_const le_rfl, ENNReal.ofReal_zero]
      exact bot_le
    | succ n ih =>
      obtain ⟨Y, hy, ap, cost⟩ := ih
      rw [show r (n+1) = r n/2 by unfold r; rw [pow_succ]; ring]
      exact refine_net hG mg lp nets (rp n) (rd n) hy ap cost
  have lim : Tendsto (fun n => (I.card : ℝ) * (L * r n)) atTop (𝓝 0) := by
    simpa [r] using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul d).const_mul L).const_mul (I.card : ℝ)
  have lim' : Tendsto (fun n => ENNReal.ofReal (P.rms (supRow I v) - I.card * (L * r n)))
      atTop (𝓝 (ENNReal.ofReal (P.rms (supRow I v)))) := by
    simpa only [Function.comp_def, sub_zero] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := P.rms (supRow I v))).sub lim)
  refine le_of_tendsto lim' (Eventually.of_forall fun n => ?_)
  obtain ⟨Y, _, ap, cost⟩ := build n
  refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr
    (residual (P := P) (mul_nonneg hL (rp n).le) ap))).trans (cost.trans ?_)
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set
    (Ioc_subset_Ioc_left (show 0 ≤ r n/2 by linarith [rp n]))) (by positivity)

end Cube

/-! ## From packings to nets -/

private lemma distSq_comm (I : Finset ι) (v : A → ι → ℝ) (a b : A) :
    distSq I v a b = distSq I v b a :=
  sum_congr rfl fun _ _ => by rw [sub_sq_comm]

/-- Boundedness matters because the supremum of an unbounded subset of ℕ
is zero. A finite cover of the projected rows bounds every packing. -/
private lemma pack_bounded (I : Finset ι) (v : A → ι → ℝ) (a₀ : A) {d t : ℝ}
    (hd : IsLUB (Set.range fun ab : A × A => Real.sqrt (distSq I v ab.1 ab.2)) d)
    (ht : 0 < t) : BddAbove (packSizes I v t) := by
  classical
  let x (a : A) : EuclideanSpace ℝ ↥I := WithLp.toLp 2 fun i => v a i
  have eq (a b) : dist (x a) (x b) = Real.sqrt (distSq I v a b) := by
    rw [EuclideanSpace.dist_eq, distSq, ← I.sum_attach]
    simp only [x, Real.dist_eq, sq_abs]
    rfl
  obtain ⟨S, fin, cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (x a₀) d).totallyBounded (t/2) (by positivity)
  have centers (a) : ∃ b ∈ S, dist (x a) b < t/2 := by
    have mem : x a ∈ Metric.closedBall (x a₀) d := by
      rw [Metric.mem_closedBall, eq]
      exact hd.1 (Set.mem_range_self (a, a₀))
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (cov mem)
    obtain ⟨hs, hdist⟩ := Set.mem_iUnion.mp hb
    exact ⟨b, hs, Metric.mem_ball.mp hdist⟩
  choose c mem near using centers
  refine ⟨fin.toFinset.card, ?_⟩
  rintro _ ⟨T, rfl, sep⟩
  refine card_le_card_of_injOn c (fun a _ => fin.mem_toFinset.mpr (mem a)) ?_
  intro a ha b hb same
  by_contra ne
  have le : dist (x a) (x b) ≤ t := by
    refine (dist_triangle_right (x a) (x b) (c a)).trans ?_
    rw [same]
    linarith [near b, show dist (x a) (c b) < t/2 by rw [← same]; exact near a]
  rw [eq] at le
  exact (sep a ha b hb ne).not_ge (Real.sqrt_le_iff.mp le).2

private lemma packing_net (I : Finset ι) (v : A → ι → ℝ) (a₀ : A) {d t : ℝ}
    (hd : IsLUB (Set.range fun ab : A × A => Real.sqrt (distSq I v ab.1 ab.2)) d)
    (ht : 0 < t) (td : t < d) :
    2 ≤ packing I v t ∧ HasNet (distSq I v) (t^2) (packing I v t) := by
  classical
  have ub := pack_bounded I v a₀ hd ht
  have ex : ∃ a b, t^2 < distSq I v a b := by
    by_contra! le
    refine td.not_ge (hd.2 ?_)
    rintro _ ⟨⟨a,b⟩, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨ht.le, le a b⟩
  obtain ⟨a, b, far⟩ := ex
  have ne : a ≠ b := by
    rintro rfl
    simp [distSq, not_lt.mpr (sq_nonneg t)] at far
  have pair : 2 ∈ packSizes I v t := by
    refine ⟨{a,b}, card_pair ne, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl) h
    · exact (h rfl).elim
    · exact far
    · rwa [distSq_comm]
    · exact (h rfl).elim
  refine ⟨le_csSup ub pair, ?_⟩
  obtain ⟨C, hc, sep⟩ := (show packing I v t ∈ packSizes I v t from
    Nat.sSup_mem ⟨2, pair⟩ ub)
  refine ⟨C, hc.le, fun x => ?_⟩
  by_contra! bad
  have out : x ∉ C := by
    intro hx
    have h := bad x hx
    simp [distSq, not_lt.mpr (sq_nonneg t)] at h
  have larger : (insert x C).card ∈ packSizes I v t := by
    refine ⟨insert x C, rfl, ?_⟩
    simp only [Finset.mem_insert]
    rintro y (rfl | hy) z (rfl | hz) h
    · exact (h rfl).elim
    · exact bad _ hz
    · rw [distSq_comm]; exact bad _ hy
    · exact sep y hy z hz h
  have le : (insert x C).card ≤ packing I v t := le_csSup ub larger
  rw [card_insert_of_notMem out, hc] at le
  exact Nat.not_succ_le_self _ le

private lemma packing_height {m : ℕ} (hm : 2 ≤ m) :
    Real.sqrt (Real.log (2 * m)) ≤ 2 * Real.sqrt (Real.log m) := by
  have two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have pos : 0 < (m : ℝ) := by linarith
  have nn := Real.log_nonneg (show 1 ≤ (m : ℝ) by linarith)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Real.log_mul (by norm_num) pos.ne', mul_pow, Real.sq_sqrt nn]
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) two]

/-- Dudley's integral inequality for a subgaussian sign law, with
D = 64√G. The zero row restricts the radius about the origin to d. -/
theorem dudleySubgaussian {ι A : Type*} [Fintype ι] [DecidableEq ι] {G : ℝ} (hG : 0 < G)
    (I : Finset ι) (μ : (ι → Bool) → ℝ) (hμ : ∀ e, 0 ≤ μ e) (mass : (∑ e, μ e) = 1)
    (mg : ∀ z, (∑ e, μ e * Real.exp (signRow I e z)) ≤ Real.exp (G * ∑ i ∈ I, (z i)^2))
    (v : A → ι → ℝ) (zero : ∃ a, ∀ i ∈ I, v a i = 0)
    (d : ℝ) (hd : IsLUB (Set.range fun ab : A × A => Real.sqrt (distSq I v ab.1 ab.2)) d) :
    ENNReal.ofReal (∑ e, μ e * (⨆ a, |signRow I e (v a)|)) ≤ ENNReal.ofReal (64 * Real.sqrt G) *
      ∫⁻ t in Ioc 0 d, ENNReal.ofReal (Real.sqrt (Real.log (packing I v t))) := by
  obtain ⟨a₀, hz⟩ := zero
  let _ : Nonempty A := ⟨a₀⟩
  let P : Law (ι → Bool) := ⟨μ, hμ, mass⟩
  have radius (a) : Real.sqrt (distSq I v a a₀) ≤ d := hd.1 (Set.mem_range_self (a, a₀))
  have pos := (Real.sqrt_le_iff.mp (radius a₀)).1
  have rows (a) : ∑ i ∈ I, (v a i)^2 ≤ (1*d)^2 := by
    rw [one_mul]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (Real.sqrt_le_iff.mp (radius a)).2
    intro i hi
    rw [hz i hi, sub_zero]
  have nets : Nets I v 1 d (entropyHeight (packing I v)) := by
    intro t ht
    obtain ⟨two, net⟩ := packing_net I v a₀ hd ht.1 (by linarith [ht.1, ht.2])
    exact ⟨packing I v t, by rwa [one_mul], packing_height two⟩
  refine (ENNReal.ofReal_le_ofReal (P.mean_le (supRow I v))).trans ?_
  simpa only [mul_one, area, entropyHeight] using chaining (P := P) hG mg zero_le_one pos rows nets

/-! ## Uniform signs -/

private def uniform (ι : Type*) [Fintype ι] [DecidableEq ι] : Law (ι → Bool) where
  w _ := 1 / (Fintype.card (ι → Bool) : ℝ)
  nonneg _ := by positivity
  mass := by simp

private lemma uniform_avg [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    (uniform ι).avg f = (∑ e, f e) / Fintype.card (ι → Bool) := by
  change (∑ e, 1 / (Fintype.card (ι → Bool) : ℝ) * f e) = _
  rw [← mul_sum, div_mul_eq_mul_div, one_mul]

/-- Hoeffding's bound on the cube follows by factoring the exponential
moment into hyperbolic cosines. -/
private lemma uniform_mgf [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    Subgaussian (uniform ι) I (1/2) := by
  intro z
  let x i := if i ∈ I then z i else 0
  let p (i : ι) (b : Bool) := Real.exp ((if b then (1 : ℝ) else -1) * x i) / 2
  have eq (e : ι → Bool) :
      ∏ i, p i (e i) = Real.exp (signRow I e z) / Fintype.card (ι → Bool) := by
    have id : (∑ i, (if e i then (1 : ℝ) else -1) * x i) = signRow I e z := by
      simp [x, signRow, mul_ite, Finset.sum_ite_mem]
    unfold p
    rw [prod_div_distrib, ← Real.exp_sum, id, prod_const, card_univ, Fintype.card_fun]
    simp
  have cosh (i : ι) : (∑ b, p i b) = Real.cosh (x i) := by
    simp [p, Real.cosh_eq]
    ring
  calc
    _ = ∏ i, Real.cosh (x i) := by
      rw [uniform_avg, sum_div]
      simp_rw [← eq, ← cosh]
      exact (Fintype.prod_sum p).symm
    _ ≤ ∏ i, Real.exp (x i ^ 2 / 2) :=
      Finset.prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) (fun _ _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← Real.exp_sum, ← sum_div]
      have id : (∑ i, x i ^ 2) = ∑ i ∈ I, (z i)^2 := by
        simp [x, ite_pow, Finset.sum_ite_mem]
      rw [id, div_eq_mul_one_div, mul_comm]

/-- Dudley's inequality for the uniform average over all signs. -/
theorem dudleyUniform {ι A : Type*} [DecidableEq ι] [Fintype ι] (I : Finset ι)
    (v : A → ι → ℝ) (zero : ∃ a, ∀ i ∈ I, v a i = 0) (d : ℝ)
    (hd : IsLUB (Set.range fun ab : A × A => Real.sqrt (distSq I v ab.1 ab.2)) d) :
    ENNReal.ofReal ((∑ e : ι → Bool, (⨆ a, |∑ i ∈ I, (if e i then (1 : ℝ) else -1) * v a i|)) /
      Fintype.card (ι → Bool)) ≤ ENNReal.ofReal (64 * Real.sqrt (1/2)) *
        ∫⁻ t in Ioc 0 d, ENNReal.ofReal (Real.sqrt (Real.log (packing I v t))) := by
  rw [← uniform_avg]
  exact dudleySubgaussian (by norm_num : (0 : ℝ) < 1/2) I (uniform ι).w
    (uniform ι).nonneg (uniform ι).mass (uniform_mgf I) v zero d hd

/-! ## Conditional second moment with an envelope -/

private lemma cover_height {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (Real.log (2 * m)) ≤ 2 * (1 + Real.sqrt (Real.log m)) := by
  have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have nn := Real.log_nonneg one
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Real.log_mul (by norm_num) (by linarith : (m : ℝ) ≠ 0)]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_nonneg (Real.log m), Real.sq_sqrt nn]

private def entropyFactor (N : ℝ → ℕ) := 1 + ∫ t in Ioc 0 1, entropyHeight N t

private lemma area_one {N : ℝ → ℕ} (hN : IntegrableOn (entropyHeight N) (Ioc 0 1)) :
    area (fun t => 1 + entropyHeight N t) 0 1 = ENNReal.ofReal (entropyFactor N) := by
  have ic : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
  have ih : IntegrableOn (fun t => 1 + entropyHeight N t) (Ioc 0 1) := ic.add hN
  unfold area entropyFactor
  rw [← ofReal_integral_eq_lintegral_ofReal ih
    (ae_of_all _ fun _ => add_nonneg zero_le_one (Real.sqrt_nonneg _)), integral_add ic hN]
  simp

private lemma conditional [Fintype ι] [DecidableEq ι] [Nonempty A]
    (I : Finset ι) (v : A → ι → ℝ) (E : ι → ℝ) (bound : ∀ a i, i ∈ I → |v a i| ≤ E i)
    {N : ℝ → ℕ} (hN : IntegrableOn (entropyHeight N) (Ioc 0 1))
    (cover : ∀ t ∈ Ioc (0 : ℝ) 1, HasNet (distSq I v) (t^2 * ∑ i ∈ I, (E i)^2) (N t)) :
    (uniform ι).avg (fun e => (supRow I v e)^2) ≤
      2048 * entropyFactor N ^ 2 * ∑ i ∈ I, (E i)^2 := by
  let L := Real.sqrt (∑ i ∈ I, (E i)^2)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have sqL : L^2 = ∑ i ∈ I, (E i)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have rows (a) : ∑ i ∈ I, (v a i)^2 ≤ (L*1)^2 := by
    rw [mul_one, sqL]
    refine sum_le_sum fun i hi => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound a i hi) 2
  have nets : Nets I v L 1 (fun t => 1 + entropyHeight N t) := by
    intro t ht
    obtain ⟨C, hc, cov⟩ := cover t ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨b, hb, _⟩ := cov (Classical.arbitrary A)
    have one : 1 ≤ N t := (Finset.card_pos.mpr ⟨b,hb⟩).trans_le hc
    refine ⟨N t, ⟨C, hc, ?_⟩, cover_height one⟩
    rw [mul_pow, sqL, mul_comm]
    exact cov
  have h := chaining (by norm_num : (0 : ℝ) < 1/2) (uniform_mgf I) hL zero_le_one rows nets
  have nn : 0 ≤ entropyFactor N :=
    add_nonneg zero_le_one (integral_nonneg fun _ => Real.sqrt_nonneg _)
  rw [area_one hN, ← ENNReal.ofReal_mul (by positivity)] at h
  have le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have nnr : 0 ≤ (uniform ι).rms (supRow I v) := Real.sqrt_nonneg _
  rw [← Law.rms_sq]
  refine (pow_le_pow_left₀ nnr le 2).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2), sqL]
  ring

/-! ## Symmetrization of independent two-point coordinates -/

private lemma Law.avg_sum [Fintype Ω] (P : Law Ω) (I : Finset ι) (f : ι → Ω → ℝ) :
    P.avg (fun e => ∑ i ∈ I, f i e) = ∑ i ∈ I, P.avg (f i) := by
  simp only [Law.avg, mul_sum]
  rw [sum_comm]

private lemma Law.interchange {Γ : Type*} [Fintype Ω] [Fintype Γ] (P : Law Ω)
    (Q : Law Γ) (f : Ω → Γ → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  simp only [Law.avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma Law.abs_avg [Fintype Ω] (P : Law Ω) (f : Ω → ℝ) :
    |P.avg f| ≤ P.avg (fun e => |f e|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_of_nonneg (P.nonneg e)]

section Bernoulli

variable [Fintype ι] [DecidableEq ι] {q : ι → ℝ}

private def bern (q : ι → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) : Law (ι → Bool) where
  w := bernProb q
  nonneg B := prod_nonneg fun i _ => by
    split
    · exact (hq i).1
    · exact sub_nonneg.mpr (hq i).2
  mass := by
    unfold bernProb
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b then q i else 1 - q i)]
    simp

private lemma marginal (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (i : ι) (f : Bool → ℝ) :
    (bern q hq).avg (fun B => f (B i)) = (1-q i) * f false + q i * f true := by
  let p (j : ι) (b : Bool) := (if b then q j else 1 - q j) * (if j = i then f b else 1)
  have eq (B : ι → Bool) : ∏ j, p j (B j) = bernProb q B * f (B i) := by
    unfold p bernProb
    rw [prod_mul_distrib, Fintype.prod_ite_eq']
  have local_sum (j : ι) : ∑ b, p j b =
      if j = i then (1-q j) * f false + q j * f true else 1 := by
    by_cases h : j = i <;> simp [p, h, add_comm]
  change (∑ B, bernProb q B * f (B i)) = _
  simp_rw [← eq, ← Fintype.prod_sum p, local_sum, Fintype.prod_ite_eq']

private def mix (e B B' : ι → Bool) (i : ι) := if e i then B i else B' i

/-- Swap the two observations on the coordinates with negative signs.
This permutes the pairs without changing their joint weights. -/
private lemma swap_avg (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (e : ι → Bool)
    (f : (ι → Bool) → (ι → Bool) → ℝ) :
    (bern q hq).avg (fun B => (bern q hq).avg (f B)) =
    (bern q hq).avg (fun B => (bern q hq).avg (fun B' => f (mix e B B') (mix e B' B))) := by
  let T := (ι → Bool) × (ι → Bool)
  let swap (p : T) : T := (mix e p.1 p.2, mix e p.2 p.1)
  have inv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> simp [swap, mix] <;> split <;> rfl
  let perm : Equiv.Perm T := ⟨swap, swap, inv, inv⟩
  have keep (B B' : ι → Bool) :
      bernProb q (mix e B B') * bernProb q (mix e B' B) = bernProb q B * bernProb q B' := by
    unfold bernProb
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases h : e i <;> simp [mix, h, mul_comm]
  let g (p : T) := bernProb q p.1 * bernProb q p.2 * f p.1 p.2
  calc
    _ = ∑ p : T, g p := by
      simp only [T, g, Fintype.sum_prod_type, Law.avg, bern, mul_sum, mul_assoc]
    _ = ∑ p : T, g (perm p) := (Equiv.sum_comp perm g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Law.avg, bern, mul_sum]
      refine sum_congr rfl fun B _ => sum_congr rfl fun B' _ => ?_
      change bernProb q (mix e B B') * bernProb q (mix e B' B) *
        f (mix e B B') (mix e B' B) = _
      rw [keep, mul_assoc]

end Bernoulli

private def observed (Z : A → ι → Bool → ℝ) (B : ι → Bool) (a : A) (i : ι) := Z a i (B i)

private def difference (I : Finset ι) (Z : A → ι → Bool → ℝ) (B B' : ι → Bool) :=
  ⨆ a, |∑ i ∈ I, (Z a i (B i) - Z a i (B' i))|

private def centered (I : Finset ι) (q : ι → ℝ) (Z : A → ι → Bool → ℝ) (B : ι → Bool) :=
  ⨆ a, |∑ i ∈ I, (Z a i (B i) - ((1-q i)*Z a i false + q i*Z a i true))|

private lemma sum_bdd (I : Finset ι) (v : A → ι → ℝ) (E : ι → ℝ)
    (bound : ∀ a i, i ∈ I → |v a i| ≤ E i) :
    BddAbove (Set.range fun a => |∑ i ∈ I, v a i|) := by
  refine ⟨∑ i ∈ I, E i, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (bound a))

/-- Centering is averaging the difference from an independent copy.
Moving that average past the supremum and the square only increases it. -/
private lemma centered_sq [Fintype ι] [DecidableEq ι] [Nonempty A]
    (I : Finset ι) {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (Z : A → ι → Bool → ℝ) (E : ι → Bool → ℝ)
    (bound : ∀ a i b, i ∈ I → |Z a i b| ≤ E i b) (B : ι → Bool) :
    (centered I q Z B)^2 ≤ (bern q hq).avg (fun B' => (difference I Z B B')^2) := by
  let P := bern q hq
  have le : centered I q Z B ≤ P.avg (difference I Z B) := by
    refine ciSup_le fun a => ?_
    let f (i : ι) (B' : ι → Bool) := Z a i (B i) - Z a i (B' i)
    have mean (i) : P.avg (f i) = Z a i (B i) - ((1-q i)*Z a i false + q i*Z a i true) := by
      have sub (c : ℝ) (g : (ι → Bool) → ℝ) :
          P.avg (fun x => c - g x) = c - P.avg g := by
        simp only [Law.avg, mul_sub, sum_sub_distrib, ← sum_mul, P.mass, one_mul]
      exact (sub _ (fun B' => Z a i (B' i))).trans (congrArg (Z a i (B i) - ·)
        (marginal hq i (Z a i)))
    simp_rw [← mean, ← P.avg_sum I f]
    refine (P.abs_avg _).trans (P.mono fun B' => ?_)
    have bdd := sum_bdd I (fun a i => Z a i (B i) - Z a i (B' i))
      (fun i => E i (B i) + E i (B' i)) fun a i hi =>
        (abs_sub _ _).trans (add_le_add (bound a i _ hi) (bound a i _ hi))
    exact le_ciSup bdd a
  rw [← Law.rms_sq]
  exact pow_le_pow_left₀ (show 0 ≤ centered I q Z B from
    Real.iSup_nonneg fun _ => abs_nonneg _) (le.trans (P.mean_le _)) 2

private lemma swapped_sq [Nonempty A] (I : Finset ι) (Z : A → ι → Bool → ℝ)
    (E : ι → Bool → ℝ) (bound : ∀ a i b, i ∈ I → |Z a i b| ≤ E i b)
    (e B B' : ι → Bool) :
    (difference I Z (mix e B B') (mix e B' B))^2 ≤
      2 * (supRow I (observed Z B) e)^2 + 2 * (supRow I (observed Z B') e)^2 := by
  have dom (D : ι → Bool) (a : A) : |signRow I e (observed Z D a)| ≤ supRow I (observed Z D) e := by
    have bdd := sum_bdd I (fun a i => (if e i then (1 : ℝ) else -1) * Z a i (D i))
      (fun i => E i (D i)) fun a i hi => by
        rw [abs_mul]
        split <;> simpa only [abs_neg, abs_one, one_mul] using bound a i (D i) hi
    exact le_ciSup bdd a
  have le : difference I Z (mix e B B') (mix e B' B) ≤
      supRow I (observed Z B) e + supRow I (observed Z B') e := by
    refine ciSup_le fun a => ?_
    have eq : (∑ i ∈ I, (Z a i (mix e B B' i) - Z a i (mix e B' B i))) =
        signRow I e (observed Z B a) - signRow I e (observed Z B' a) := by
      rw [signRow, signRow, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases h : e i <;> simp [h, mix, observed]
      ring
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add (dom B a) (dom B' a))
  have nn : 0 ≤ difference I Z (mix e B B') (mix e B' B) :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  refine (pow_le_pow_left₀ nn le 2).trans ?_
  nlinarith [sq_nonneg (supRow I (observed Z B) e - supRow I (observed Z B') e)]

private lemma symmetrize [Fintype ι] [DecidableEq ι] [Nonempty A]
    (I : Finset ι) {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (Z : A → ι → Bool → ℝ) (E : ι → Bool → ℝ)
    (bound : ∀ a i b, i ∈ I → |Z a i b| ≤ E i b) :
    (bern q hq).avg (fun B => (centered I q Z B)^2) ≤
      4 * (bern q hq).avg (fun B => (uniform ι).avg (fun e => (supRow I (observed Z B) e)^2)) := by
  let P := bern q hq
  let F (B B' : ι → Bool) := (difference I Z B B')^2
  let R (B e : ι → Bool) := (supRow I (observed Z B) e)^2
  have fixed (e : ι → Bool) :
      P.avg (fun B => P.avg (F B)) ≤ 4 * P.avg (fun B => R B e) := by
    refine (swap_avg hq e F).le.trans ?_
    calc
      _ ≤ P.avg (fun B => P.avg (fun B' => 2 * R B e + 2 * R B' e)) :=
        P.mono fun B => P.mono fun B' => swapped_sq I Z E bound e B B'
      _ = _ := by
        simp only [P.add, P.const, P.scale]
        ring
  calc
    _ ≤ P.avg (fun B => P.avg (F B)) := P.mono (centered_sq I hq Z E bound)
    _ = (uniform ι).avg (fun _ => P.avg (fun B => P.avg (F B))) := ((uniform ι).const _).symm
    _ ≤ (uniform ι).avg (fun e => 4 * P.avg (fun B => R B e)) := (uniform ι).mono fixed
    _ = _ := by rw [Law.scale, ← P.interchange (uniform ι) R]

/-- Pollard (7.10) at p = 2 for independent two-point coordinates. The
conditional second moment costs 2048 times the squared entropy factor and
symmetrization costs a factor of four. -/
theorem pollard710 {ι A : Type*} [Fintype ι] [DecidableEq ι] (N : ℝ → ℕ)
    (I : Finset ι) (q : ι → ℝ) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (Z : A → ι → Bool → ℝ) (E : ι → Bool → ℝ) (bound : ∀ a i b, i ∈ I → |Z a i b| ≤ E i b)
    (hN : IntegrableOn (entropyHeight N) (Ioc 0 1))
    (cover : ∀ (B : ι → Bool) (α : ι → ℝ), (∀ i ∈ I, 0 ≤ α i) → ∀ t ∈ Ioc (0 : ℝ) 1,
      HasNet (fun a g => ∑ i ∈ I, α i * (Z a i (B i) - Z g i (B i))^2)
        (t^2 * ∑ i ∈ I, α i * (E i (B i))^2) (N t)) :
    (∑ B : ι → Bool, bernProb q B *
      (⨆ a, |∑ i ∈ I, (Z a i (B i) - ((1-q i)*Z a i false + q i*Z a i true))|)^2) ≤
    8192 * (1 + ∫ t in Ioc 0 1, Real.sqrt (Real.log (N t)))^2 *
      ∑ i ∈ I, ((1-q i)*(E i false)^2 + q i*(E i true)^2) := by
  rcases isEmpty_or_nonempty A with empty | inhabited
  · simp only [Real.iSup_of_isEmpty, zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr (hq i).2) (sq_nonneg _))
        (mul_nonneg (hq i).1 (sq_nonneg _)))
  let P := bern q hq
  let V (B : ι → Bool) := ∑ i ∈ I, (E i (B i))^2
  have row (B : ι → Bool) : (uniform ι).avg (fun e => (supRow I (observed Z B) e)^2) ≤
      2048 * entropyFactor N ^ 2 * V B := by
    apply conditional I (observed Z B) (fun i => E i (B i)) (fun a i hi => bound a i (B i) hi) hN
    intro t ht
    have h := cover B (fun _ => 1) (fun _ _ => zero_le_one) t ht
    simp only [one_mul] at h
    exact h
  have mean : P.avg V = ∑ i ∈ I, ((1-q i)*(E i false)^2 + q i*(E i true)^2) := by
    rw [show V = (fun B => ∑ i ∈ I, (E i (B i))^2) from rfl,
      P.avg_sum I (fun i B => (E i (B i))^2)]
    exact sum_congr rfl fun i _ => marginal hq i (fun b => (E i b)^2)
  refine (symmetrize I hq Z E bound).trans ?_
  refine (mul_le_mul_of_nonneg_left (P.mono row) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [P.scale, mean]
  unfold entropyFactor entropyHeight
  exact le_of_eq (by ring)

end FiniteDudley
