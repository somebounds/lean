module

public import Mathlib

/-!
# Partial coloring by the packing integral

Mendelson (2011), Theorem 3.5. We use the entropy method on the sign cube.
For each increment we put geometric weights on the bins of its signed sum.
The negative log weights add, and their mean controls the size of a common
fiber. At successive positive radii the minimum net sizes more than quadruple.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Real
open scoped ENNReal

namespace MendelsonPartialColoring

variable {ι A Ω : Type*}

def distSq (I : Finset ι) (v : A → ι → ℝ) (a b : A) :=
  ∑ i ∈ I, (v a i - v b i)^2

def packSizes (I : Finset ι) (v : A → ι → ℝ) (t : ℝ) : Set ℕ :=
  {k | ∃ S : Finset A, S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → t^2 < distSq I v a b}

def packing (I : Finset ι) (v : A → ι → ℝ) (t : ℝ) : ℕ := sSup (packSizes I v t)

def mendelsonDensity (k D : ℝ) : ℝ :=
  if k ≤ D then Real.sqrt (Real.log (Real.exp 1 * D/k))
  else Real.exp (1 - Real.sqrt (k/D))

/-! ## A common fiber for several quantizations -/

/-- For any weights on a subset of the cube, one fiber retains at least
the weight discounted by the code lengths c. This form composes by addition. -/
private def Budget [Fintype Ω] (P : Ω → Ω → Prop) (b : ℝ) : Prop :=
  ∃ c : Ω → ℝ, (∑ x, c x) ≤ Fintype.card Ω * b ∧
    ∀ (T : Finset Ω) (w : Ω → ℝ), (∀ x, 0 ≤ w x) →
      ∃ S ⊆ T, (∀ x ∈ S, ∀ y ∈ S, P x y) ∧
        (∑ x ∈ T, exp (-c x) * w x) ≤ ∑ x ∈ S, w x

section Codes

variable [Fintype Ω] {P Q R : Ω → Ω → Prop} {b d f : ℝ}

private lemma free (hp : ∀ x y, P x y) (hb : 0 ≤ b) : Budget P b := by
  refine ⟨fun _ => 0, by simpa using mul_nonneg (Nat.cast_nonneg (Fintype.card Ω)) hb,
    fun T w _ => ⟨T, Subset.rfl, fun x _ y _ => hp x y, ?_⟩⟩
  simp

private lemma Budget.weaken (h : Budget P b) (hp : ∀ x y, P x y → Q x y)
    (le : b ≤ d) : Budget Q d := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc.trans (mul_le_mul_of_nonneg_left le (by positivity)), fun T w hw => ?_⟩
  obtain ⟨S, hs, p, e⟩ := h T w hw
  exact ⟨S, hs, fun x hx y hy => hp x y (p x hx y hy), e⟩

private lemma Budget.combine (h : Budget P b) (g : Budget Q d)
    (hp : ∀ x y, P x y → Q x y → R x y) (le : b + d ≤ f) : Budget R f := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨a, ha, g⟩ := g
  refine ⟨fun x => c x + a x, ?_, fun T w hw => ?_⟩
  · rw [sum_add_distrib]
    exact (add_le_add hc ha).trans (by rw [← mul_add]; gcongr)
  obtain ⟨U, hu, p, e⟩ := h T (fun x => exp (-a x) * w x)
    (fun x => mul_nonneg (exp_pos _).le (hw x))
  obtain ⟨S, hs, q, e'⟩ := g U w hw
  refine ⟨S, hs.trans hu, fun x hx y hy => hp x y (p x (hs hx) y (hs hy)) (q x hx y hy), ?_⟩
  simpa only [neg_add, exp_add, mul_assoc] using e.trans e'

private lemma together (T : Finset A) (p : A → Ω → Ω → Prop)
    (h : ∀ a ∈ T, Budget (p a) b) : Budget (fun x y => ∀ a ∈ T, p a x y) (T.card * b) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact free (by simp) (by simp)
  | @insert a T ha ih =>
    refine (h a (mem_insert_self ..)).combine (ih fun i hi => h i (mem_insert_of_mem hi))
      (fun x y pa pt => ?_) ?_
    · simpa only [forall_mem_insert] using And.intro pa pt
    · rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)

private lemma Budget.fiber (h : Budget P b) :
    ∃ S : Finset Ω, (∀ x ∈ S, ∀ y ∈ S, P x y) ∧
      Fintype.card Ω * exp (-b) ≤ (S.card : ℝ) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨S, _, hp, he⟩ := h univ (fun _ => 1) (by simp)
  refine ⟨S, hp, ?_⟩
  simp only [mul_one, sum_const, nsmul_eq_mul] at he
  calc
    _ ≤ (∑ x, (b - c x + 1)) * exp (-b) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      linarith
    _ ≤ ∑ x, exp (-c x) := by
      rw [sum_mul]
      refine sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_right (add_one_le_exp (b - c x)) (exp_pos (-b)).le).trans ?_
      rw [← exp_add, show b - c x + -b = -c x by ring]
    _ ≤ _ := he

private def overhead (s : ℝ) := log ((1 - exp (-s))⁻¹)

private lemma geometric (n : Ω → ℕ) {s : ℝ} (hs : 0 < s)
    (h : (∑ x, s * (n x : ℝ)) ≤ Fintype.card Ω * d) :
    Budget (fun x y => n x = n y) (overhead s + d) := by
  classical
  let q := exp (-s)
  have hq : 0 < 1 - q := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  refine ⟨fun x => overhead s + s * n x, ?_, fun T w hw => ?_⟩
  · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add]
    exact add_le_add le_rfl h
  let N := T.sup n + 1
  let U (j : ℕ) := T.filter fun x => n x = j
  let W (j : ℕ) := ∑ x ∈ U j, w x
  have mem (x) (hx : x ∈ T) : n x ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hx))
  obtain ⟨i, _, hi⟩ := exists_max_image (range N) W ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨U i, filter_subset .., fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm, ?_⟩
  have eq (j : ℕ) : exp (-(overhead s + s * j)) = (1 - q) * q^j := by
    rw [neg_add, exp_add, exp_neg, overhead, exp_log (inv_pos.mpr hq), inv_inv,
      mul_comm s, ← mul_neg, exp_nat_mul]
  rw [← sum_fiberwise_of_maps_to mem]
  calc
    _ = ∑ j ∈ range N, (1 - q) * q^j * W j := by
      refine sum_congr rfl fun j _ => ?_
      unfold W U
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by rw [eq, (mem_filter.mp hx).2]
    _ ≤ ∑ j ∈ range N, (1 - q) * q^j * W i := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) ?_
      exact mul_nonneg hq.le (pow_nonneg (exp_pos _).le _)
    _ ≤ W i := by
      rw [← sum_mul, ← mul_sum, mul_neg_geom_sum]
      exact mul_le_of_le_one_left (sum_nonneg fun x _ => hw x)
        (sub_le_self _ (pow_nonneg (exp_pos _).le _))

end Codes

/-! ## The mean cost of a one-sided bin -/

section Bins

variable [Fintype Ω]

private def Subg (X : Ω → ℝ) : Prop :=
  ∀ t : ℝ, (∑ x, exp (t * X x)) ≤ Fintype.card Ω * exp (t^2/2)

private def bin (L t : ℝ) : ℕ := ⌊t/L⌋₊

private lemma bin_budget {X : Ω → ℝ} (mg : Subg X) (L : ℝ) {s : ℝ} (hs : 0 < s) :
    Budget (fun x y => bin L (X x) = bin L (X y))
      (overhead s + exp ((s/L)^2 / 2 - s/2)) := by
  refine geometric (fun x => bin L (X x)) hs ?_
  have est (x) : s * bin L (X x) ≤ exp (s/L * X x) * exp (-(s/2)) := by
    rw [← exp_add]
    by_cases hn : bin L (X x) = 0
    · rw [hn, Nat.cast_zero, mul_zero]
      exact (exp_pos _).le
    have hx : 0 ≤ X x / L := le_of_not_gt fun h => hn (Nat.floor_of_nonpos h.le)
    have low : (1 : ℝ) ≤ bin L (X x) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have high : (bin L (X x) : ℝ) ≤ X x/L := Nat.floor_le hx
    let u : ℝ := s * bin L (X x)
    have hu : s ≤ u := le_mul_of_one_le_right hs.le low
    have hu' : u ≤ s/L * X x := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left high hs.le
    calc
      u ≤ (u/4 + 1)^2 := by nlinarith [sq_nonneg (u/4 - 1)]
      _ ≤ exp (u/4)^2 := pow_le_pow_left₀ (by linarith) (add_one_le_exp _) 2
      _ ≤ _ := by rw [sq, ← exp_add, exp_le_exp]; linarith
  calc
    _ ≤ ∑ x, exp (s/L * X x) * exp (-(s/2)) := sum_le_sum fun x _ => est x
    _ ≤ _ := by
      rw [← sum_mul, sub_eq_add_neg, exp_add ((s/L)^2 / 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mg _) (exp_pos _).le

private lemma overhead_eq {s : ℝ} (hs : 0 < s) :
    overhead s = log (1 + 1/(exp s - 1)) := by
  have h : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  rw [overhead, exp_neg]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  field_simp
  ring

/-- In a narrow bin the cost grows at most linearly in the negative log width. -/
private lemma narrow {X : Ω → ℝ} (mg : Subg X) {u : ℝ} (hu : 2 ≤ u) :
    Budget (fun x y => bin (exp (-u)) (X x) = bin (exp (-u)) (X y)) (4*u) := by
  have pos := exp_pos (-u)
  refine (bin_budget mg (exp (-u)) pos).weaken (fun _ _ h => h) ?_
  have lo : exp (-u) ≤ exp (exp (-u)) - 1 := by linarith [add_one_le_exp (exp (-u))]
  have high : overhead (exp (-u)) ≤ 1 + u := by
    rw [overhead_eq pos, ← log_exp (1 + u)]
    refine log_le_log (by have := pos.trans_le lo; positivity) ?_
    rw [exp_add]
    have h : 1 / (exp (exp (-u)) - 1) ≤ exp u := by
      refine (one_div_le_one_div_of_le pos lo).trans ?_
      rw [one_div, ← exp_neg, neg_neg]
    nlinarith [exp_one_gt_two, add_one_le_exp u, exp_pos u]
  rw [div_self pos.ne']
  have h : exp ((1 : ℝ)^2/2 - exp (-u)/2) ≤ exp 1 := exp_le_exp.mpr (by linarith)
  linarith [exp_one_lt_d9]

/-- At width 8√(1 + log D/m), the cost is at most a constant times (m/D)². -/
private lemma wide {X : Ω → ℝ} (mg : Subg X) {m D : ℝ} (hm : 0 < m) (hd : m ≤ D) :
    Budget (fun x y => bin (8 * √(1 + log (D/m))) (X x) =
      bin (8 * √(1 + log (D/m))) (X y)) (3 * (m/D)^2) := by
  let u := 1 + log (D/m)
  have hu : 1 ≤ u := le_add_of_nonneg_right (log_nonneg ((one_le_div hm).mpr hd))
  have hu0 : 0 < u := by linarith
  have hd0 := hm.trans_le hd
  have hs : 0 < 16*u := by positivity
  have hl : 0 < 8*√u := by positivity
  refine (bin_budget mg (8*√u) hs).weaken (fun _ _ h => h) ?_
  have decay (t : ℝ) (ht : t ≤ -(log (D/m) + log (D/m))) : exp t ≤ (m/D)^2 := by
    refine (exp_le_exp.mpr ht).trans ?_
    rw [exp_neg, exp_add, exp_log (by positivity), mul_inv, inv_div, sq]
  have e : exp (-(16*u)) ≤ (m/D)^2 := decay _ (by unfold u at *; linarith)
  have a : overhead (16*u) ≤ 2 * exp (-(16*u)) := by
    have h : 2 < exp (16*u) := by linarith [add_one_le_exp (16*u)]
    rw [overhead_eq hs]
    have h' : 0 < exp (16*u) - 1 := by linarith
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [exp_neg]
    field_simp
    linarith
  have t : 16*u / (8*√u) = 2*√u := by
    apply (div_eq_iff hl.ne').mpr
    nlinarith [sq_sqrt hu0.le]
  have z : exp ((16*u / (8*√u))^2 / 2 - 16*u/2) ≤ (m/D)^2 := by
    rw [t, mul_pow, sq_sqrt hu0.le]
    exact decay _ (by unfold u at *; linarith)
  linarith

end Bins

/-! ## Width and total cost along a chain of nets -/

/-- We divide the dimension by 4096² so that the total mean cost is ≤ k/32. -/
private def cutoff (k : ℝ) := k / 16777216

private def width (k D : ℝ) :=
  if D < cutoff k then exp (-√(k/D)) else 8 * √(1 + log (D / cutoff k))

private def charge (m D : ℝ) :=
  if D < m then √(m/D) else (m/D)^2

/-- Remaining allowance when at least D centers are needed. -/
private def reserve (m D : ℝ) :=
  if D < m then 4*m - √(m*D) else 2*m^2/D

private lemma reserve_bounds {m D : ℝ} (hm : 0 < m) (hd : 0 < D) :
    0 ≤ reserve m D ∧ reserve m D ≤ 4*m := by
  unfold reserve
  split_ifs with h
  · have h' : √(m*D) ≤ m := sqrt_le_iff.mpr ⟨hm.le, by nlinarith⟩
    constructor <;> linarith [sqrt_nonneg (m*D)]
  · exact ⟨by positivity, (div_le_iff₀ hd).mpr (by nlinarith)⟩

private lemma spend {m D E : ℝ} (hm : 0 < m) (hd : 0 < D) (h : 4*D ≤ E) :
    D * charge m D + reserve m E ≤ reserve m D := by
  have he : 0 < E := by linarith
  have large (t : ℝ) (ht : m ≤ t) : 2*m^2/t ≤ 2*m :=
    (div_le_iff₀ (hm.trans_le ht)).mpr (by nlinarith)
  unfold charge reserve
  by_cases hD : D < m
  · rw [ite_eq_left hD, ite_eq_left hD]
    have eq : D * √(m/D) = √(m*D) := by
      rw [sqrt_div hm.le, sqrt_mul hm.le, mul_div_assoc', div_eq_iff (by positivity)]
      rw [mul_assoc, mul_self_sqrt hd.le, mul_comm]
    rw [eq]
    split_ifs with hE
    · have hh : √(4*(m*D)) ≤ √(m*E) := sqrt_le_sqrt (by nlinarith)
      rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num] at hh
      linarith
    · have hh : √(m*D) ≤ m := sqrt_le_iff.mpr ⟨hm.le, by nlinarith⟩
      linarith [large E (le_of_not_gt hE)]
  · rw [ite_eq_right hD, ite_eq_right hD, ite_eq_right (show ¬E < m by linarith)]
    have h' : 2*m^2/E ≤ m^2/D := by
      rw [div_le_div_iff₀ he hd]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg m)]
    have eq : D * (m/D)^2 = m^2/D := by field_simp
    rw [eq, mul_div_assoc 2 (m^2) D]
    linarith

private lemma width_pos {k D : ℝ} (hk : 0 < k) : 0 < width k D := by
  have hm : 0 < cutoff k := by unfold cutoff; positivity
  unfold width
  split_ifs with h
  · exact exp_pos _
  · have := log_nonneg ((one_le_div hm).mpr (le_of_not_gt h))
    positivity

private lemma width_cost [Fintype Ω] {X : Ω → ℝ} (mg : Subg X)
    {k D : ℝ} (hk : 0 < k) (hd : 0 < D) :
    Budget (fun x y => bin (width k D) (X x) = bin (width k D) (X y))
      (16384 * charge (cutoff k) D) := by
  have hm : 0 < cutoff k := by unfold cutoff; positivity
  unfold width charge
  split_ifs with h
  · have h' : 2 ≤ √(k/D) := by
      have t : 4 ≤ k/D := (le_div_iff₀ hd).mpr (by unfold cutoff at h; linarith)
      simpa only [show √(4 : ℝ) = 2 by norm_num] using sqrt_le_sqrt t
    refine (narrow mg h').weaken (fun _ _ e => e) ?_
    have eq : k/D = 4096^2 * (cutoff k/D) := by unfold cutoff; ring
    rw [eq, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4096^2), sqrt_sq (by norm_num)]
    exact le_of_eq (by ring)
  · refine (wide mg hm (le_of_not_gt h)).weaken (fun _ _ e => e) ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private lemma density_large {k N : ℝ} (hk : 0 < k) (h : k ≤ N) :
    mendelsonDensity k N = √(1 + log (N/k)) ∧ 1 ≤ mendelsonDensity k N := by
  have hl := log_nonneg ((one_le_div hk).mpr h)
  have hn := hk.trans_le h
  rw [mendelsonDensity, ite_eq_left h, mul_div_assoc, log_mul (exp_pos _).ne'
    (div_pos hn hk).ne', log_exp]
  exact ⟨rfl, by simpa using sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + log (N/k) by linarith)⟩

private lemma density_lower {k D N : ℝ} (hk : 0 < k) (hd : 0 < D) (h : D ≤ N) :
    exp (-√(k/D)) ≤ mendelsonDensity k N := by
  by_cases hn : k ≤ N
  · exact (exp_le_one_iff.mpr (by simp)).trans (density_large hk hn).2
  rw [mendelsonDensity, ite_eq_right hn, exp_le_exp]
  linarith [sqrt_le_sqrt (div_le_div_of_nonneg_left hk.le hd h)]

private lemma exp_big : 8 * (4097 : ℝ) ≤ exp 4096 := by
  rw [show (4096 : ℝ) = 2048 + 2048 by norm_num, exp_add]
  nlinarith [add_one_le_exp (2048 : ℝ)]

private lemma width_le {k D N : ℝ} (hk : 0 < k) (hd : 0 < D) (h : D ≤ N) :
    width k D ≤ exp 8192 * mendelsonDensity k N := by
  have lower := density_lower hk hd h
  have hm : 0 < cutoff k := by unfold cutoff; positivity
  have hn := hd.trans_le h
  unfold width
  split_ifs with small
  · exact lower.trans (le_mul_of_one_le_left ((exp_pos _).le.trans lower)
      (one_le_exp_iff.mpr (by norm_num)))
  have log_le : log (D/cutoff k) ≤ log (N/k) + 16777216 := by
    calc
      _ ≤ log (N/cutoff k) := log_le_log (by positivity) (by gcongr)
      _ = log (N/k) + log 16777216 := by
        rw [← log_mul (by positivity) (by norm_num)]
        unfold cutoff
        congr 1
        ring
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16777216)]
  by_cases big : k ≤ N
  · obtain ⟨eq, _⟩ := density_large hk big
    have hl := log_nonneg ((one_le_div hk).mpr big)
    have le : √(1 + log (D/cutoff k)) ≤ 4097 * √(1 + log (N/k)) := by
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (by linarith)]
      linarith
    rw [eq]
    refine (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (exp_big.trans (exp_le_exp.mpr (by norm_num))) (sqrt_nonneg _)
  · have hl : log (N/k) ≤ 0 := log_nonpos (by positivity) ((div_le_one hk).mpr (lt_of_not_ge big).le)
    have le : √(1 + log (D/cutoff k)) ≤ 4097 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have z : √(k/D) ≤ 4096 := by
      apply sqrt_le_iff.mpr
      refine ⟨by norm_num, (div_le_iff₀ hd).mpr ?_⟩
      unfold cutoff at small
      linarith
    refine (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 8)).trans (exp_big.trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (exp_pos 8192).le)
    rw [← exp_add, exp_le_exp]
    linarith

/-! ## Signed sums on the cube indexed by I -/

section Cube

variable [DecidableEq ι] (I : Finset ι)

private abbrev Cube (I : Finset ι) := ↥I → Bool

private def extendSign (x : Cube I) (i : ι) : Bool :=
  if h : i ∈ I then x ⟨i, h⟩ else false

private def sign (x : Cube I) (i : ι) : ℝ := if extendSign I x i then 1 else -1

private def row (x : Cube I) (v : ι → ℝ) := ∑ i ∈ I, sign I x i * v i

private def half (x y : Cube I) (v : ι → ℝ) := (row I x v - row I y v) / 2

private lemma row_mgf (z : ι → ℝ) (t : ℝ) :
    (∑ x : Cube I, exp (t * row I x z)) ≤
      Fintype.card (Cube I) * exp (t^2 * (∑ i ∈ I, (z i)^2) / 2) := by
  let p (i : ↥I) (b : Bool) := exp (t * ((if b then (1 : ℝ) else -1) * z i))
  have eq (x : Cube I) : exp (t * row I x z) = ∏ i, p i (x i) := by
    rw [row, ← I.sum_attach, mul_sum, exp_sum]
    exact prod_congr rfl fun i _ => by simp [sign, extendSign, i.property, p]
  have cosh (i : ↥I) : (∑ b, p i b) = 2 * Real.cosh (t * z i) := by
    simp [p, Real.cosh_eq]
    ring
  calc
    _ = ∏ i : ↥I, 2 * Real.cosh (t * z i) := by
      simp_rw [eq, ← cosh]
      exact (Fintype.prod_sum p).symm
    _ ≤ ∏ i : ↥I, 2 * exp ((t * z i)^2/2) := by
      refine prod_le_prod₀ (fun i _ => mul_nonneg (by norm_num) (cosh_pos _).le) ?_
      exact fun i _ => mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by norm_num)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, ← sum_div]
      simp only [mul_pow, ← mul_sum, Cube, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [← I.sum_attach]
      rfl

private lemma row_subg (z : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hz : (∑ i ∈ I, (z i)^2) ≤ r^2) : Subg (fun x => row I x z / r) := by
  intro t
  simp_rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  refine (row_mgf I z (t/r)).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have he : (t/r)^2 * r^2 = t^2 := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (t/r))]

private lemma same_bins {x y L : ℝ} (hl : 0 < L)
    (hp : bin L x = bin L y) (hn : bin L (-x) = bin L (-y)) :
    |x - y| ≤ 2 * L := by
  have pos (t : ℝ) (ht : 0 ≤ t) : |t - (bin L t : ℝ) * L| ≤ L := by
    have lo := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg ht hl.le))
    have hi := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (t/L))
    rw [bin, abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith
  have err (t : ℝ) : |t - ((bin L t : ℝ) - bin L (-t)) * L| ≤ L := by
    rcases le_total 0 t with ht | ht
    · have z : bin L (-t) = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ht) hl.le)
      rw [z, Nat.cast_zero, sub_zero]
      exact pos t ht
    · have z : bin L t = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hl.le)
      rw [z, Nat.cast_zero, zero_sub, neg_mul, ← abs_neg,
        show -(t - -((bin L (-t) : ℝ) * L)) = -t - bin L (-t) * L by ring]
      exact pos (-t) (neg_nonneg.mpr ht)
  have e := err x
  rw [hp, hn] at e
  refine (abs_sub_le x (((bin L y : ℝ) - bin L (-y)) * L) y).trans ?_
  rw [abs_sub_comm _ y, two_mul]
  exact add_le_add e (err y)

private lemma link (z : ι → ℝ) {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hd : 0 < D)
    (hz : (∑ i ∈ I, (z i)^2) ≤ r^2) :
    Budget (fun x y => |half I x y z| ≤ width k D * r)
      (32768 * charge (cutoff k) D) := by
  have mg := row_subg I z hr hz
  have neg : Subg (fun x => -(row I x z / r)) := by
    intro t
    simpa only [neg_mul, mul_neg, neg_sq] using mg (-t)
  refine (width_cost mg hk hd).combine (width_cost neg hk hd) (fun x y hp hn => ?_) (by linarith)
  have h := same_bins (width_pos hk) hp hn
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr] at h
  rw [half, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private def agree (x y : Cube I) := I.filter fun i => extendSign I x i = extendSign I y i

private def Balanced (x y : Cube I) : Prop :=
  I.card ≤ 4 * (agree I x y).card ∧ 4 * (agree I x y).card ≤ 3 * I.card

private lemma half_eq (x y : Cube I) (v : ι → ℝ) :
    half I x y v = ∑ i ∈ I \ agree I x y, sign I x i * v i := by
  have hs : agree I x y ⊆ I := filter_subset ..
  rw [half, row, row, ← sum_sub_distrib, sum_div,
    ← sum_sdiff hs (f := fun i => (sign I x i * v i - sign I y i * v i)/2)]
  have zero : (∑ i ∈ agree I x y, (sign I x i * v i - sign I y i * v i)/2) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [sign, (mem_filter.mp hi).2]
  rw [zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hi
  have ne : extendSign I x i ≠ extendSign I y i := fun h => hn (mem_filter.mpr ⟨hm, h⟩)
  unfold sign
  cases hx : extendSign I x i <;> cases hy : extendSign I y i <;>
    simp [hx, hy] at ne ⊢
  ring

private lemma corr (x y : Cube I) :
    row I y (sign I x) = 2 * (agree I x y).card - I.card := by
  have eq (i) : sign I y i * sign I x i =
      2 * (if extendSign I x i = extendSign I y i then (1 : ℝ) else 0) - 1 := by
    unfold sign
    cases extendSign I x i <;> cases extendSign I y i <;> norm_num
  simp only [row, eq, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one, agree]

/-- A common fiber of relative size at least exp(-k/32) contains
two sign vectors whose correlation is between -k/2 and k/2. -/
private lemma pair {P : Cube I → Cube I → Prop} (hk : 16 ≤ I.card)
    (h : Budget P (I.card / 32)) : ∃ x y, Balanced I x y ∧ P x y := by
  classical
  obtain ⟨S, hS, size⟩ := h.fiber
  let k : ℝ := I.card
  let M : ℝ := Fintype.card (Cube I)
  have hM : 0 < M := by unfold M; positivity
  have hk' : 16 ≤ k := by unfold k; exact_mod_cast hk
  obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by
    have pos : 0 < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hM (exp_pos _)) size
    exact_mod_cast pos)
  let X (y) := row I y (sign I x)
  have mg (t : ℝ) : (∑ y, exp (t * X y)) ≤ M * exp (t^2 * k / 2) := by
    have eq : ∑ i ∈ I, (sign I x i)^2 = k := by
      simp [sign, ite_pow, k]
    simpa only [eq] using row_mgf I (sign I x) t
  by_contra! bad
  let Y (y) := exp ((1/2) * X y) + exp ((-(1/2)) * X y)
  have point (y) (hy : y ∈ S) : exp (k/4) ≤ Y y := by
    have ne : ¬Balanced I x y := fun b => bad x y b (hS x hx y hy)
    have eq : X y = 2 * (agree I x y).card - k := corr I x y
    unfold Balanced at ne
    rw [not_and_or] at ne
    unfold Y
    rcases ne with lo | hi
    · have t : 4 * ((agree I x y).card : ℝ) < k := by unfold k; exact_mod_cast lt_of_not_ge lo
      exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
    · have t : 3*k < 4 * ((agree I x y).card : ℝ) := by unfold k; exact_mod_cast lt_of_not_ge hi
      exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le
  have upper : M * exp (-(k/32) + k/4) ≤ M * (2 * exp (k/8)) := by
    calc
      _ = M * exp (-(k/32)) * exp (k/4) := by rw [exp_add, mul_assoc]
      _ ≤ S.card * exp (k/4) := mul_le_mul_of_nonneg_right size (exp_pos _).le
      _ = ∑ _y ∈ S, exp (k/4) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S, Y y := sum_le_sum point
      _ ≤ ∑ y, Y y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        add_nonneg (exp_pos _).le (exp_pos _).le)
      _ ≤ _ := by
        unfold Y
        rw [sum_add_distrib]
        have mp := mg (1/2)
        have mn := mg (-(1/2))
        rw [show (1/2 : ℝ)^2 * k / 2 = k/8 by ring] at mp
        rw [show (-(1/2) : ℝ)^2 * k / 2 = k/8 by ring] at mn
        linarith
  have strict : 2 * exp (k/8) < exp (-(k/32) + k/4) := by
    refine (mul_lt_mul_of_pos_right exp_one_gt_two (exp_pos (k/8))).trans_le ?_
    rw [← exp_add, exp_le_exp]
    linarith
  exact (mul_lt_mul_of_pos_left strict hM).not_ge upper

end Cube

/-! ## Finite nets and the packing numbers of the whole class -/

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

section Nets

variable (I : Finset ι) (v : A → ι → ℝ) (B : Finset A)

private def Covers (r : ℝ) (T : Finset A) : Prop :=
  T ⊆ B ∧ ∀ a ∈ B, ∃ b ∈ T, distSq I v a b ≤ r^2

private def need (r : ℝ) : ℕ :=
  sInf {n | ∃ T : Finset A, Covers I v B r T ∧ T.card = n}

private lemma optimal (r : ℝ) :
    ∃ T : Finset A, Covers I v B r T ∧ T.card = need I v B r := by
  let S : Set ℕ := {n | ∃ T : Finset A, Covers I v B r T ∧ T.card = n}
  change sInf S ∈ S
  apply Nat.sInf_mem
  refine ⟨B.card, B, ⟨Subset.rfl, fun a ha => ⟨a, ha, ?_⟩⟩, rfl⟩
  simpa [distSq] using sq_nonneg r

private lemma need_bounds (hB : B.Nonempty) (r : ℝ) :
    0 < need I v B r ∧ need I v B r ≤ B.card := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨T, ⟨sub, cov⟩, e⟩ := optimal I v B r
  obtain ⟨b, hb, _⟩ := cov a ha
  rw [← e]
  exact ⟨card_pos.mpr ⟨b, hb⟩, card_le_card sub⟩

private lemma need_le_pack (a₀ : A) {d t r : ℝ}
    (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) d)
    (ht : 0 < t) (hr : t ≤ r) : need I v B r ≤ packing I v t := by
  classical
  let sep (S : Finset A) := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → t^2 < distSq I v a b
  let F := B.powerset.filter sep
  have empty : (∅ : Finset A) ∈ F := by simp [F, sep]
  obtain ⟨T, hT, mx⟩ := exists_max_image F Finset.card ⟨∅, empty⟩
  obtain ⟨sub, sp⟩ := mem_filter.mp hT
  refine le_trans (b := T.card) ?_ (le_csSup (pack_bounded I v a₀ hd ht) ⟨T, rfl, sp⟩)
  refine Nat.sInf_le ⟨T, ⟨mem_powerset.mp sub, ?_⟩, rfl⟩
  intro a ha
  by_contra! bad
  have out : a ∉ T := by
    intro h
    have z := bad a h
    simp [distSq, not_lt.mpr (sq_nonneg r)] at z
  have far (b) (hb : b ∈ T) := (pow_le_pow_left₀ ht.le hr 2).trans_lt (bad b hb)
  have ins : insert a T ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (mem_powerset.mp sub)), ?_⟩
    unfold sep
    simp only [Finset.mem_insert]
    rintro x (rfl | hx) y (rfl | hy) ne
    · exact (ne rfl).elim
    · exact far _ hy
    · rw [distSq_comm]; exact far _ hx
    · exact sp x hx y hy ne
  have h := mx _ ins
  rw [card_insert_of_notMem out] at h
  exact Nat.not_succ_le_self _ h

/-- Spend at most four times the minimum net size at radius r/2.
Choose the smallest radius that buys. At half the new radius the next net
must cost more, unless the current net already represents every row exactly. -/
private lemma refine_radius {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r/2 ∧ need I v B s ≤ 4 * need I v B (r/2) ∧
      (0 < s → 4 * need I v B (r/2) < need I v B (s/2)) := by
  classical
  let F := insert (0 : ℝ) ((B ×ˢ B).image fun ab => √(distSq I v ab.1 ab.2))
  have round (t : ℝ) (ht : 0 ≤ t) : ∃ u ∈ F, 0 ≤ u ∧ u ≤ t ∧ need I v B u ≤ need I v B t := by
    let G := F.filter (· ≤ t)
    have zero : 0 ∈ G := mem_filter.mpr ⟨mem_insert_self .., ht⟩
    obtain ⟨u, hu, mx⟩ := exists_max_image G id ⟨0, zero⟩
    have hu0 : 0 ≤ u := mx 0 zero
    refine ⟨u, (mem_filter.mp hu).1, hu0, (mem_filter.mp hu).2, ?_⟩
    obtain ⟨T, ⟨sub, cov⟩, e⟩ := optimal I v B t
    refine Nat.sInf_le ⟨T, ⟨sub, fun a ha => ?_⟩, e⟩
    obtain ⟨b, hb, near⟩ := cov a ha
    refine ⟨b, hb, (sqrt_le_iff.mp (show √(distSq I v a b) ≤ u from mx _ ?_)).2⟩
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr
      ⟨(a,b), mem_product.mpr ⟨ha, sub hb⟩, rfl⟩), sqrt_le_iff.mpr ⟨ht, near⟩⟩
  let cap := 4 * need I v B (r/2)
  let H := F.filter fun s => 0 ≤ s ∧ need I v B s ≤ cap
  obtain ⟨t, ht, tp, tr, tc⟩ := round (r/2) (by linarith)
  have mem : t ∈ H := mem_filter.mpr ⟨ht, tp, by unfold cap; omega⟩
  obtain ⟨s, hs, mn⟩ := exists_min_image H id ⟨t, mem⟩
  obtain ⟨_, hs0, le⟩ := mem_filter.mp hs
  refine ⟨s, hs0, le_trans (mn t mem) tr, le, fun pos => ?_⟩
  by_contra! low
  obtain ⟨u, hu, up, us, uc⟩ := round (s/2) (by linarith)
  have su : s ≤ u := mn u (mem_filter.mpr ⟨hu, up, uc.trans low⟩)
  linarith

end Nets

/-! ## Charging each increment to a disjoint interval -/

/-- An explicit universal constant for the partial coloring theorem. -/
def C : ℝ := 4 * exp 8192

theorem C_pos : 0 < C := by unfold C; positivity

section Chain

variable (I : Finset ι) (v : A → ι → ℝ) (B : Finset A)

private def area (l u : ℝ) :=
  ENNReal.ofReal C * ∫⁻ t in Set.Ioc l u,
    ENNReal.ofReal (mendelsonDensity I.card (packing I v t))

private lemma level {r d s : ℝ} (hr : 0 < r) (rd : r ≤ d) (hs0 : 0 ≤ s) (hs : s ≤ r/2)
    (a₀ : A) (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) d)
    (hk : 0 < (I.card : ℝ)) (hb : B.Nonempty) :
    ENNReal.ofReal (width I.card (need I v B (r/2)) * r) + area I v (r/2) d ≤
      area I v (s/2) d := by
  let D : ℝ := need I v B (r/2)
  have hD : 0 < D := by unfold D; exact_mod_cast (need_bounds I v B hb (r/2)).1
  let w := width I.card D
  have hw : 0 < w := width_pos hk
  have lower : ENNReal.ofReal ((w / exp 8192) * (r/2 - s/2)) ≤
      ∫⁻ t in Set.Ioc (s/2) (r/2), ENNReal.ofReal (mendelsonDensity I.card (packing I v t)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ w / exp 8192), ← Real.volume_Ioc,
      ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have le : D ≤ packing I v t := by unfold D; exact_mod_cast need_le_pack I v B a₀ hd ht0 ht.2
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (exp_pos _)).mpr
      (by rw [mul_comm]; exact width_le hk hD le))
  have cost : ENNReal.ofReal (w * r) ≤ area I v (s/2) (r/2) := by
    calc
      _ ≤ ENNReal.ofReal (C * ((w / exp 8192) * (r/2 - s/2))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [C, ← mul_assoc, mul_assoc 4, mul_div_cancel₀ _ (exp_pos _).ne']
        nlinarith
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul C_pos.le]
        exact mul_le_mul_of_nonneg_left lower (by positivity)
  have split : area I v (s/2) d = area I v (s/2) (r/2) + area I v (r/2) d := by
    unfold area
    rw [← Set.Ioc_union_Ioc_eq_Ioc (show s/2 ≤ r/2 by linarith) (show r/2 ≤ d by linarith),
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), mul_add]
  rw [split]
  exact add_le_add cost le_rfl

variable [DecidableEq ι]

private def Approx (d r : ℝ) (z : A → A) (x y : Cube I) : Prop :=
  ∀ a ∈ B, ENNReal.ofReal |half I x y (v (z a))| ≤ area I v (r/2) d

private lemma step {r d s b : ℝ} (a₀ : A)
    (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) d)
    (hk : 0 < (I.card : ℝ)) (hb : B.Nonempty) (hr : 0 < r) (rd : r ≤ d)
    (hs0 : 0 ≤ s) (hs : s ≤ r/2) (hsize : need I v B s ≤ 4 * need I v B (r/2))
    (z : A → A) (near : ∀ a ∈ B, distSq I v a (z a) ≤ r^2)
    (code : Budget (Approx I v B d r z) b) :
    ∃ z' : A → A, (∀ a ∈ B, distSq I v a (z' a) ≤ s^2) ∧
      Budget (Approx I v B d s z')
        (b + 131072 * (need I v B (r/2) : ℝ) * charge (cutoff I.card) (need I v B (r/2))) := by
  classical
  let D : ℝ := need I v B (r/2)
  have hD : 0 < D := by unfold D; exact_mod_cast (need_bounds I v B hb (r/2)).1
  obtain ⟨T, ⟨sub, cover⟩, card⟩ := optimal I v B s
  have centers (a : A) : ∃ c, a ∈ B → c ∈ T ∧ distSq I v a c ≤ s^2 := by
    by_cases ha : a ∈ B
    · obtain ⟨c, hc, hc'⟩ := cover a ha
      exact ⟨c, fun _ => ⟨hc, hc'⟩⟩
    · exact ⟨a, fun h => (ha h).elim⟩
  choose z' hz using centers
  let u (a : A) (i : ι) := v a i - v (z a) i
  let p (a : A) (x y : Cube I) := |half I x y (u a)| ≤ width I.card D * r
  have links : Budget (fun x y => ∀ a ∈ T, p a x y)
      (T.card * (32768 * charge (cutoff I.card) D)) :=
    together T p fun a ha => link I (u a) hr hk hD (near a (sub ha))
  refine ⟨z', fun a ha => (hz a ha).2, code.combine links ?_ ?_⟩
  · intro x y old inc a ha
    have mem := (hz a ha).1
    have eq : half I x y (v (z' a)) =
        half I x y (u (z' a)) + half I x y (v (z (z' a))) := by
      simp only [half, row, u, mul_sub, sum_sub_distrib]
      ring
    rw [eq]
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact (add_le_add (ENNReal.ofReal_le_ofReal (inc _ mem)) (old _ (sub mem))).trans
      (level I v B hr rd hs0 hs a₀ hd hk hb)
  · have hcard : (T.card : ℝ) ≤ 4 * D := by rw [card]; unfold D; exact_mod_cast hsize
    have c : 0 ≤ charge (cutoff I.card) D := by unfold charge; split <;> positivity
    change b + _ ≤ b + 131072 * D * charge (cutoff I.card) D
    linarith [mul_le_mul_of_nonneg_right hcard c]

private lemma exact_row {a b : A} (h : distSq I v a b ≤ 0) (x y : Cube I) :
    half I x y (v a) = half I x y (v b) := by
  have eq (i) (hi : i ∈ I) : v a i = v b i := by
    have le := single_le_sum (s := I) (f := fun j => (v a j - v b j)^2)
      (fun j _ => sq_nonneg _) hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (le.trans h) (sq_nonneg _)))
  have same (e : Cube I) : row I e (v a) = row I e (v b) :=
    sum_congr rfl fun i hi => by rw [eq i hi]
  rw [half, half, same x, same y]

/-- Each refinement either reaches radius zero or increases the number of
centers needed. The latter can happen fewer than |B| times. -/
private lemma chain (a₀ : A) {d : ℝ}
    (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) d)
    (hk : 0 < (I.card : ℝ)) (hb : B.Nonempty)
    (r : ℝ) (hr : 0 ≤ r) (rd : r ≤ d) (z : A → A)
    (near : ∀ a ∈ B, distSq I v a (z a) ≤ r^2)
    (b : ℝ) (code : Budget (Approx I v B d r z) b)
    (le : b ≤ I.card/32)
    (left : 0 < r → b + 131072 * reserve (cutoff I.card) (need I v B (r/2)) ≤ I.card/32)
    (n : ℕ) (fuel : 0 < r → B.card - need I v B (r/2) < n) :
    Budget (fun x y => ∀ a ∈ B, ENNReal.ofReal |half I x y (v a)| ≤ area I v 0 d)
      (I.card / 32) := by
  induction n using Nat.strong_induction_on generalizing r z b with
  | ind n ih =>
    rcases hr.eq_or_lt with e | pos
    · subst r
      refine code.weaken (fun x y p a ha => ?_) le
      rw [exact_row I v (a := a) (b := z a) (by simpa using near a ha) x y]
      simpa using p a ha
    obtain ⟨s, hs, sr, size, jump⟩ := refine_radius I v B pos
    obtain ⟨z', near', next⟩ := step I v B a₀ hd hk hb pos rd hs sr size z near code
    have hm : 0 < cutoff I.card := by unfold cutoff; positivity
    have hD : 0 < (need I v B (r/2) : ℝ) := by exact_mod_cast (need_bounds I v B hb _).1
    have paid (E : ℝ) (hE : 4 * (need I v B (r/2) : ℝ) ≤ E) :
        b + 131072 * (need I v B (r/2) : ℝ) * charge (cutoff I.card) (need I v B (r/2)) +
          131072 * reserve (cutoff I.card) E ≤ I.card/32 := by
      linarith only [spend hm hD hE, left pos]
    have hn := fuel pos
    refine ih (n-1) (by omega) s hs (by linarith) z' near' _ next ?_ ?_ ?_
    · have hE : 0 < 4 * (need I v B (r/2) : ℝ) := by positivity
      linarith only [paid _ le_rfl, (reserve_bounds hm hE).1]
    · intro sp
      exact paid _ (by exact_mod_cast (jump sp).le)
    · intro sp
      have j := jump sp
      have upper := (need_bounds I v B hb (s/2)).2
      omega

private lemma finite_rows (a₀ : A) (hzero : ∀ i ∈ I, v a₀ i = 0)
    {d : ℝ} (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) d)
    (hk : 16 ≤ I.card) (hb : B.Nonempty) :
    ∃ x y, Balanced I x y ∧ ∀ a ∈ B, ENNReal.ofReal |half I x y (v a)| ≤ area I v 0 d := by
  have hp : 0 < (I.card : ℝ) := by exact_mod_cast (show 0 < I.card by omega)
  have hd0 : 0 ≤ d := (sqrt_nonneg _).trans (hd.1 (Set.mem_range_self (a₀, a₀)))
  apply pair I hk
  refine chain I v B a₀ hd hp hb d hd0 le_rfl (fun _ => a₀) ?_ 0 ?_ (by positivity)
    ?_ (B.card+1) (fun _ => by omega)
  · intro a _
    exact (sqrt_le_iff.mp (hd.1 (Set.mem_range_self (a, a₀)))).2
  · refine free (fun x y a _ => ?_) le_rfl
    have zero (e : Cube I) : row I e (v a₀) = 0 :=
      sum_eq_zero fun i hi => by rw [hzero i hi, mul_zero]
    simp [half, zero]
  · intro _
    have hm : 0 < cutoff I.card := by unfold cutoff; positivity
    have hD : 0 < (need I v B (d/2) : ℝ) := by exact_mod_cast (need_bounds I v B hb _).1
    have t := (reserve_bounds hm hD).2
    unfold cutoff at *
    linarith only [t]

/-- If all pairs failed, one witness per balanced pair would already
give a finite counterexample. -/
private lemma all_rows (a₀ : A) (hzero : ∀ i ∈ I, v a₀ i = 0)
    {d : ℝ} (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) d)
    (hk : 16 ≤ I.card) :
    ∃ x y, Balanced I x y ∧ ∀ a, ENNReal.ofReal |half I x y (v a)| ≤ area I v 0 d := by
  classical
  by_contra! bad
  have witness (p : Cube I × Cube I) :
      ∃ a, Balanced I p.1 p.2 → area I v 0 d < ENNReal.ofReal |half I p.1 p.2 (v a)| := by
    by_cases h : Balanced I p.1 p.2
    · obtain ⟨a, ha⟩ := bad p.1 p.2 h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨a₀, fun b => (h b).elim⟩
  choose a ha using witness
  obtain ⟨x, y, bal, good⟩ := finite_rows I v (univ.image a) a₀ hzero hd hk
    (univ_nonempty.image a)
  exact (ha (x,y) bal).not_ge (good _ (mem_image_of_mem a (mem_univ (x,y))))

end Chain

/-! ## The partial coloring -/

private lemma small (I : Finset ι) (v : A → ι → ℝ) (hk : 2 ≤ I.card)
    (low : I.card < 16) (a₀ : A) (hz : ∀ i ∈ I, v a₀ i = 0)
    {d : ℝ} (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) d)
    (J : Finset ι) (hJ : J ⊆ I) (a : A) :
    ENNReal.ofReal |∑ i ∈ J, v a i| ≤ area I v 0 d := by
  classical
  have bound : √(distSq I v a a₀) ≤ d := hd.1 (Set.mem_range_self (a, a₀))
  obtain ⟨hd0, sq⟩ := sqrt_le_iff.mp bound
  have coord (i) (hi : i ∈ J) : |v a i| ≤ d := by
    have e : (v a i - v a₀ i)^2 ≤ d^2 :=
      (single_le_sum (f := fun j => (v a j - v a₀ j)^2) (fun j _ => sq_nonneg _) (hJ hi)).trans sq
    rw [hz i (hJ hi), sub_zero] at e
    simpa only [Real.sqrt_sq_eq_abs] using (sqrt_le_iff.mpr ⟨hd0, e⟩)
  have hJ' : (J.card : ℝ) ≤ 16 := by exact_mod_cast (card_le_card hJ).trans low.le
  have raw : |∑ i ∈ J, v a i| ≤ 16*d := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum coord).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hJ' hd0
  have hk' : 0 < (I.card : ℝ) := by exact_mod_cast (show 0 < I.card by omega)
  have cost : ENNReal.ofReal (exp (-4) * d) ≤
      ∫⁻ t in Set.Ioc 0 d, ENNReal.ofReal (mendelsonDensity I.card (packing I v t)) := by
    have vol : ENNReal.ofReal d = volume (Set.Ioc 0 d) := by rw [Real.volume_Ioc, sub_zero]
    rw [ENNReal.ofReal_mul (exp_pos _).le, vol, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
    have one : 1 ≤ packing I v t := le_csSup (pack_bounded I v a₀ hd ht.1)
      ⟨{a₀}, by simp, by simp⟩
    refine le_trans ?_ (density_lower hk' (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast one))
    have h : √(I.card / (1 : ℝ)) ≤ 4 := by
      refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      norm_num
      exact_mod_cast low.le
    exact exp_le_exp.mpr (by linarith)
  have large : 16 ≤ C * exp (-4) := by
    rw [C, mul_assoc, ← exp_add]
    linarith [add_one_le_exp (8192 + -4 : ℝ)]
  have le := raw.trans (mul_le_mul_of_nonneg_right large hd0)
  rw [mul_assoc] at le
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [ENNReal.ofReal_mul C_pos.le]
  exact mul_le_mul_of_nonneg_left cost (by positivity)

/-- Mendelson (2011), Theorem 3.5, with zero coordinates R. The rows
may repeat and the index type need not be finite. -/
theorem mendelson35 {ι A : Type*} [DecidableEq ι] (I : Finset ι) (v : A → ι → ℝ)
    (hk : 2 ≤ I.card) (zero : ∃ a, ∀ i ∈ I, v a i = 0)
    (diam : ℝ) (hd : IsLUB (Set.range fun ab : A × A => √(distSq I v ab.1 ab.2)) diam) :
    ∃ R ⊆ I, I.card ≤ 4*R.card ∧ 4*R.card ≤ 3*I.card ∧ ∃ e : ι → Bool,
      ∀ a, ENNReal.ofReal |∑ i ∈ I \ R, (if e i then (1 : ℝ) else -1)*v a i| ≤
        ENNReal.ofReal C * ∫⁻ t in Set.Ioc 0 diam,
          ENNReal.ofReal (mendelsonDensity I.card (packing I v t)) := by
  obtain ⟨a₀, hz⟩ := zero
  rcases lt_or_ge I.card 16 with low | high
  · obtain ⟨R, hR, size⟩ := exists_subset_card_eq (show I.card / 2 ≤ I.card by omega)
    refine ⟨R, hR, by omega, by omega, fun _ => true, fun a => ?_⟩
    simpa only [ite_true, one_mul, area] using small I v hk low a₀ hz hd (I \ R) sdiff_subset a
  obtain ⟨x, y, bal, good⟩ := all_rows I v a₀ hz hd high
  refine ⟨agree I x y, filter_subset .., bal.1, bal.2, extendSign I x, fun a => ?_⟩
  have e := good a
  rw [half_eq] at e
  exact e

end MendelsonPartialColoring

