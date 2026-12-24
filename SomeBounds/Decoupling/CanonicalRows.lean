module

public import SomeBounds.Decoupling.Rows
public import SomeBounds.Decoupling.Supremum

/-!
# Canonical kernels on independent rows

Color the entries by a fixed sign pattern. Keep one color per row and
resample the other entries. After averaging the new data, centering kills
every tuple with a resampled entry. This compares the signed and unsigned
sums in both directions. Average the signs to pass to squared kernels.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Rows.Canonical
open SomeBounds.Decoupling.FiniteOrder

variable {J I K E X : Type*} {p : ℝ}

def spin (b : Bool) : ℝ := if b then 1 else -1

def colors (d : J → K → I) (e : J × I → Bool) (k : K) (j : J) := e (j,d j k)

variable [Fintype J]

def sign (b : J → Bool) := ∏ j, spin (b j)

lemma sign_abs (b : J → Bool) : |sign b| = 1 := by
  have h (a : Bool) : |spin a| = 1 := by cases a <;> norm_num [spin]
  simp [sign,Finset.abs_prod,h]

lemma sign_sq (b : J → Bool) : sign b * sign b = 1 := by
  rw [← sq, ← sq_abs, sign_abs, one_pow]

def signed (d : J → K → I) (e : J × I → Bool) (H : K → X → ℝ) (k : K) (x : X) :=
  sign (colors d e k) * H k x

lemma sign_twice (d : J → K → I) (e : J × I → Bool) (H : K → X → ℝ) :
    signed d e (signed d e H) = H := by
  funext k x
  rw [signed,signed,← mul_assoc,sign_sq,one_mul]

def paint (e : J × I → Bool) (b : J → Bool) (x y : J → I → E) (j : J) (i : I) :=
  if e (j,i) = b j then x j i else y j i

variable [Fintype I] [MeasurableSpace E] {ν : J → I → Measure E}
  [∀ j i, IsProbabilityMeasure (ν j i)] {d : J → K → I} {H : K → (J → I → E) → ℝ}

lemma paint_law (e : J × I → Bool) (b : J → Bool) :
    MeasurePreserving (fun z : (J → I → E) × (J → I → E) => paint e b z.1 z.2)
      ((law ν).prod (law ν)) (law ν) := by
  let P := fun j => Measure.pi (ν j)
  have he (j : J) : MeasurePreserving
      (fun z : (I → E) × (I → E) => fun i => if e (j,i) = b j then z.1 i else z.2 i)
      ((P j).prod (P j)) (P j) := by
    have hh (i : I) : MeasurePreserving (fun w : E × E => if e (j,i) = b j then w.1 else w.2)
        ((ν j i).prod (ν j i)) (ν j i) := by
      by_cases hi : e (j,i) = b j
      · simp only [ite_eq_left hi]
        exact measurePreserving_fst
      · simp only [ite_eq_right hi]
        exact measurePreserving_snd
    exact (measurePreserving_pi _ _ hh).comp
      (measurePreserving_arrowProdEquivProdArrow E E I (ν j) (ν j)).symm
  exact (measurePreserving_pi _ _ he).comp
    (measurePreserving_arrowProdEquivProdArrow (I → E) (I → E) J P P).symm

structure Centered (ν : J → I → Measure E) (d : J → K → I) (p : ℝ)
    (H : K → (J → I → E) → ℝ) : Prop where
  meas : ∀ k, Measurable (H k)
  lp : ∀ k, MemLp (H k) (ENNReal.ofReal p) (law ν)
  uses : ∀ k x y, (∀ j, x j (d j k) = y j (d j k)) → H k x = H k y
  zero : ∀ k j, avg ν {j} H k =ᵐ[law ν] fun _ => 0

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma Centered.signs (h : Centered ν d p H) (e : J × I → Bool) :
    Centered ν d p (signed d e H) := by
  refine ⟨fun k => measurable_const.mul (h.meas k),fun k => (h.lp k).const_mul _,
    fun k x y he => congrArg (sign (colors d e k) * ·) (h.uses _ _ _ he),?_⟩
  intro k j
  filter_upwards [h.zero k j] with x hx
  unfold avg marginal at *
  simp only [signed,integral_const_mul,hx,mul_zero]

lemma Centered.drop (h : Centered ν d p H) (hp : 1 ≤ p) (k : K)
    {T : Finset J} (ht : T.Nonempty) :
    avg ν T H k =ᵐ[law ν] fun _ => 0 := by
  obtain ⟨j,hj⟩ := ht
  have hh := marginal_twice T {j} ((h.lp k).integrable (ENNReal.one_le_ofReal.mpr hp))
  rw [union_singleton,insert_eq_of_mem hj] at hh
  refine hh.symm.trans ?_
  have he := (draw_law (P := fun j => Measure.pi (ν j)) T).quasiMeasurePreserving.ae (h.zero k j)
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact (integral_congr_ae hx).trans (integral_zero _ _)

lemma Centered.mask (h : Centered ν d p H) (hp : 1 ≤ p) (k : K)
    (e : J × I → Bool) (b : J → Bool) :
    (fun x => ∫ y, H k (paint e b x y) ∂law ν) =ᵐ[law ν]
      fun x => if colors d e k = b then H k x else 0 := by
  by_cases hb : colors d e k = b
  · have he (j) : e (j,d j k) = b j := congrFun hb j
    have heq (x y) : H k (paint e b x y) = H k x := h.uses _ _ _ fun j => by simp [paint,he]
    simp only [ite_eq_left hb,heq,integral_const,probReal_univ,one_smul]
    exact Filter.EventuallyEq.rfl
  · let T := univ.filter (fun j => e (j,d j k) ≠ b j)
    have ht : T.Nonempty := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
      exact ⟨j,mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    have heq (x y) : H k (paint e b x y) = H k (draw T x y) := by
      refine h.uses _ _ _ fun j => ?_
      by_cases hj : e (j,d j k) = b j <;> simp [T,draw,paint,hj]
    simp only [ite_eq_right hb,heq]
    exact h.drop hp k ht

def resample (ν : J → I → Measure E) (e : J × I → Bool) (b : J → Bool)
    (f : (J → I → E) → ℝ) (x : J → I → E) :=
  ∫ y, f (paint e b x y) ∂law ν

lemma Centered.rebuild (h : Centered ν d p H) (hp : 1 ≤ p) (a : Finset K) (e : J × I → Bool) :
    row a (signed d e H) =ᵐ[law ν]
      fun x => ∑ b, sign b * resample ν e b (row a H) x := by
  have hi (k : K) (b) := ((paint_law e b).integrable_comp_of_integrable
    ((h.lp k).integrable (ENNReal.one_le_ofReal.mpr hp))).prod_right_ae
  filter_upwards [ae_all_iff.mpr fun k : a => ae_all_iff.mpr fun b => hi k b,
    ae_all_iff.mpr fun k : a => ae_all_iff.mpr fun b => h.mask hp k e b] with x hx hg
  have he (b) : resample ν e b (row a H) x = ∑ k ∈ a, if colors d e k = b then H k x else 0 := by
    refine (integral_finsetSum a (f := fun k y => H k (paint e b x y))
      (fun k hk => hx ⟨k,hk⟩ b)).trans ?_
    exact sum_congr rfl fun k hk => hg ⟨k,hk⟩ b
  simp only [he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by simp [signed]

section
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}

lemma abs_power (hp : 1 ≤ p) (hf : Integrable f μ) (hi : Integrable (fun x => |f x|^p) μ) :
    |∫ x, f x ∂μ|^p ≤ ∫ x, |f x|^p ∂μ := by
  have hp0 := zero_le_one.trans hp
  have hj := (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp0).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall fun x => abs_nonneg (f x)) hf.abs hi
  exact (Real.rpow_le_rpow (abs_nonneg _) (norm_integral_le_integral_norm f) hp0).trans hj

lemma sum_power (hp : 1 ≤ p) (Z : (J → Bool) → ℝ) :
    |∑ b, sign b * Z b|^p ≤ ((2:ℝ)^(Fintype.card J))^p * 𝔼 b, |Z b|^p := by
  have h : |∑ b, sign b * Z b| ≤ ∑ b, |Z b| := by
    simpa only [abs_mul,sign_abs,one_mul] using abs_sum_le_sum_abs (fun b => sign b * Z b) univ
  have hh := Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hp)
  have hc : (Fintype.card (J → Bool):ℝ) = 2^(Fintype.card J) := by simp
  rw [← Fintype.card_mul_expect (fun b => |Z b|), hc,Real.mul_rpow (by positivity)
    (expect_nonneg fun b _ => abs_nonneg (Z b))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (convex_power hp (fun b => |Z b|) (fun _ => abs_nonneg _)) (by positivity))

omit [IsProbabilityMeasure μ] in
lemma expectation [Fintype K] {G : K → X → ℝ} (hi : ∀ k, Integrable (G k) μ) :
    (∫ x, 𝔼 k, G k x ∂μ) = 𝔼 k, ∫ x, G k x ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div,integral_finsetSum _ (fun k _ => hi k)]

omit [IsProbabilityMeasure μ] in
lemma expectation_int [Fintype K] {G : K → X → ℝ} (hi : ∀ k, Integrable (G k) μ) :
    Integrable (fun x => 𝔼 k, G k x) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum univ (fun k _ => hi k)).div_const _

end

def energy (ν : J → I → Measure E) (p : ℝ) (f : (J → I → E) → ℝ) :=
  ∫ x, |f x|^p ∂law ν

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma Centered.row_lp (h : Centered ν d p H) (a : Finset K) :
    MemLp (row a H) (ENNReal.ofReal p) (law ν) :=
  memLp_finsetSum _ fun k _ => h.lp k

lemma Centered.power_int (h : Centered ν d p H) (hp : 1 ≤ p) (a : Finset K) :
    Integrable (fun x => |row a H x|^p) (law ν) := by
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (zero_le_one.trans hp)] using
    (h.row_lp a).integrable_norm_rpow'

lemma Centered.change_signs (h : Centered ν d p H) (hp : 1 ≤ p) (a : Finset K)
    (e : J × I → Bool) :
    energy ν p (row a (signed d e H)) ≤ ((2:ℝ)^(Fintype.card J))^p * energy ν p (row a H) := by
  let U := row a H
  let V := row a (signed d e H)
  let Z := fun b x y => U (paint e b x y)
  let A := fun b x => ∫ y, |Z b x y|^p ∂law ν
  have hi := (h.row_lp a).integrable (ENNReal.one_le_ofReal.mpr hp)
  have h1 (b) := (paint_law e b).integrable_comp_of_integrable hi
  have h2 (b) := (paint_law e b).integrable_comp_of_integrable (h.power_int hp a)
  have ha (b) : Integrable (A b) (law ν) := (h2 b).integral_prod_left
  have he (b) : (∫ x, A b x ∂law ν) = energy ν p U := by
    have hm := paint_law (ν := ν) e b
    refine (integral_prod _ (h2 b)).symm.trans ?_
    simp only [Function.comp_def]
    have heq := integral_map (μ := (law ν).prod (law ν)) (f := fun x => |row a H x|^p)
      hm.measurable.aemeasurable (hm.map_eq.symm ▸ (h.power_int hp a).1)
    rw [hm.map_eq] at heq
    exact heq.symm
  have hle : (∫ x, |V x|^p ∂law ν) ≤
      ∫ x, ((2:ℝ)^(Fintype.card J))^p * (𝔼 b, A b x) ∂law ν := by
    refine integral_mono_ae ((h.signs e).power_int hp a) ((expectation_int ha).const_mul _) ?_
    filter_upwards [h.rebuild hp a e,ae_all_iff.mpr (fun b => (h1 b).prod_right_ae),
      ae_all_iff.mpr (fun b => (h2 b).prod_right_ae)] with x hx hmx hpx
    unfold V
    rw [hx]
    refine (sum_power hp (fun b => resample ν e b U x)).trans ?_
    exact mul_le_mul_of_nonneg_left (expect_le_expect fun b _ =>
      abs_power hp (hmx b) (hpx b)) (by positivity)
  rw [integral_const_mul,expectation ha] at hle
  simp only [he,Fintype.expect_const] at hle
  exact hle

-- Match the choice of equality on a general sign index in FiniteOrder.
local instance (priority := high) pairEquality (A B : Type*) : DecidableEq (A × B) :=
  Classical.decEq _

section Signs

def toggle (r : J × I) : Equiv.Perm (J × I → Bool) where
  toFun e u := if u = r then !(e u) else e u
  invFun e u := if u = r then !(e u) else e u
  left_inv e := by funext u; by_cases h : u = r <;> simp [h]
  right_inv e := by funext u; by_cases h : u = r <;> simp [h]

omit [Fintype I] in
lemma change (d : J → K → I) (k : K) (j : J) (e : J × I → Bool) :
    sign (colors d (toggle (j,d j k) e) k) = - sign (colors d e k) := by
  unfold sign
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun l => spin (colors d e k l)) (mem_univ j)]
  have he : (∏ l ∈ univ.erase j, spin (colors d (toggle (j,d j k) e) k l)) =
      ∏ l ∈ univ.erase j, spin (colors d e k l) := by
    apply prod_congr rfl
    exact fun l hl => by simp [colors,toggle,(mem_erase.mp hl).1]
  rw [he]
  cases h : e (j,d j k) <;> simp [colors,toggle,spin,h]

omit [Fintype I] [Fintype J] in
lemma unchanged (d : J → K → I) (k l : K) (j : J) (hne : d j k ≠ d j l) (e : J × I → Bool) :
    colors d (toggle (j,d j k) e) l = colors d e l := by
  funext r
  by_cases h : r = j <;> simp [colors,toggle,h,Ne.symm hne]

lemma orthogonal (d : J → K → I) (k l : K) (j : J) (hne : d j k ≠ d j l) :
    (𝔼 e, sign (colors d e k) * sign (colors d e l)) = 0 := by
  let f := fun e => sign (colors d e k) * sign (colors d e l)
  have he : (𝔼 e, f e) = 𝔼 e, - f e := by
    symm
    refine Fintype.expect_equiv (toggle (j,d j k)) (fun e => -f e) f (fun e => ?_)
    simp only [f,change,unchanged d k l j hne,neg_mul]
  rw [expect_neg_distrib] at he
  change (𝔼 e, f e) = 0
  linarith

def poly (d : J → K → I) (a : Finset K) (V : K → ℝ) (e : J × I → Bool) :=
  ∑ k ∈ a, sign (colors d e k) * V k

omit [Fintype I] in
lemma degree (d : J → K → I) (a : Finset K) (V : K → ℝ) :
    OrderLE (Fintype.card J) (poly d a V) := by
  refine OrderLE.sum a (fun k e => sign (colors d e k) * V k) ?_
  intro k _
  let w := fun j => (j, d j k)
  refine .term _ (univ.image w) (card_image_le.trans (by simp)) ?_
  intro e u h
  have he : colors d e k = colors d u k :=
    funext fun j => h _ (mem_image_of_mem w (mem_univ j))
  rw [he]

lemma square_poly (d : J → K → I) (a : Finset K) (V : K → ℝ)
    (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l) :
    second (poly d a V) = ∑ k ∈ a, V k ^ 2 := by
  have he (e : J × I → Bool) : poly d a V e ^ 2 = ∑ k ∈ a, ∑ l ∈ a,
      V k * V l * (sign (colors d e k) * sign (colors d e l)) := by
    rw [poly,sq,sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  unfold second
  simp only [he,expect_sum_comm,← mul_expect]
  apply sum_congr rfl
  intro k hk
  rw [sum_eq_single_of_mem k hk]
  · simp only [sign_sq,Fintype.expect_const,mul_one,sq]
  · intro l hl hne
    obtain ⟨j,hj⟩ := hd k hk l hl (Ne.symm hne)
    rw [orthogonal d k l j hj,mul_zero]

lemma half_power (x p : ℝ) : (x^2)^(p/2) = |x|^p := by
  rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg x)]
  norm_num
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma sign_moments (hp : 2 ≤ p) (d : J → K → I) (a : Finset K) (V : K → ℝ)
    (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l) :
    (∑ k ∈ a, V k ^ 2)^(p/2) ≤ (𝔼 e, |poly d a V e|^p) ∧
    (𝔼 e, |poly d a V e|^p) ≤
      ((p-1)^(Fintype.card J))^(p/2) * (∑ k ∈ a, V k ^ 2)^(p/2) := by
  have hq : 1 ≤ p/2 := by linarith
  have hq0 := zero_lt_one.trans_le hq
  have h0 : 0 ≤ p-1 := by linarith
  let f := poly d a V
  have he : second f = ∑ k ∈ a, V k ^ 2 := square_poly d a V hd
  rw [← he]
  constructor
  · have h := convex_power hq (fun e => f e ^ 2) (fun _ => sq_nonneg _)
    simp only [half_power] at h
    exact h
  · have h := bonami_squared hp f (degree d a V)
    rw [squareMean_eq] at h
    have hn : 0 ≤ 𝔼 e, |f e|^p := expect_nonneg fun e _ => by positivity
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h hq0.le
    rwa [Real.rpow_inv_rpow hn hq0.ne',Real.mul_rpow (by positivity) (second_nn f)] at hh

end Signs

def squares (H : K → X → ℝ) (k : K) (x : X) := H k x ^ 2

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma Centered.squares (h : Centered ν d p H) (hp : 2 ≤ p) :
    Rows.Array ν d (p/2) (Canonical.squares H) := by
  refine ⟨fun _ _ => sq_nonneg _,fun k => (h.meas k).pow_const (2:ℕ),?_,
    fun k x y he => congrArg (fun z : ℝ => z^2) (h.uses k x y he)⟩
  intro k
  have hq0 : 0 < p/2 := by linarith
  have hp0 : 0 < p := by linarith
  refine (integrable_norm_rpow_iff ((h.meas k).pow_const (2:ℕ)).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp ?_
  have hi := (h.lp k).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  simpa only [Real.norm_of_nonneg (sq_nonneg _),ENNReal.toReal_ofReal hq0.le,half_power,
    ENNReal.toReal_ofReal hp0.le,Real.norm_eq_abs] using hi

def squareCost (ν : J → I → Measure E) (p : ℝ) (a : Finset K) (H : K → (J → I → E) → ℝ) :=
  ∫ x, row a (squares H) x ^ (p/2) ∂law ν

/-- Integrate the sign comparison in both directions. The square function
enters with exponent p/2. Distinct tuples ensure distinct sign monomials. -/
theorem Centered.power (h : Centered ν d p H) (hp : 2 ≤ p) (a : Finset K)
    (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l) :
    squareCost ν p a H ≤ ((2:ℝ)^(Fintype.card J))^p * energy ν p (row a H) ∧
    energy ν p (row a H) ≤ ((2:ℝ)^(Fintype.card J))^p *
      (((p-1)^(Fintype.card J))^(p/2) * squareCost ν p a H) := by
  have hp1 : 1 ≤ p := by linarith
  have hs := h.squares hp
  have hS := int_power (row_nn hs.nn a) (show 0 ≤ p/2 by linarith) (hs.row_lp a)
  let V := fun e => row a (signed d e H)
  let B := ((2:ℝ)^(Fintype.card J))^p
  let C := ((p-1)^(Fintype.card J))^(p/2)
  have hB : 0 ≤ B := by unfold B; positivity
  have hV (e) : Integrable (fun x => |V e x|^p) (law ν) := (h.signs e).power_int hp1 a
  have hle : squareCost ν p a H ≤ 𝔼 e, energy ν p (V e) := by
    unfold energy
    rw [← expectation hV]
    exact integral_mono hS (expectation_int hV) fun x =>
      (sign_moments hp d a (fun k => H k x) hd).1
  have hge : (𝔼 e, energy ν p (V e)) ≤ C * squareCost ν p a H := by
    unfold energy squareCost
    rw [← expectation hV, ← integral_const_mul]
    exact integral_mono (expectation_int hV) (hS.const_mul C) fun x =>
      (sign_moments hp d a (fun k => H k x) hd).2
  constructor
  · refine hle.trans ?_
    have he := expect_le_expect (s := univ)
      (fun (e : J × I → Bool) _ => h.change_signs hp1 a e)
    rw [Fintype.expect_const] at he
    exact he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hge hB)
    have hh (e : J × I → Bool) : energy ν p (row a H) ≤ B * energy ν p (V e) := by
      have he := (h.signs e).change_signs hp1 a e
      rwa [sign_twice] at he
    have he := expect_le_expect (s := univ) (fun e _ => hh e)
    rw [Fintype.expect_const, ← mul_expect] at he
    exact he

def size (ν : J → I → Measure E) (p : ℝ) (a : Finset K) (H : K → (J → I → E) → ℝ) :=
  moment (law ν) p (fun x => |row a H x|)

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma size_nonneg (ν : J → I → Measure E) (p : ℝ) (a : Finset K) (H : K → (J → I → E) → ℝ) :
    0 ≤ size ν p a H := moment_nn (fun _ => abs_nonneg _) _ _

lemma sq_root_power {x : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    (x^p)^(p/2)⁻¹ = x^2 := by
  rw [← Real.rpow_mul hx, inv_div, mul_div_cancel₀ _ hp.ne',Real.rpow_two]

theorem Centered.compare (h : Centered ν d p H) (hp : 2 ≤ p) (a : Finset K)
    (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l) :
    let M := moment (law ν) (p/2) (row a (Canonical.squares H))
    let D := (2:ℝ)^(Fintype.card J)
    M ≤ D^2 * (size ν p a H)^2 ∧
    (size ν p a H)^2 ≤ D^2 * ((p-1)^(Fintype.card J) * M) := by
  intro M D
  have hp0 : 0 < p := by linarith
  have hq : 0 < p/2 := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  have hM : 0 ≤ M := moment_nn (row_nn (h.squares hp).nn a) _ _
  have hu := size_nonneg ν p a H
  have h1 : (size ν p a H)^p = energy ν p (row a H) := moment_pow (fun _ => abs_nonneg _) hp0 _
  have h2 : M^(p/2) = squareCost ν p a H := moment_pow (row_nn (h.squares hp).nn a) hq _
  obtain ⟨hlo,hhi⟩ := h.power hp a hd
  rw [← h1, ← h2] at hlo hhi
  have hn : 0 ≤ p-1 := by linarith
  have hl := Real.rpow_le_rpow (by positivity) hlo (inv_nonneg.mpr hq.le)
  have hh := Real.rpow_le_rpow (by positivity) hhi (inv_nonneg.mpr hq.le)
  constructor
  · rwa [Real.rpow_rpow_inv hM hq.ne',Real.mul_rpow (by positivity) (by positivity),
      sq_root_power hD hp0,sq_root_power hu hp0] at hl
  · rwa [sq_root_power hu hp0, Real.mul_rpow (by positivity) (by positivity),
      sq_root_power hD hp0, ← Real.mul_rpow (by positivity) hM,
      Real.rpow_rpow_inv (by positivity) hq.ne'] at hh

lemma Centered.pair_int (h : Centered ν d p H) (hp : 2 ≤ p) (k l : K) :
    Integrable (fun x => H k x * H l x) (law ν) := by
  have hh (i) : MemLp (H i) 2 (law ν) := (h.lp i).mono_exponent (by
    simpa using ENNReal.ofReal_le_ofReal hp)
  exact (hh k).integrable_mul (hh l)

lemma Centered.cross (h : Centered ν d p H) (hp : 2 ≤ p) (k l : K) (j : J)
    (hne : d j k ≠ d j l) : (∫ x, H k x * H l x ∂law ν) = 0 := by
  let e := fun v : J × I => decide (v ≠ (j,d j k))
  let b := fun _ : J => true
  have hk : colors d e k ≠ b := by
    intro he
    have hh := congrFun he j
    simp [colors,e,b] at hh
  have hl (x y) : H l (paint e b x y) = H l x := by
    apply h.uses
    intro r
    by_cases hr : r = j <;> simp [paint, e,b,hr,Ne.symm hne]
  have hm := paint_law (ν := ν) e b
  have hi := h.pair_int hp k l
  have heq := integral_map (μ := (law ν).prod (law ν)) (f := fun x => H k x * H l x)
    hm.measurable.aemeasurable (hm.map_eq.symm ▸ hi.1)
  rw [hm.map_eq] at heq
  refine heq.trans ?_
  have hg : Integrable (fun z : (J → I → E) × (J → I → E) =>
      H k (paint e b z.1 z.2) * H l (paint e b z.1 z.2)) ((law ν).prod (law ν)) :=
    hm.integrable_comp_of_integrable hi
  rw [integral_prod _ hg]
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [h.mask (by linarith) k e b] with x hx
  simp only [ite_eq_right hk] at hx
  simp only [hl, integral_mul_const,hx,zero_mul]

theorem Centered.second_moment (h : Centered ν d p H) (hp : 2 ≤ p) (a : Finset K)
    (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l) :
    (∫ x, row a H x ^ 2 ∂law ν) = ∫ x, row a (Canonical.squares H) x ∂law ν := by
  have hi (k l) := h.pair_int hp k l
  have hs (k) : Integrable (Canonical.squares H k) (law ν) := by
    change Integrable (fun x => H k x ^ 2) (law ν)
    simpa only [sq] using hi k k
  have he (x) : row a H x ^ 2 = ∑ k ∈ a, ∑ l ∈ a, H k x * H l x := by
    rw [row,sq,sum_mul_sum]
  simp only [he]
  rw [integral_finsetSum a (fun k _ => integrable_finsetSum a (fun l _ => hi k l))]
  change _ = ∫ x, ∑ k ∈ a, Canonical.squares H k x ∂law ν
  rw [integral_finsetSum a (fun k _ => hs k)]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum a (fun l _ => hi k l), sum_eq_single_of_mem k hk]
  · simp only [Canonical.squares,sq]
  · intro l hl hne
    obtain ⟨j,hj⟩ := hd k hk l hl (Ne.symm hne)
    exact h.cross hp k l j hj

variable {a : Finset K}

/-- Lp norm of the largest conditional square root of the sum of squares.
The sum and expectation over the other rows are inside the square root. -/
def blockSize (ν : J → I → Measure E) (d : J → K → I) (p : ℝ) (ha : a.Nonempty)
    (B : Finset J) (H : K → (J → I → E) → ℝ) :=
  Real.sqrt (moment (law ν) (p/2) (biggest ν d ha B (squares H)))

def weight (p : ℝ) (m k : ℕ) := p^(((m:ℝ)+k)/2)

def constant (m : ℕ) := (2:ℝ)^m * Real.sqrt (orderConstant m)

lemma constant_pos (m : ℕ) : 0 < constant m :=
  mul_pos (by positivity) (Real.sqrt_pos.mpr (zero_lt_one.trans_le (orderConstant_one m)))

lemma weight_square (hp : 0 < p) (m k : ℕ) : (weight p m k)^2 = p^m * p^k := by
  rw [weight,← Real.rpow_mul_natCast hp.le]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_add hp,Real.rpow_natCast,Real.rpow_natCast]

theorem Centered.block_zero (h : Centered ν d p H) (hp : 2 ≤ p) (ha : a.Nonempty)
    (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l) :
    blockSize ν d p ha ∅ H = size ν 2 a H := by
  rw [blockSize,(h.squares hp).zero_moment (by linarith) ha,← h.second_moment hp a hd]
  simp only [size,moment,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,one_div]

theorem Centered.lower (h : Centered ν d p H) (hp : 2 ≤ p) (ha : a.Nonempty)
    (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l) (B : Finset J) :
    blockSize ν d p ha B H ≤ (2:ℝ)^(Fintype.card J) * size ν p a H := by
  have hn := size_nonneg ν p a H
  refine (Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) hn, ?_⟩)
  rw [mul_pow]
  exact ((h.squares hp).biggest_le (by linarith) ha B).trans (h.compare hp a hd).1

lemma scale_block {k m : ℕ} {u L : ℝ} (hp : 2 ≤ p) (hu : 0 ≤ u)
    (hl : weight p m k * Real.sqrt u ≤ L) :
    (p/2)^k * u ≤ L^2 / (p-1)^m := by
  have hp0 : 0 < p := by linarith
  have hpos : 0 < p-1 := by linarith
  have hnn : 0 ≤ weight p m k := by unfold weight; positivity
  have hh := pow_le_pow_left₀ (mul_nonneg hnn (Real.sqrt_nonneg _)) hl 2
  rw [mul_pow,weight_square hp0,Real.sq_sqrt hu] at hh
  rw [le_div_iff₀ (pow_pos hpos m)]
  refine le_trans ?_ hh
  rw [mul_comm _ ((p-1)^m), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ hpos.le (by linarith) m)
    (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity) (by positivity)) hu

/-- Rosenthal bound for canonical sums. Distinct terms have distinct
label tuples. A common bound on the weighted conditional maxima suffices. -/
theorem Centered.rosenthal [Nonempty I] (h : Centered ν d p H) (hp : 2 ≤ p)
    (ha : a.Nonempty) (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l)
    {L : ℝ} (hl : ∀ B : Finset J,
      weight p (Fintype.card J) B.card * blockSize ν d p ha B H ≤ L) :
    size ν p a H ≤ constant (Fintype.card J) * L := by
  let m := Fintype.card J
  have hp0 : 0 < p := by linarith
  have hpos : 0 < (p-1)^m := pow_pos (by linarith) _
  have hL : 0 ≤ L := (mul_nonneg
    (show 0 ≤ weight p m (∅ : Finset J).card by unfold weight; positivity)
    (Real.sqrt_nonneg _)).trans (hl ∅)
  have hs := h.squares hp
  have hu := hs.rosenthal (by linarith) ha (L := L^2 / (p-1)^m)
    (fun B => scale_block hp (moment_nn (hs.biggest_nn ha B) _ _) (hl B))
  have hc : 0 ≤ orderConstant m := zero_le_one.trans (orderConstant_one m)
  refine le_of_sq_le_sq ?_ (mul_nonneg (constant_pos _).le hL)
  refine (h.compare hp a hd).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hpos.le)
    (show 0 ≤ ((2:ℝ)^m)^2 by positivity)).trans_eq ?_
  change _ = (constant m * L)^2
  rw [constant,mul_pow, mul_pow,Real.sq_sqrt hc]
  rw [mul_left_comm ((p-1)^m), mul_div_cancel₀ _ hpos.ne']
  ring

/-- A quantile replaces the conditional term with no fixed rows. -/
theorem Centered.hoffmann_jorgensen [Nonempty I] (h : Centered ν d p H) (hp : 2 < p)
    (ha : a.Nonempty) (hd : ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l)
    {L α : ℝ} (hα : 0 < α)
    (hsmall : constant (Fintype.card J)*weight p (Fintype.card J) 0*α^((2:ℝ)⁻¹-p⁻¹) ≤ 1/2)
    (hl : ∀ B : Finset J, B.Nonempty →
      weight p (Fintype.card J) B.card * blockSize ν d p ha B H ≤ L) :
    let q := quantile (law ν) (fun x => |row a H x|) α
    α^p⁻¹*q ≤ size ν p a H ∧
      size ν p a H ≤ constant (Fintype.card J) * max (2 * weight p (Fintype.card J) 0 * q) L := by
  let m := Fintype.card J
  let C := constant m
  let w := weight p m 0
  have hc : 0 ≤ C := (constant_pos _).le
  have hp0 : 0 < p := by linarith
  have hw : 0 ≤ w := by unfold w weight; positivity
  have hu : size ν p a H ≤ C * max (w*size ν 2 a H) L := by
    apply h.rosenthal hp.le ha hd
    intro B
    rcases eq_empty_or_nonempty B with he|hne
    · subst B
      rw [h.block_zero hp.le ha hd,card_empty]
      exact le_max_left _ _
    · exact le_max_of_le_right (hl B hne)
  rw [mul_max_of_nonneg _ _ hc,← mul_assoc] at hu
  have hm : Measurable (row a H) := Finset.measurable_fun_sum a fun k _ => h.meas k
  have ht := replace_lowest hp (by norm_num) (fun x => abs_nonneg (row a H x)) hm.norm
    (h.row_lp a).norm (mul_nonneg hc hw) hα hsmall hu
  intro q
  refine ⟨ht.1,ht.2.trans_eq ?_⟩
  rw [mul_max_of_nonneg _ _ hc]
  congr 1
  change 2*(C*w)*q = C*(2*w*q)
  ring

theorem of_kernels {g : K → (J → E) → ℝ} (hm : ∀ k, Measurable (g k))
    (hi : ∀ k, MemLp (g k) (ENNReal.ofReal p) (Measure.pi fun j => ν j (d j k)))
    (hc : ∀ k j, marginal (fun r => ν r (d r k)) {j} (g k) =ᵐ[Measure.pi fun r => ν r (d r k)]
      fun _ => 0) : Centered ν d p (evaluate d g) := by
  refine ⟨fun k => (hm k).comp (selected_law (ν := ν) d k).measurable,
    fun k => (hi k).comp_measurePreserving (selected_law d k),
    fun k x y he => congrArg (g k) (funext he),?_⟩
  intro k j
  have hs := selected_law (ν := ν) d k
  let read := fun x : J → I → E => fun r => x r (d r k)
  filter_upwards [hs.quasiMeasurePreserving.ae (hc k j)] with x hx
  have he (y) : evaluate d g k (draw {j} x y) = g k (draw {j} (read x) (read y)) := by
    unfold evaluate
    apply congrArg (g k)
    funext r
    by_cases hr : r = j <;> simp [draw,read,hr]
  let P := fun r => ν r (d r k)
  have hgm : Measurable (fun z => g k (draw {j} (read x) z)) :=
    (hm k).comp ((draw_law (P := P) {j}).measurable.comp measurable_prodMk_left)
  have heq := integral_map (μ := law ν) hs.measurable.aemeasurable hgm.aestronglyMeasurable
  rw [hs.map_eq] at heq
  unfold avg marginal
  simp only [he]
  exact heq.symm.trans hx

end SomeBounds.Decoupling.LargeTerms.Rows.Canonical
