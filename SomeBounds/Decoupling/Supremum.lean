module

public import SomeBounds.Decoupling.Bonami
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Suprema of sign polynomials

Take the moment at 2 + log N to bound N polynomials on the same sign
cube. For increments, N counts the pairs of centers actually visited.
-/
open Finset
open scoped Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.FiniteOrder

variable {I K X : Type*} [Fintype I] {p L : ℝ} {m : ℕ}

def peak (s : Finset K) (hs : s.Nonempty) (Z : K → X → ℝ) (x : X) :=
  s.sup' hs (fun k => |Z k x|)

lemma peak_nonneg {s : Finset K} (hs : s.Nonempty) (Z : K → X → ℝ) (x : X) :
    0 ≤ peak s hs Z x := by
  obtain ⟨k,hk⟩ := hs
  exact (abs_nonneg _).trans (le_sup' (fun k => |Z k x|) hk)

lemma peak_bound {s : Finset K} (hs : s.Nonempty) (Z : K → X → ℝ)
    (x : X) (p : ℝ) : (peak s hs Z x)^p ≤ ∑ k ∈ s, |Z k x|^p := by
  obtain ⟨k,hk,he⟩ := exists_mem_eq_sup' hs (fun k => |Z k x|)
  unfold peak
  rw [he]
  exact single_le_sum (f := fun j => |Z j x| ^ p)
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hk

lemma convex_power [Fintype X] [Nonempty X] (hp : 1 ≤ p) (F : X → ℝ) (hf : ∀ x, 0 ≤ F x) :
    (𝔼 x, F x)^p ≤ 𝔼 x, (F x)^p := by
  let w (_ : X) := (Fintype.card X : ℝ)⁻¹
  have hw : ∑ x, w x = 1 := by simp [w]
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ w F (fun _ _ => by unfold w; positivity)
    hw (fun i _ => hf i) hp
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simpa only [w, ← mul_sum, div_eq_inv_mul] using h

lemma moment_maximum {s : Finset K} (hs : s.Nonempty) (Z : K → (I → Bool) → ℝ)
    (hd : ∀ j ∈ s, OrderLE m (Z j)) (hl : ∀ j ∈ s, Real.sqrt (second (Z j)) ≤ L)
    (hp : 2 ≤ p) :
    (𝔼 x, peak s hs Z x) ≤ (s.card : ℝ)^(1/p) * ((p-1)^((m:ℝ)/2) * L) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ p-1 := by linarith
  have hl0 := (Real.sqrt_nonneg _).trans (hl _ hs.choose_spec)
  let A := (p-1)^((m:ℝ)/2) * L
  have ha : 0 ≤ A := mul_nonneg (by positivity) hl0
  have hb (k) (hk : k ∈ s) : (𝔼 x, |Z k x|^p) ≤ A^p := by
    have h := (bonami hp _ (hd k hk)).trans (mul_le_mul_of_nonneg_left (hl k hk) (by positivity))
    have he := Real.rpow_le_rpow (by positivity) h hp0.le
    rwa [one_div, Real.rpow_inv_rpow (expect_nonneg fun _ _ => by positivity) hp0.ne'] at he
  apply (Real.rpow_le_rpow_iff (expect_nonneg fun x _ => peak_nonneg hs Z x)
    (mul_nonneg (by positivity) ha) hp0).mp
  refine (convex_power (by linarith : 1 ≤ p) _ (peak_nonneg hs Z)).trans ?_
  refine (expect_le_expect (fun x _ => peak_bound hs Z x p)).trans ?_
  rw [expect_sum_comm, Real.mul_rpow (by positivity) ha, one_div,
    Real.rpow_inv_rpow (by positivity) hp0.ne']
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul])

def height (m : ℕ) (N : ℕ) := (1 + Real.log (N : ℝ)) ^ ((m:ℝ)/2)

lemma height_mono {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    height m j ≤ height m k := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0:ℝ) < j := by linarith
  refine Real.rpow_le_rpow (add_nonneg zero_le_one (Real.log_nonneg hj1)) ?_ (by positivity)
  exact add_le_add le_rfl (Real.log_le_log hj0 (by exact_mod_cast hjk))

lemma height_nonneg (m N : ℕ) : 0 ≤ height m N := by
  rcases N.eq_zero_or_pos with h|h
  · simp [height,h]
  exact Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast h))) _

theorem max_height {s : Finset K} (hs : s.Nonempty) (Z : K → (I → Bool) → ℝ)
    (hd : ∀ j ∈ s, OrderLE m (Z j)) (hl : ∀ j ∈ s, Real.sqrt (second (Z j)) ≤ L) :
    (𝔼 x, peak s hs Z x) ≤ Real.exp 1 * height m s.card * L := by
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have ht := Real.log_nonneg (show (1:ℝ) ≤ s.card by exact_mod_cast card_pos.mpr hs)
  let p := 2 + Real.log (s.card:ℝ)
  have hp : 2 ≤ p := by unfold p; linarith
  have he : (s.card:ℝ)^(1/p) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hn, Real.exp_le_exp, ← div_eq_mul_one_div]
    exact (div_le_one (by linarith : 0 < p)).mpr (by unfold p; linarith)
  refine (moment_maximum hs Z hd hl hp).trans ?_
  have hl0 := (Real.sqrt_nonneg _).trans (hl _ hs.choose_spec)
  rw [show p-1 = 1+Real.log (s.card:ℝ) by unfold p; ring, mul_assoc (Real.exp 1)]
  exact mul_le_mul_of_nonneg_right he (mul_nonneg (height_nonneg _ _) hl0)

def maxConstant (m : ℕ) := Real.exp 1 * (Real.log 2)⁻¹^((m:ℝ)/2)

/-- Expected maximum over a finite family of degree at most m.
The polynomials may all depend on the same signs. -/
theorem max_log {s : Finset K} (hs : s.Nonempty) (Z : K → (I → Bool) → ℝ)
    (hd : ∀ j ∈ s, OrderLE m (Z j)) (hl : ∀ j ∈ s, Real.sqrt (second (Z j)) ≤ L) :
    (𝔼 x, peak s hs Z x) ≤ maxConstant m * (Real.log (2*(s.card:ℝ)))^((m:ℝ)/2) * L := by
  refine (max_height hs Z hd hl).trans ?_
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have ht := Real.log_nonneg (show (1:ℝ) ≤ s.card by exact_mod_cast card_pos.mpr hs)
  have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl0 := (Real.sqrt_nonneg _).trans (hl _ hs.choose_spec)
  apply mul_le_mul_of_nonneg_right _ hl0
  rw [maxConstant, mul_assoc, Real.log_mul (by norm_num) hn.ne',
      ← Real.mul_rpow (inv_nonneg.mpr h1.le) (add_nonneg h1.le ht)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg zero_le_one ht)
    ((le_inv_mul_iff₀ h1).mpr ?_) (by positivity)) (Real.exp_pos _).le
  nlinarith

omit [Fintype I] in
lemma OrderLE.sub_poly {f g : (I → Bool) → ℝ} (hf : OrderLE m f) (hg : OrderLE m g) :
    OrderLE m (fun x => f x - g x) := by
  have hn : OrderLE m (fun x => -g x) := by
    induction hg with
    | term u s hs hu =>
      exact .term _ s hs fun x y h => congrArg Neg.neg (hu x y h)
    | add _ _ h1 h2 =>
      simp only [neg_add]
      exact .add h1 h2
  simpa only [sub_eq_add_neg] using hf.add hn

def distance (Z : K → (I → Bool) → ℝ) (u v : K) := Real.sqrt (second fun x => Z u x - Z v x)

lemma distance_comm (Z : K → (I → Bool) → ℝ) (u v : K) : distance Z u v = distance Z v u := by
  unfold distance second
  exact congrArg Real.sqrt (expect_congr rfl fun _ _ => by ring)

lemma distance_triangle (Z : K → (I → Bool) → ℝ) (u v w : K) :
    distance Z u w ≤ distance Z u v + distance Z v w := by
  let A (x : I → Bool) := Z u x - Z v x
  let B (x : I → Bool) := Z v x - Z w x
  have h := expect_mul_sq_le_sq_mul_sq univ A B
  have hb : (𝔼 x, A x * B x) ≤ distance Z u v * distance Z v w := by
    refine le_of_sq_le_sq ?_ (by unfold distance; positivity)
    rw [mul_pow, distance, distance, Real.sq_sqrt (second_nn _), Real.sq_sqrt (second_nn _)]
    exact h
  refine le_of_sq_le_sq ?_ (by unfold distance; positivity)
  have hs : distance Z u w ^ 2 = second (fun x => Z u x - Z w x) := Real.sq_sqrt (second_nn _)
  rw [add_sq, hs]
  have he : second (fun x => Z u x - Z w x) = distance Z u v ^ 2 +
      2*(𝔼 x, A x * B x) + distance Z v w ^ 2 := by
    rw [distance, distance, Real.sq_sqrt (second_nn _), Real.sq_sqrt (second_nn _)]
    unfold second
    rw [mul_expect, ← expect_add_distrib, ← expect_add_distrib]
    exact expect_congr rfl (fun x _ => by unfold A B; ring)
  rw [he]
  linarith only [hb]

def links (s : Finset K) (f g : K → K) := s.image (fun t => (f t,g t))

lemma link_card (s : Finset K) (f g : K → K) :
    (links s f g).card ≤ (s.image f).card * (s.image g).card := by
  rw [← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr ⟨mem_image_of_mem f hk,mem_image_of_mem g hk⟩

def diffAt (Z : K → (I → Bool) → ℝ) (u : K × K) (x : I → Bool) := Z u.1 x - Z u.2 x

def jump {s : Finset K} (hs : s.Nonempty) (Z : K → (I → Bool) → ℝ) (f g : K → K) :=
  peak (links s f g) (hs.image _) (diffAt Z)

lemma step_cost {s : Finset K} (hs : s.Nonempty) (Z : K → (I → Bool) → ℝ)
    (hd : ∀ u, OrderLE m (Z u)) (f g : K → K) (hl : ∀ u ∈ s, distance Z (f u) (g u) ≤ L) :
    (𝔼 x, jump hs Z f g x) ≤ Real.exp 1 *
      height m ((s.image f).card * (s.image g).card) * L := by
  have hlo : 0 ≤ L := (Real.sqrt_nonneg _).trans (hl _ hs.choose_spec)
  have hf (u) (hu : u ∈ links s f g) : Real.sqrt (second (diffAt Z u)) ≤ L := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    exact hl k hk
  have hn : (links s f g).Nonempty := hs.image _
  refine (max_height hn _ (fun u _ => (hd u.1).sub_poly (hd u.2)) hf).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (height_mono (card_pos.mpr hn) (link_card s f g)) (Real.exp_pos _).le) hlo

def offset (Z : K → (I → Bool) → ℝ) (t₀ : K) (u : K) (x : I → Bool) := Z u x - Z t₀ x

omit [Fintype I] in
lemma telescope {s : Finset K} (hs : s.Nonempty) (Z : K → (I → Bool) → ℝ)
    (t₀ : K) (c : ℕ → K → K) (h₀ : ∀ u ∈ s, c 0 u = t₀)
    (n : ℕ) (x : I → Bool) :
    peak s hs (offset Z t₀) x ≤ jump hs Z id (c n) x +
      ∑ k ∈ range n, jump hs Z (c (k+1)) (c k) x := by
  apply sup'_le
  intro u hu
  have hu' (f g : K → K) : |Z (f u) x - Z (g u) x| ≤ jump hs Z f g x :=
    le_sup' (fun p => |diffAt Z p x|) (mem_image_of_mem (fun t => (f t, g t)) hu)
  have he : offset Z t₀ u x = (Z u x - Z (c n u) x) +
      ∑ k ∈ range n, (Z (c (k+1) u) x - Z (c k u) x) := by
    rw [sum_range_sub (fun k => Z (c k u) x), h₀ u hu]
    unfold offset
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hu' id (c n))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hu' (c (k+1)) (c k))))

lemma finite_chain {s : Finset K} (hs : s.Nonempty) (Z : K → (I → Bool) → ℝ)
    (hd : ∀ u, OrderLE m (Z u)) (t₀ : K) (c : ℕ → K → K)
    (h₀ : ∀ u ∈ s, c 0 u = t₀) (r : ℕ → ℝ) (hr : ∀ k u, u ∈ s → distance Z u (c k u) ≤ r k)
    (n : ℕ) :
    (𝔼 x, peak s hs (offset Z t₀) x) ≤
      Real.exp 1 * height m (s.card * s.card) * r n +
        ∑ k ∈ range n, Real.exp 1 * height m
          ((s.image (c (k+1))).card * (s.image (c k)).card) * (r (k+1)+r k) := by
  have hr0 (k) : 0 ≤ r k := (Real.sqrt_nonneg _).trans (hr k _ hs.choose_spec)
  have hpair (k : ℕ) (u : K) (hu : u ∈ s) :
      distance Z (c (k+1) u) (c k u) ≤ r (k+1) + r k := by
    refine (distance_triangle Z _ u _).trans (add_le_add ?_ (hr _ u hu))
    rw [distance_comm]
    exact hr _ u hu
  refine (expect_le_expect (fun x _ => telescope hs Z t₀ c h₀ n x)).trans ?_
  rw [expect_add_distrib, expect_sum_comm]
  refine add_le_add ?_ (sum_le_sum fun k _ => step_cost hs Z hd _ _ (hpair k))
  refine (step_cost hs Z hd id (c n) (hr n)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (height_mono ?_ ?_)
    (Real.exp_pos _).le) (hr0 _)
  · exact Nat.mul_pos (card_pos.mpr (hs.image _)) (card_pos.mpr (hs.image _))
  · exact Nat.mul_le_mul card_image_le card_image_le

open Filter Topology

/-- On a finite probability space choose a near maximizer at each
outcome. Together they make one finite class for all outcomes. -/
lemma from_finite [Fintype X] [Nonempty X] [Nonempty K] (F : K → X → ℝ)
    (h : ∀ (s : Finset K) (hs : s.Nonempty), (𝔼 x, peak s hs F x) ≤ L) :
    (𝔼 x, ⨆ u, |F u x|) ≤ L := by
  by_contra! hlt
  let δ := ((𝔼 x, ⨆ u, |F u x|) - L)/2
  have ht : 0 < δ := by unfold δ; linarith
  have hp (x : X) : ∃ u, (⨆ v, |F v x|) - δ < |F u x| :=
    exists_lt_of_lt_ciSup (sub_lt_self _ ht)
  choose t ht' using hp
  let s := univ.image t
  have hs : s.Nonempty := univ_nonempty.image _
  have hb : (𝔼 x, ((⨆ v, |F v x|) - δ)) ≤ 𝔼 x, peak s hs F x := by
    refine expect_le_expect fun x _ => ?_
    exact (ht' x).le.trans (le_sup' (fun u => |F u x|) (mem_image_of_mem t (mem_univ x)))
  rw [expect_sub_distrib, Fintype.expect_const] at hb
  unfold δ at hb
  linarith [h s hs]

def covered (Z : K → (I → Bool) → ℝ) (r : ℝ) (n : ℕ) :=
  ∃ t : Finset K, t.card ≤ n ∧ ∀ u, ∃ v ∈ t, distance Z u v ≤ r

lemma choose_centers (Z : K → (I → Bool) → ℝ) (t₀ : K)
    (r : ℕ → ℝ) (N : ℕ → ℕ) (h₀ : ∀ u, distance Z u t₀ ≤ r 0) (hn : 0 < N 0)
    (hnets : ∀ k, covered Z (r (k+1)) (N (k+1))) :
    ∃ c : ℕ → K → K, (∀ u, c 0 u = t₀) ∧ (∀ k u, distance Z u (c k u) ≤ r k) ∧
      ∀ k (s : Finset K), (s.image (c k)).card ≤ N k := by
  have h : ∀ k, ∃ t : Finset K, t.card ≤ N (k+1) ∧ ∀ u, ∃ v ∈ t, distance Z u v ≤ r (k+1) := hnets
  choose t ht ht' using h
  choose g hg hd using ht'
  let c : ℕ → K → K := fun k => Nat.casesOn k (fun _ => t₀) g
  refine ⟨c, fun _ => rfl, ?_, ?_⟩
  · rintro (_|k) u
    · exact h₀ u
    · exact hd k u
  · rintro (_|k) s
    · have hsub : s.image (c 0) ⊆ {t₀} := by
        intro v hv
        obtain ⟨u,_,rfl⟩ := mem_image.mp hv
        exact mem_singleton_self _
      exact (card_le_card hsub).trans (by simpa)
    · refine (card_le_card ?_).trans (ht k)
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact hg k u

/-- Any sequence of covers shrinking to zero controls the expected
supremum of increments if the partial sums of the costs are bounded. -/
theorem chain_bound (Z : K → (I → Bool) → ℝ) (hd : ∀ u, OrderLE m (Z u)) (t₀ : K)
    (r : ℕ → ℝ) (N : ℕ → ℕ) (h₀ : ∀ u, distance Z u t₀ ≤ r 0) (hn : 0 < N 0)
    (hnets : ∀ k, covered Z (r (k+1)) (N (k+1))) (hr : Tendsto r atTop (𝓝 0))
    (hcost : ∀ n, (∑ k ∈ range n, Real.exp 1 * height m (N (k+1) * N k) *
      (r (k+1) + r k)) ≤ L) :
    (𝔼 x, ⨆ u, |Z u x - Z t₀ x|) ≤ L := by
  let : Nonempty K := ⟨t₀⟩
  obtain ⟨c,hc,hclose,hcard⟩ := choose_centers Z t₀ r N h₀ hn hnets
  refine from_finite (offset Z t₀) fun s hs => ?_
  have hnonneg (k) : 0 ≤ r k := (Real.sqrt_nonneg _).trans (hclose k t₀)
  let C := Real.exp 1 * height m (s.card * s.card)
  have hl : Tendsto (fun n => C * r n + L) atTop (𝓝 L) := by
    simpa using (hr.const_mul C).add_const L
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hl fun n => ?_
  refine (finite_chain hs Z hd t₀ c (fun u _ => hc u) r (fun k u _ => hclose k u) n).trans ?_
  refine add_le_add le_rfl ((sum_le_sum ?_).trans (hcost n))
  intro k _
  have ht := height_mono (m := m) (Nat.mul_pos (card_pos.mpr (hs.image _)) (card_pos.mpr (hs.image _)))
    (Nat.mul_le_mul (hcard (k+1) s) (hcard k s))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    (add_nonneg (hnonneg _) (hnonneg _))

def mesh (D : ℝ) (k : ℕ) := D * (1/2:ℝ)^k

def entropyFactor (m : ℕ) (A v : ℝ) :=
  (1 + 2*Real.log A + 2*v*Real.log 2)^((m:ℝ)/2)

def dyadicFactor (m : ℕ) := 3 * Real.exp 1 *
  ∑' k : ℕ, ((k:ℝ)+1)^m * (1/2:ℝ)^(k+1)

lemma dyadic_summable (m : ℕ) : Summable (fun k : ℕ => ((k:ℝ)+1)^m * (1/2:ℝ)^(k+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  simpa using (summable_nat_add_iff 1).mpr h

variable {A v D : ℝ}

private lemma pair_count (hA : 1 ≤ A) (hv : 0 ≤ v) {N : ℕ → ℕ} (hn : ∀ j, 0 < N j)
    (hN : ∀ j, (N j:ℝ) ≤ A * ((2:ℝ)^j)^v) (k : ℕ) :
    height m (N (k+1) * N k) ≤ entropyFactor m A v * ((k:ℝ)+1)^m := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 < A := by linarith
  have hpos (j) : 0 < (N j:ℝ) := by exact_mod_cast hn j
  have hlog (j) : Real.log (N j:ℝ) ≤ Real.log A + v*(j:ℝ)*Real.log 2 := by
    have h := Real.log_le_log (hpos j) (hN j)
    rw [Real.log_mul h0.ne' (by positivity), Real.log_rpow (by positivity),
      Real.log_pow, ← mul_assoc] at h
    exact h
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  let B := 1 + 2*Real.log A + 2*v*Real.log 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hk : (1:ℝ) ≤ (k:ℝ)+1 := by simp
  have hlt : 1 + Real.log ((N (k+1)*N k:ℕ):ℝ) ≤ B * ((k:ℝ)+1) := by
    rw [Nat.cast_mul, Real.log_mul (hpos _).ne' (hpos _).ne']
    have h := hlog (k+1)
    rw [Nat.cast_add, Nat.cast_one] at h
    unfold B
    nlinarith only [h, hlog k, mul_nonneg hv h2.le,
      mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ 1+2*Real.log A by linarith)]
  have hl : 0 ≤ Real.log ((N (k+1)*N k:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos (hn (k+1)) (hn k))
  refine (Real.rpow_le_rpow (add_nonneg zero_le_one hl) hlt (show 0 ≤ (m:ℝ)/2 by positivity)).trans ?_
  rw [Real.mul_rpow hB (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hB _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hk (by linarith [(Nat.cast_nonneg (α := ℝ) m)])

lemma entropy_nonneg (hA : 1 ≤ A) (hv : 0 ≤ v) : 0 ≤ entropyFactor m A v := by
  have ha := Real.log_nonneg hA
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold entropyFactor
  positivity

lemma polynomial_cost (hA : 1 ≤ A) (hv : 0 ≤ v) (hD : 0 ≤ D)
    {N : ℕ → ℕ} (hn : ∀ j, 0 < N j) (hN : ∀ j, (N j:ℝ) ≤ A * ((2:ℝ)^j)^v) (n : ℕ) :
    (∑ k ∈ range n, Real.exp 1 * height m (N (k+1) * N k) *
      (mesh D (k+1) + mesh D k)) ≤ dyadicFactor m * entropyFactor m A v * D := by
  let b := fun k : ℕ => ((k:ℝ)+1)^m * (1/2:ℝ)^(k+1)
  let C := 3 * Real.exp 1 * entropyFactor m A v * D
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (entropy_nonneg hA hv)) hD
  calc
    _ ≤ ∑ k ∈ range n, C * b k := by
      refine sum_le_sum fun k _ => ?_
      have hp : 0 ≤ mesh D (k+1) + mesh D k := by unfold mesh; positivity
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pair_count (m := m) hA hv hn hN k) (Real.exp_pos _).le)
        hp).trans_eq ?_
      unfold C b mesh
      rw [pow_succ]
      ring
    _ = C * ∑ k ∈ range n, b k := (mul_sum _ _ _).symm
    _ ≤ C * ∑' k, b k := mul_le_mul_of_nonneg_left
      ((dyadic_summable m).sum_le_tsum (range n) (fun _ _ => by positivity)) hC
    _ = _ := by unfold dyadicFactor C b; ring

/-- Polynomial covering estimates at the dyadic radii suffice.
The class can have an arbitrary index set. -/
theorem polynomial_chain (Z : K → (I → Bool) → ℝ) (hd : ∀ u, OrderLE m (Z u))
    (t₀ : K) (hD : 0 ≤ D) (h₀ : ∀ u, distance Z u t₀ ≤ D) (hA : 1 ≤ A) (hv : 0 ≤ v)
    (N : ℕ → ℕ) (hn : ∀ j, 0 < N j) (hN : ∀ j, (N j:ℝ) ≤ A * ((2:ℝ)^j)^v)
    (hnets : ∀ k, covered Z (mesh D (k+1)) (N (k+1))) :
    (𝔼 x, ⨆ u, |Z u x - Z t₀ x|) ≤ dyadicFactor m * entropyFactor m A v * D := by
  refine chain_bound Z hd t₀ (mesh D) N (by simpa [mesh]) (hn 0) hnets ?_
    (polynomial_cost hA hv hD hn hN)
  unfold mesh
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul D

lemma distance_bound (Z : K → (I → Bool) → ℝ) (t₀ : K)
    (h₀ : ∀ u, distance Z u t₀ ≤ D) (x : I → Bool) :
    BddAbove (Set.range fun u => |Z u x - Z t₀ x|) := by
  refine ⟨Real.sqrt ((Fintype.card (I → Bool):ℝ)*D^2), ?_⟩
  rintro _ ⟨u,rfl⟩
  have hz : 0 ≤ distance Z u t₀ := Real.sqrt_nonneg _
  have hs := pow_le_pow_left₀ hz (h₀ u) 2
  rw [distance, Real.sq_sqrt (second_nn _)] at hs
  have he := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card (I → Bool)))
  rw [second, Fintype.card_mul_expect] at he
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  exact (single_le_sum (f := fun y => (Z u y - Z t₀ y)^2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans he

/-- Add the value at one center to control the absolute supremum. -/
theorem polynomial_supremum (Z : K → (I → Bool) → ℝ) (hd : ∀ u, OrderLE m (Z u))
    (t₀ : K) (hD : 0 ≤ D) (h₀ : ∀ u, distance Z u t₀ ≤ D) (hA : 1 ≤ A) (hv : 0 ≤ v)
    (N : ℕ → ℕ) (hn : ∀ j, 0 < N j) (hN : ∀ j, (N j:ℝ) ≤ A * ((2:ℝ)^j)^v)
    (hnets : ∀ k, covered Z (mesh D (k+1)) (N (k+1))) :
    (𝔼 x, ⨆ u, |Z u x|) ≤ Real.sqrt (second (Z t₀)) + dyadicFactor m * entropyFactor m A v * D := by
  let : Nonempty K := ⟨t₀⟩
  have h1 (x : I → Bool) : (⨆ u, |Z u x|) ≤ |Z t₀ x| + ⨆ u, |Z u x - Z t₀ x| := by
    refine ciSup_le fun u => ?_
    have h := le_ciSup (distance_bound Z t₀ h₀ x) u
    calc
      _ = |Z t₀ x + (Z u x - Z t₀ x)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl h)
  refine (expect_le_expect (fun x _ => h1 x)).trans ?_
  rw [expect_add_distrib]
  refine add_le_add ?_ (polynomial_chain Z hd t₀ hD h₀ hA hv N hn hN hnets)
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (second_nn _)]
  have h := convex_power (by norm_num : (1:ℝ) ≤ 2) (fun x => |Z t₀ x|) (fun _ => abs_nonneg _)
  simpa only [second,Real.rpow_two,sq_abs] using h

end SomeBounds.Decoupling.FiniteOrder
