import SomeBounds.Discrepancy.DonskerLinks

/-!
# Two resolutions for hereditary discrepancy

Use the full-sample Euclidean metric for every chain. A row is scaled
by the inverse sample square root before applying the theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal RealInnerProductSpace
open MendelsonPartialColoring.Links

namespace SomeBounds.Discrepancy.DonskerColoring

variable {A : Type*} {n : ℕ} {v : A → Vec n} {B : Vec n} {s : ℕ} {b : ℝ}

lemma cap_mono : Monotone cap := monotone_nat_of_le_succ fun s =>
  le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (cap_growth s)

lemma cap_pos (s : ℕ) : 0 < cap s := by have := cap_two s; omega
lemma w_ge (s : ℕ) : 1 ≤ w s := by
  have h := w_pos s
  nlinarith [w_sq s,show 1 ≤ (2:ℝ)^s from one_le_pow₀ (by norm_num)]

lemma rad_le (I : Finset (Fin n)) (z : Vec n) : rad I z ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => sq_nonneg _)

lemma rad_mono (I : Finset (Fin n)) {x y : Vec n} (h : ∀ i, |x i| ≤ y i) :
    rad I x ≤ rad I y := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Level k represents original resolution s+k. All finite partial
sums are bounded, so a nonsummable chain cannot give cost zero. -/
structure Chain (v : A → Vec n) (s : ℕ) (b : ℝ) where
  nodes : ℕ → Finset (Vec n)
  mem : ∀ k, ∀ x ∈ nodes k, x ∈ Set.range v
  size : ∀ k, (nodes k).card ≤ cap (s+k)
  root : s = 0 → (nodes 0).card = 1
  p : ℕ → A → Vec n
  approx : ∀ k a, p k a ∈ nodes k
  cost : ∀ a N, ∑ k ∈ range N, w (s+k) * dist (v a) (p k a) ≤ b

def costs (v : A → Vec n) (s : ℕ) : Set ℝ :=
  {b | 0 ≤ b ∧ Nonempty (Chain v s b)}

def gamma (v : A → Vec n) (s : ℕ) := sInf (costs v s)

lemma gamma_le (hb : 0 ≤ b) (p : Chain v s b) : gamma v s ≤ b :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨hb,⟨p⟩⟩

lemma gamma_nn (v : A → Vec n) (s : ℕ) : 0 ≤ gamma v s :=
  Real.sInf_nonneg fun _ h => h.1

def small (B : Vec n) (ρ : ℝ) := sSup (Set.range fun I : Finset (Fin n) =>
  if (I.card:ℝ) ≤ ρ*n then rad I B else 0)

lemma small_ge (B : Vec n) (ρ : ℝ) {I : Finset (Fin n)} (h : (I.card:ℝ) ≤ ρ*n) :
    rad I B ≤ small B ρ := by
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨I,by simp [h]⟩

lemma signed_sub (I : Finset (Fin n)) (e : Fin n → Bool) (x y : Vec n) :
    signed I e (x-y) = signed I e x - signed I e y := by
  simp [signed,mul_sub,sum_sub_distrib]

lemma continuous_signed (I : Finset (Fin n)) (e : Fin n → Bool) :
    Continuous fun z : Vec n => |signed I e z| := by
  unfold signed
  fun_prop

namespace Chain

variable (c : Chain v s b)
include c

lemma converges (a : A) : Tendsto (fun k => c.p k a) atTop (𝓝 (v a)) := by
  have h := summable_of_sum_range_le
    (f := fun k => w (s+k) * dist (v a) (c.p k a))
    (fun k => mul_nonneg (w_pos _).le dist_nonneg) (c.cost a)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h.tendsto_atTop_zero
  rw [dist_comm (c.p k a)]
  exact le_mul_of_one_le_left dist_nonneg (w_ge _)

lemma telescope (I : Finset (Fin n)) (e : Fin n → Bool) (d : ℝ)
    (first : ∀ z ∈ c.nodes 0, |signed I e z| ≤ d)
    (later : ∀ k a, |signed I e (c.p (k+1) a - c.p k a)| ≤
      16 * w (s+k+1) * ‖c.p (k+1) a - c.p k a‖) (a : A) :
    |signed I e (v a)| ≤ d + 48*b := by
  let q k := signed I e (c.p k a)
  let r k := w (s+k) * dist (v a) (c.p k a)
  have step (k : ℕ) : |q (k+1) - q k| ≤ 16*r (k+1) + 32*r k := by
    have h := later k a
    rw [signed_sub, ← dist_eq_norm] at h
    refine h.trans ?_
    have ht := dist_triangle_left (c.p (k+1) a) (c.p k a) (v a)
    have hw := w_pos (s+k)
    have hw' : w (s+k+1) ≤ 2 * w (s+k) := by
      rw [w_step,mul_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) hw.le
    unfold r
    rw [← Nat.add_assoc s k 1]
    linarith only [mul_le_mul_of_nonneg_left ht (w_pos (s+k+1)).le,
      mul_le_mul_of_nonneg_right hw' (dist_nonneg (x := v a) (y := c.p k a))]
  have lim := ((continuous_signed I e).tendsto _).comp (c.converges a)
  refine le_of_tendsto lim (Eventually.of_forall fun N => ?_)
  change |q N| ≤ _
  have bound := (sum_le_sum fun k (_ : k ∈ range N) => step k)
  have absSum := (abs_sum_le_sum_abs _ _).trans bound
  rw [sum_range_sub, sum_add_distrib, ← mul_sum, ← mul_sum] at absSum
  have hb₁ : ∑ k ∈ range N, r (k+1) ≤ b := by
    have ht : ∑ i ∈ range (N+1), r i ≤ b := c.cost a _
    rw [sum_range_succ'] at ht
    have hr : 0 ≤ r 0 := mul_nonneg (w_pos _).le dist_nonneg
    linarith
  have hb₂ : ∑ k ∈ range N, r k ≤ b := c.cost a _
  have hq : |q 0| ≤ d := first _ (c.approx 0 a)
  have tri : |q N| ≤ |q N - q 0| + |q 0| := by
    simpa only [sub_add_cancel] using abs_add_le (q N-q 0) (q 0)
  linarith

end Chain

namespace Chain

variable (c : Chain v s b)

/-- All possible increments, including the jump from zero at s. -/
def links (j : ℕ) : Finset (Vec n) :=
  if s < j then
    (c.nodes (j-s) ×ˢ c.nodes (j-s-1)).image (fun p => p.1 - p.2)
  else if j = s then c.nodes 0 else ∅

lemma links_size (j : ℕ) : (c.links j).card ≤ cap (j+1) := by
  rw [links]
  split_ifs with h h'
  · refine card_image_le.trans ?_
    rw [card_product, cap_step]
    exact Nat.mul_le_mul ((c.size _).trans (cap_mono (by omega)))
      ((c.size _).trans (cap_mono (by omega)))
  · exact (c.size _).trans (cap_mono (by omega))
  · simp

lemma link_mem (k : ℕ) (a : A) :
    c.p (k+1) a - c.p k a ∈ c.links (s+k+1) := by
  simp only [links,show s < s+k+1 by omega, ↓reduceIte,show s+k+1-s = k+1 by omega, Nat.add_sub_cancel]
  exact mem_image.mpr ⟨(c.p (k+1) a,c.p k a),mem_product.mpr ⟨c.approx (k+1) a,c.approx k a⟩,rfl⟩

lemma root_dom (hB : ∀ a i, |v a i| ≤ B i) {z : Vec n} (hz : z ∈ c.nodes 0)
    (I : Finset (Fin n)) : rad I z ≤ rad I B := by
  obtain ⟨a,rfl⟩ := c.mem _ _ hz
  exact rad_mono I (hB a)

include c
lemma finish (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ} (I : Finset (Fin n))
    (hi : (I.card:ℝ) ≤ ρ*n) :
    ∃ e, ∀ a, |signed I e (v a)| ≤ 16*w s*small B ρ + 48*b := by
  obtain ⟨e,he⟩ := coin_links I _ c.links_size
  refine ⟨e,c.telescope I e _ (fun z hz => ?_) (fun k a =>
    (he _ _ (c.link_mem k a)).trans (mul_le_mul_of_nonneg_left (rad_le _ _)
      (by have := w_pos (s+k+1); positivity)))⟩
  exact (he s z (by simpa [links] using hz)).trans
    (mul_le_mul_of_nonneg_left ((c.root_dom hB hz I).trans (small_ge B ρ hi))
      (by have := w_pos s; positivity))

lemma round (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ} (I : Finset (Fin n))
    (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n) (hi : ρ*n < (I.card:ℝ)) :
    ∃ R ⊆ I, 4*R.card ≤ 3*I.card ∧ ∃ e, ∀ a,
      |signed (I \ R) e (v a)| ≤ exp (-√(ρ*n)) * ‖B‖ + 48*b := by
  have hk : 384 ≤ I.card := by
    have hp : 2 ≤ (cap (s+2):ℝ) := by exact_mod_cast cap_two (s+2)
    have : (384:ℝ) ≤ I.card := by linarith
    exact_mod_cast this
  have hT : 1048576 * ((c.nodes 0).card:ℝ)^2 ≤ I.card := by
    have hl : (c.nodes 0).card ≤ cap (s+1) := (c.size _).trans (cap_mono (by omega))
    have ht : ((c.nodes 0).card:ℝ)^2 ≤ (cap (s+2):ℝ) := by
      rw [show s+2 = (s+1)+1 by rfl, cap_step, sq]
      exact_mod_cast Nat.mul_le_mul hl hl
    linarith
  obtain ⟨R,hR,_,hr,e,h0,he⟩ := partial_links I (c.nodes 0) _ hk hT c.links_size
  refine ⟨R,hR,hr,e,c.telescope _ e _ (fun z hz => ?_) ?_⟩
  · exact (h0 z hz).trans (mul_le_mul
      (exp_le_exp.mpr (neg_le_neg (sqrt_le_sqrt hi.le)))
      ((c.root_dom hB hz I).trans (rad_le I B)) (rad_nn _ _) (exp_pos _).le)
  · intro k a
    apply (he _ _ (c.link_mem k a)).trans
    apply mul_le_mul_of_nonneg_left _ (by have := w_pos (s+k+1); positivity)
    exact rad_le _ _

end Chain

private def steps (u : ℝ) (k : ℕ) :=
  if u < k then 4 * (1 + log (k/u)) else 0

private lemma steps_nn {u : ℝ} (hu : 0 < u) (k : ℕ) : 0 ≤ steps u k := by
  unfold steps
  split_ifs with h
  · have := log_nonneg ((one_le_div hu).mpr h.le)
    positivity
  · exact le_rfl

private lemma steps_drop {u : ℝ} (hu : 0 < u) {k j : ℕ} (hk : u < k)
    (hj : 4*j ≤ 3*k) : 1 + steps u j ≤ steps u k := by
  have hk' := hu.trans hk
  have h : 4*(j:ℝ) ≤ 3*k := by exact_mod_cast hj
  have ht := log_nonneg ((one_le_div hu).mpr hk.le)
  unfold steps
  split_ifs with hj'
  · have hjp := hu.trans hj'
    have hlog := (log_le_log (div_pos hjp hk')
      (show (j:ℝ)/k ≤ 3/4 by rw [div_le_iff₀ hk']; linarith)).trans
      (log_le_sub_one_of_pos (by norm_num))
    rw [log_div hjp.ne' hk'.ne'] at hlog
    rw [log_div hjp.ne' hu.ne',log_div hk'.ne' hu.ne']
    linarith
  · linarith

private lemma iterate {u d t : ℝ} (hu : 0 < u) (hd : 0 ≤ d)
    (last : ∀ I : Finset (Fin n), (I.card:ℝ) ≤ u → ∃ e, ∀ a, |signed I e (v a)| ≤ t)
    (next : ∀ I : Finset (Fin n), u < I.card → ∃ R ⊆ I, 4*R.card ≤ 3*I.card ∧
      ∃ e, ∀ a, |signed (I \ R) e (v a)| ≤ d) (I : Finset (Fin n)) :
    ∃ e, ∀ a, |signed I e (v a)| ≤ steps u I.card * d + t := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases le_or_gt (I.card:ℝ) u with hlo | hhi
    · obtain ⟨e,he⟩ := last I hlo
      exact ⟨e,fun a => (he a).trans (le_add_of_nonneg_left (mul_nonneg (steps_nn hu _) hd))⟩
    obtain ⟨R,hR,hr,e,he⟩ := next I hhi
    have hp : 0 < I.card := by exact_mod_cast (hu.trans hhi)
    obtain ⟨g,hg⟩ := ih R ⟨hR,fun h => by have := card_le_card h; omega⟩
    let c i := if i ∈ R then g i else e i
    refine ⟨c,fun a => ?_⟩
    have eq : signed I c (v a) = signed (I \ R) e (v a) + signed R g (v a) := by
      unfold signed
      rw [← sum_sdiff hR (f := fun i => (if c i then (1:ℝ) else -1) * v a i)]
      congr 1
      · exact sum_congr rfl fun i hi => by simp [c,(mem_sdiff.mp hi).2]
      · exact sum_congr rfl fun i hi => by simp [c,hi]
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    linarith only [he a,hg a,mul_le_mul_of_nonneg_right (steps_drop hu hhi hr) hd]

/-- The common bound is uniform in the subset and the two chains are
optimized independently. The second resolution may be zero. -/
def budget (n : ℕ) (ρ d a t b : ℝ) :=
  192 * (1 + log (1/ρ)) * (exp (-√(ρ*n)) * d + a) + 192 * (t + b)

lemma fixed_chains (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1) (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n)
    {t : ℕ} {a b : ℝ} (ca : Chain v s a) (cb : Chain v t b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (I : Finset (Fin n)) :
    ∃ e, ∀ i, |signed I e (v i)| ≤ budget n ρ ‖B‖ a (w t * small B ρ) b := by
  have hn' : 0 < (n:ℝ) := by
    have : 0 < (cap (s+2):ℝ) := by exact_mod_cast cap_pos _
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (1/1048576:ℝ)*ρ by positivity) h
    linarith
  have hu := mul_pos hρ hn'
  have hL := log_nonneg ((one_le_div hρ).mpr hρ'.le)
  have hsm : 0 ≤ small B ρ :=
    (rad_nn ∅ B).trans (small_ge B ρ (by simpa using hu.le))
  have hsteps : steps (ρ*n) I.card ≤ 4 * (1 + log (1/ρ)) := by
    unfold steps
    split_ifs with hi
    · have hik : (I.card:ℝ) ≤ n := by exact_mod_cast (show I.card ≤ n by simpa using card_le_univ I)
      have ht : (I.card:ℝ)/(ρ*n) ≤ 1/ρ := by
        rw [div_le_div_iff₀ hu hρ]
        nlinarith
      linarith [log_le_log (div_pos (hu.trans hi) hu) ht]
    · positivity
  have hd : 0 ≤ exp (-√(ρ*n)) * ‖B‖ + 48*a := by positivity
  obtain ⟨e,he⟩ := iterate hu hd (fun J hJ => cb.finish hB J hJ)
    (fun J hJ => ca.round hB J hn hJ) I
  refine ⟨e, fun i => (he i).trans ?_⟩
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hsteps hd,
    show 0 ≤ (1+log (1/ρ)) * (exp (-√(ρ*n)) * ‖B‖) by positivity,
    show 0 ≤ w t * small B ρ from mul_nonneg (w_pos _).le hsm,hb]

private lemma pass_inf {t : ℕ} (hn : (costs v t).Nonempty) (I : Finset (Fin n))
    (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ b ∈ costs v t, ∃ e, ∀ a, |signed I e (v a)| ≤ g b) :
    ∃ e, ∀ a, |signed I e (v a)| ≤ g (gamma v t) := by
  let S : Set ℝ := ⋃ e : Fin n → Bool, ⋂ a : A, {b | |signed I e (v a)| ≤ g b}
  have closed : IsClosed S := isClosed_iUnion_of_finite fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const hg
  have sub : costs v t ⊆ S := by
    intro y hy
    obtain ⟨e,he⟩ := h y hy
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iInter.mpr he⟩
  have hcl : gamma v t ∈ S :=
    closure_minimal sub closed (csInf_mem_closure hn ⟨0,fun _ h => h.1⟩)
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp hcl
  exact ⟨e,Set.mem_iInter.mp he⟩

theorem finite_of_costs (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n) (t : ℕ)
    (hs : (costs v s).Nonempty) (ht : (costs v t).Nonempty) (I : Finset (Fin n)) :
    ∃ e, ∀ i, |signed I e (v i)| ≤
      budget n ρ ‖B‖ (gamma v s) (w t * small B ρ) (gamma v t) := by
  refine pass_inf hs I (fun a => budget n ρ ‖B‖ a (w t * small B ρ) (gamma v t))
    (by unfold budget; fun_prop) ?_
  rintro a ⟨ha,⟨ca⟩⟩
  refine pass_inf ht I (budget n ρ ‖B‖ a (w t * small B ρ))
    (by unfold budget; fun_prop) ?_
  rintro b ⟨hb,⟨cb⟩⟩
  exact fixed_chains hB hρ hρ' hn ca cb ha hb I

end SomeBounds.Discrepancy.DonskerColoring
