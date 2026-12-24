import SomeBounds.Discrepancy.DonskerHereditary
import SomeBounds.Discrepancy.DonskerWalkLinks

/-!
# Hereditary discrepancy with two auxiliary sums

The chains are still charged to the original sample. Contracting all
rows coordinatewise can only decrease their costs. In a partial round,
the two extra rows join the coarse family. In the last round the
balanced walk controls them on its entire support.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal
open DonskerEmpiricalProcess (IID Donsker)
open MendelsonPartialColoring.Links
namespace SomeBounds.Discrepancy.DonskerColoring

variable {A : Type*} {n : ℕ} {v : A → Vec n} {B : Vec n} {s : ℕ} {b : ℝ}
variable {α : Fin n → ℝ} {u : Bool → Vec n}

def Weights (α : Fin n → ℝ) := ∀ i, α i ∈ Set.Icc (0:ℝ) 1
def Allowed (α : Fin n → ℝ) (u : Bool → Vec n) :=
  Weights α ∧ ∀ k i, |u k i| ≤ 1

def scaleRow (α : Fin n → ℝ) (x : Vec n) : Vec n := WithLp.toLp 2 fun i => α i * x i
def scaleRows (α : Fin n → ℝ) (v : A → Vec n) (a : A) := scaleRow α (v a)

private lemma shrink (ha : Weights α) (i : Fin n) (x : ℝ) : |α i * x| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg (ha i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha i).2

lemma dist_scale (ha : Weights α) (x y : Vec n) :
    dist (scaleRow α x) (scaleRow α y) ≤ dist x y := by
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  simp only [Real.dist_eq,scaleRow,WithLp.ofLp_toLp,← mul_sub]
  exact pow_le_pow_left₀ (abs_nonneg _) (shrink ha i _) 2

def Chain.scale (c : Chain v s b) (ha : Weights α) : Chain (scaleRows α v) s b where
  nodes k := (c.nodes k).image (scaleRow α)
  mem k _ hz := by
    obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hz
    obtain ⟨a,rfl⟩ := c.mem k z hz₀
    exact ⟨a,rfl⟩
  size k := card_image_le.trans (c.size k)
  root hs := by
    obtain ⟨z,hz⟩ := card_eq_one.mp (c.root hs)
    simp [hz]
  p k a := scaleRow α (c.p k a)
  approx k a := mem_image_of_mem _ (c.approx k a)
  cost a N := (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (dist_scale ha (v a) (c.p k a)) (w_pos (s+k)).le).trans (c.cost a N)

theorem gamma_scale_le [Nonempty A] (hB : ∀ a i, |v a i| ≤ B i) (ha : Weights α) (s : ℕ) :
    gamma (scaleRows α v) s ≤ gamma v s := by
  apply le_csInf (costs_nonempty (bounded_image hB) s)
  rintro b ⟨hb,⟨c⟩⟩
  exact gamma_le hb (c.scale ha)

namespace Balanced

private lemma aux_rad (hu : ∀ k i, |u k i| ≤ 1) (I : Finset (Fin n)) (k : Bool) :
    rad I (u k) ≤ √(I.card:ℝ) := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i ∈ I, (1:ℝ)^2 := sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu k i) 2
    _ = _ := by simp

private def toll (k : ℕ) : ℝ := √(k:ℝ) * exp (-√(k:ℝ))

/-- At most four is spent on the last signs. In a round of size k the
charge is at most 6/k. Moving to j ≤ 3k/4 frees at least that much. -/
private def reserve (k : ℕ) : ℝ := if k < 18 then 4 else 5 - 18/(k:ℝ)

private lemma reserve_min (k : ℕ) : 4 ≤ reserve k := by
  unfold reserve
  split_ifs with hk
  · exact le_rfl
  have h : (18:ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
  linarith [(div_le_one (by linarith : (0:ℝ) < k)).mpr h]

private lemma reserve_max (k : ℕ) : reserve k ≤ 5 := by
  unfold reserve
  split
  · norm_num
  exact sub_le_self _ (by positivity)

private lemma pay {k j : ℕ} (hk : 24 ≤ k) (hj : 4*j ≤ 3*k) :
    toll k + reserve j ≤ reserve k := by
  have hk' : (24:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hcost : toll k ≤ 6/(k:ℝ) := by
    unfold toll
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp]
    have h := pow_div_factorial_le_exp _ (sqrt_nonneg (k:ℝ)) 3
    rw [pow_succ,sq_sqrt hp.le] at h
    norm_num [Nat.factorial] at h
    linarith
  have heq : 24/(k:ℝ) = 6/k + 18/k := by ring
  unfold reserve
  rw [ite_eq_right (show ¬ k < 18 by omega)]
  split_ifs with hz
  · linarith [(div_le_one hp).mpr hk']
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h : 4*(j:ℝ) ≤ 3*k := by exact_mod_cast hj
  have h' : 24/(k:ℝ) ≤ 18/(j:ℝ) := by
    rw [div_le_div_iff₀ hp hjp]
    linarith
  linarith

section
variable (c : Chain v s b)
include c

private lemma finish (hu : ∀ k i, |u k i| ≤ 1) (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ} (I : Finset (Fin n))
    (hi : (I.card:ℝ) ≤ ρ*n) :
    ∃ e, (∀ k, |signed I e (u k)| ≤ 4) ∧ ∀ a, |signed I e (v a)| ≤ 16*w s*small B ρ + 48*b := by
  obtain ⟨e,hh,he⟩ := balanced_links I u hu _ c.links_size
  refine ⟨e,hh,c.telescope I e _ (fun z hz => ?_) (fun k a =>
    (he _ _ (c.link_mem k a)).trans (mul_le_mul_of_nonneg_left (rad_le _ _)
      (by have := w_pos (s+k+1); positivity)))⟩
  exact (he s z (by simpa [Chain.links] using hz)).trans
    (mul_le_mul_of_nonneg_left ((c.root_dom hB hz I).trans (small_ge B ρ hi))
      (by have := w_pos s; positivity))

private lemma round (hu : ∀ k i, |u k i| ≤ 1) (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ} (I : Finset (Fin n))
    (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n) (hi : ρ*n < (I.card:ℝ)) :
    ∃ R ⊆ I, 4*R.card ≤ 3*I.card ∧ ∃ e,
      (∀ k, |signed (I \ R) e (u k)| ≤ toll I.card) ∧ ∀ a,
      |signed (I \ R) e (v a)| ≤ exp (-√(ρ*n)) * ‖B‖ + 48*b := by
  have hk : 384 ≤ I.card := by
    have hp : 2 ≤ (cap (s+2):ℝ) := by exact_mod_cast cap_two (s+2)
    have : (384:ℝ) ≤ I.card := by linarith
    exact_mod_cast this
  let T := insert (u false) (insert (u true) (c.nodes 0))
  have hT : 1048576 * (T.card:ℝ)^2 ≤ I.card := by
    have hl : T.card ≤ cap (s+1) := by
      have h1 : T.card ≤ (insert (u true) (c.nodes 0)).card + 1 := card_insert_le _ _
      have h2 := card_insert_le (u true) (c.nodes 0)
      have h3 : (c.nodes 0).card ≤ cap s := c.size 0
      have h4 := cap_two s
      have h5 := cap_growth s
      omega
    have ht : (T.card:ℝ)^2 ≤ (cap (s+2):ℝ) := by
      rw [show s+2 = (s+1)+1 by rfl, cap_step, sq]
      exact_mod_cast Nat.mul_le_mul hl hl
    linarith
  obtain ⟨R,hR,_,hr,e,h0,he⟩ := partial_links I T _ hk hT c.links_size
  refine ⟨R,hR,hr,e,fun k => ?_,c.telescope _ e _ (fun z hz => ?_) ?_⟩
  · unfold toll
    rw [mul_comm]
    exact (h0 (u k) (by cases k <;> simp [T])).trans
      (mul_le_mul_of_nonneg_left (aux_rad hu I k) (exp_pos _).le)
  · exact (h0 z (by simp [T,hz])).trans (mul_le_mul
      (exp_le_exp.mpr (neg_le_neg (sqrt_le_sqrt hi.le)))
      ((c.root_dom hB hz I).trans (rad_le I B)) (rad_nn _ _) (exp_pos _).le)
  · intro k a
    apply (he _ _ (c.link_mem k a)).trans
    apply mul_le_mul_of_nonneg_left _ (by have := w_pos (s+k+1); positivity)
    exact rad_le _ _

end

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

private lemma iterate {aux : Bool → Vec n} {u d t : ℝ} (hu₀ : 24 ≤ u) (hd : 0 ≤ d)
    (last : ∀ I : Finset (Fin n), (I.card:ℝ) ≤ u → ∃ e,
      (∀ k, |signed I e (aux k)| ≤ 4) ∧ ∀ a, |signed I e (v a)| ≤ t)
    (next : ∀ I : Finset (Fin n), u < I.card → ∃ R ⊆ I, 4*R.card ≤ 3*I.card ∧
      ∃ e, (∀ k, |signed (I \ R) e (aux k)| ≤ toll I.card) ∧ ∀ a, |signed (I \ R) e (v a)| ≤ d) (I : Finset (Fin n)) :
    ∃ e, (∀ k, |signed I e (aux k)| ≤ reserve I.card) ∧
      ∀ a, |signed I e (v a)| ≤ steps u I.card * d + t := by
  have hu : 0 < u := by linarith
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases le_or_gt (I.card:ℝ) u with hlo | hhi
    · obtain ⟨e,he₀,he⟩ := last I hlo
      exact ⟨e,fun k => (he₀ k).trans (reserve_min _),
        fun a => (he a).trans (le_add_of_nonneg_left (mul_nonneg (steps_nn hu _) hd))⟩
    obtain ⟨R,hR,hr,e,he₀,he⟩ := next I hhi
    have hp : 24 ≤ I.card := by exact_mod_cast (hu₀.trans hhi.le)
    obtain ⟨g,hg₀,hg⟩ := ih R ⟨hR,fun h => by have := card_le_card h; omega⟩
    let c i := if i ∈ R then g i else e i
    have eq (x : Vec n) : signed I c x = signed (I \ R) e x + signed R g x := by
      unfold signed
      rw [← sum_sdiff hR (f := fun i => (if c i then (1:ℝ) else -1) * x i)]
      congr 1
      · exact sum_congr rfl fun i hi => by simp [c,(mem_sdiff.mp hi).2]
      · exact sum_congr rfl fun i hi => by simp [c,hi]
    refine ⟨c,fun k => ?_,fun a => ?_⟩
    · rw [eq]
      exact (abs_add_le _ _).trans ((add_le_add (he₀ k) (hg₀ k)).trans (pay hp hr))
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    linarith only [he a,hg a,mul_le_mul_of_nonneg_right (steps_drop hu hhi hr) hd]

private lemma fixed_chains (hu₀ : ∀ k i, |u k i| ≤ 1) (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1) (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n)
    {t : ℕ} {a b : ℝ} (ca : Chain v s a) (cb : Chain v t b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (I : Finset (Fin n)) :
    ∃ e, (∀ k, |signed I e (u k)| ≤ 5) ∧ ∀ i, |signed I e (v i)| ≤ budget n ρ ‖B‖ a (w t * small B ρ) b := by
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
  have hu' : 24 ≤ ρ*n := by
    have : (2:ℝ) ≤ cap (s+2) := by exact_mod_cast cap_two (s+2)
    linarith
  obtain ⟨e,he₀,he⟩ := iterate (v := v) (aux := u) hu' hd (fun J hJ => finish cb hu₀ hB J hJ)
    (fun J hJ => round ca hu₀ hB J hn hJ) I
  refine ⟨e,fun k => (he₀ k).trans (reserve_max _),fun i => (he i).trans ?_⟩
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hsteps hd,
    show 0 ≤ (1+log (1/ρ)) * (exp (-√(ρ*n)) * ‖B‖) by positivity,
    show 0 ≤ w t * small B ρ from mul_nonneg (w_pos _).le hsm,hb]

private lemma pass_inf {t : ℕ} (hn : (costs v t).Nonempty) (I : Finset (Fin n))
    {x : A → Vec n} (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ b ∈ costs v t, ∃ e, (∀ k, |signed I e (u k)| ≤ 5) ∧
      ∀ a, |signed I e (x a)| ≤ g b) :
    ∃ e, (∀ k, |signed I e (u k)| ≤ 5) ∧ ∀ a, |signed I e (x a)| ≤ g (gamma v t) := by
  let E := {e : Fin n → Bool // ∀ k, |signed I e (u k)| ≤ 5}
  let S : Set ℝ := ⋃ e : E, ⋂ a : A, {b | |signed I e.val (x a)| ≤ g b}
  have closed : IsClosed S := isClosed_iUnion_of_finite fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const hg
  have sub : costs v t ⊆ S := by
    intro y hy
    obtain ⟨e,hu,he⟩ := h y hy
    exact Set.mem_iUnion.mpr ⟨⟨e,hu⟩,Set.mem_iInter.mpr he⟩
  have hcl : gamma v t ∈ S :=
    closure_minimal sub closed (csInf_mem_closure hn ⟨0,fun _ h => h.1⟩)
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp hcl
  exact ⟨e.val,e.property,Set.mem_iInter.mp he⟩

end Balanced

/-- The envelope and both chaining costs are those of v before weighting.
One coloring controls every function and both auxiliary rows. -/
theorem weighted_finite (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n) (t : ℕ) :
    ∀ I : Finset (Fin n), ∀ α u, Allowed α u → ∃ e,
      (∀ a, |signed I e (scaleRows α v a)| ≤
        budget n ρ ‖B‖ (gamma v s) (w t * small B ρ) (gamma v t)) ∧
      ∀ k, |signed I e (u k)| ≤ 5 := by
  intro I α u hu
  rcases isEmpty_or_nonempty A with h | h
  · obtain ⟨e,he,_⟩ := balanced_links I u hu.2 (fun _ => ∅) (by simp)
    exact ⟨e,fun a => isEmptyElim a,fun k => (he k).trans (by norm_num)⟩
  have hx (a i) : |scaleRows α v a i| ≤ B i :=
    (shrink hu.1 i (v a i)).trans (hB a i)
  suffices ∃ e, (∀ k, |signed I e (u k)| ≤ 5) ∧ ∀ a, |signed I e (scaleRows α v a)| ≤
      budget n ρ ‖B‖ (gamma v s) (w t * small B ρ) (gamma v t) by
    obtain ⟨e,h1,h2⟩ := this
    exact ⟨e,h2,h1⟩
  refine Balanced.pass_inf (costs_nonempty (bounded_image hB) s) I
    (fun a => budget n ρ ‖B‖ a (w t * small B ρ) (gamma v t))
    (by unfold budget; fun_prop) ?_
  rintro a ⟨ha,⟨ca⟩⟩
  refine Balanced.pass_inf (costs_nonempty (bounded_image hB) t) I
    (budget n ρ ‖B‖ a (w t * small B ρ)) (by unfold budget; fun_prop) ?_
  rintro b ⟨hb,⟨cb⟩⟩
  exact Balanced.fixed_chains hu.2 hx hρ hρ' hn (ca.scale hu.1) (cb.scale hu.1) ha hb I

end SomeBounds.Discrepancy.DonskerColoring
