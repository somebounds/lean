import SomeBounds.Discrepancy.DonskerChains
import SomeBounds.Chaining.GenericChaining.Tail

/-!
# Population nets for the countable discrepancy bound

Mendelson, arXiv:1104.1508v1, Definitions 2.4–2.5 and the proof on pp. 30–34.
Each start has its own admissible sequence. At level j we take the starting
nodes for j, and all edges into j from earlier starts. A tag distinguishes
a node from a difference, including a difference whose evaluations happen
to equal a node. Their combined cardinality is at most 2^(2^(j+1)).

An arbitrary pseudometric image g can control the increments. For the
population version g is the map into L². Countability will be used only
to intersect almost sure convergence events for the sampled evaluations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open MendelsonPartialColoring.Links GenericChaining
open scoped ENNReal Classical

namespace SomeBounds.Discrepancy.Mendelson

variable {A G E Ω : Type*} [PseudoMetricSpace G] {g : A → G}

/-- Nets and representatives at their original levels. Lower levels cost
nothing when the start is positive. -/
structure Nets (A : Type*) where
  nodes : ℕ → Finset A
  size : ∀ j, (nodes j).card ≤ cap j
  root : (nodes 0).card = 1
  p : ℕ → A → A
  mem : ∀ j a, p j a ∈ nodes j

def Cost (g : A → G) (c : Nets A) (s : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ a N, ∑ i ∈ range N, w (s+i) * dist (g a) (g (c.p (s+i) a)) ≤ b

variable {s : ℕ} {c : Nets A} {b L : ℝ}

/-- Using the upper endpoint's weight gives the factor 3. -/
lemma Cost.edges (hc : Cost g c s b) (a : A) (N : ℕ) (hL : 0 ≤ L) :
    ∑ i ∈ range N, w (s+i+1) * (L * dist (g (c.p (s+i+1) a)) (g (c.p (s+i) a))) ≤
      3 * L * b := by
  let u i := w (s+i) * dist (g a) (g (c.p (s+i) a))
  have h (i : ℕ) : w (s+i+1) * dist (g (c.p (s+i+1) a)) (g (c.p (s+i) a)) ≤
      u (i+1) + 2 * u i := by
    have hw : w (s+i+1) ≤ 2 * w (s+i) := (weight_step _).2
    have ht := dist_triangle_left (g (c.p (s+i+1) a)) (g (c.p (s+i) a)) (g a)
    unfold u
    rw [← Nat.add_assoc s i 1]
    linarith only [mul_le_mul_of_nonneg_left ht (w_pos (s+i+1)).le,
      mul_le_mul_of_nonneg_right hw (dist_nonneg (x := g a) (y := g (c.p (s+i) a)))]
  have h0 : 0 ≤ u 0 := mul_nonneg (w_pos _).le dist_nonneg
  have ht : ∑ i ∈ range (N+1), u i ≤ b := hc.2 a _
  rw [sum_range_succ'] at ht
  have hz : ∑ i ∈ range N, u i ≤ b := hc.2 a _
  refine le_trans (sum_le_sum (g := fun i => L * (u (i+1) + 2 * u i))
    fun i _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h i) hL) ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ht hL, mul_nonneg hL h0,
    mul_le_mul_of_nonneg_left hz hL]

/-- The second entry is absent precisely for a starting node. -/
abbrev Tag (A : Type*) := A × Option A

def labels (c : ℕ → Nets A) (j : ℕ) : Finset (Tag A) :=
  ((c j).nodes j).image (fun a => (a, none)) ∪
    (range j).biUnion (fun s =>
      (((c s).nodes j) ×ˢ ((c s).nodes (j-1))).image (fun p => (p.1, some p.2)))

private lemma cap_room (i : ℕ) : i + 2 ≤ cap i := by
  induction i with
  | zero => exact cap_two _
  | succ i ih => have := cap_growth i; omega

lemma labels_card (c : ℕ → Nets A) (j : ℕ) : (labels c j).card ≤ cap (j+1) := by
  unfold labels
  refine card_union_le _ _ |>.trans ((Nat.add_le_add
    (card_image_le.trans ((c j).size j)) (card_biUnion_le.trans
      (sum_le_sum (g := fun _ => cap j * cap (j-1)) fun s _ => ?_))).trans ?_)
  · refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul ((c s).size _) ((c s).size _)
  rw [sum_const, card_range, smul_eq_mul, cap_step j]
  cases j with
  | zero => norm_num [cap]
  | succ i =>
    rw [Nat.add_sub_cancel]
    have hr : 1 + (i+1) * cap i ≤ cap (i+1) := by
      rw [cap_step]
      nlinarith [Nat.mul_le_mul_right (cap i) (cap_room i), cap_two i]
    nlinarith [Nat.mul_le_mul_left (cap (i+1)) hr]

abbrev Label (c : ℕ → Nets A) (j : ℕ) := ↥(labels c j)

def start (c : ℕ → Nets A) (s : ℕ) (a : ↥((c s).nodes s)) : Label c s :=
  ⟨(a.val, none), mem_union_left _ (mem_image_of_mem _ a.property)⟩

def edge (c : ℕ → Nets A) (s : ℕ) (a : A) (i : ℕ) : Label c (s+i+1) :=
  ⟨((c s).p (s+i+1) a, some ((c s).p (s+i) a)),
    mem_union_right _ (mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), by
      rw [Nat.add_sub_cancel]
      exact mem_image.mpr ⟨((c s).p (s+i+1) a, (c s).p (s+i) a),
        mem_product.mpr ⟨(c s).mem (s+i+1) a, (c s).mem (s+i) a⟩, rfl⟩⟩)⟩

def path (c : ℕ → Nets A) (s : ℕ) (a : A) (i : ℕ) : Σ j, Label c j :=
  ⟨_, edge c s a i⟩

lemma path_injective (c : ℕ → Nets A) (s : ℕ) (a : A) :
    Function.Injective (path c s a) := by
  intro i j h
  have h' : s+i+1 = s+j+1 := congrArg Sigma.fst h
  omega

def eval (f : A → E → ℝ) (p : Tag A) (x : E) : ℝ :=
  match p.2 with
  | none => f p.1 x
  | some a => f p.1 x - f a x

def scale (g : A → G) (L : ℝ) (R : A → ℝ) (p : Tag A) : ℝ :=
  match p.2 with
  | none => R p.1
  | some a => L * dist (g p.1) (g a)


variable [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure E}
  {f : A → E → ℝ} {R : A → ℝ}

/-- The Orlicz condition includes the zero-scale clause. -/
structure ClassBound (Q : Measure E) (f : A → E → ℝ) (g : A → G) (L : ℝ) (R : A → ℝ) : Prop where
  nonneg : 0 ≤ L
  meas : ∀ a, Measurable (f a)
  node : ∀ a, HasPsi2Bound Q (f a) (R a)
  diff : ∀ a b, HasPsi2Bound Q (fun x => f a x - f b x) (L * dist (g a) (g b))

lemma ClassBound.tag (h : ClassBound Q f g L R) (p : Tag A) :
    Measurable (eval f p) ∧ HasPsi2Bound Q (eval f p) (scale g L R p) := by
  rcases p with ⟨a, _ | b⟩
  · exact ⟨h.meas a, h.node a⟩
  · exact ⟨(h.meas a).sub (h.meas b), h.diff a b⟩

lemma psi_comp {u : E → ℝ} {Z : Ω → E} {r : ℝ} (hu : HasPsi2Bound Q u r)
    (hz : MeasurePreserving Z P Q) : HasPsi2Bound P (fun ω => u (Z ω)) r := by
  refine ⟨hu.1, fun hr => hz.quasiMeasurePreserving.ae (hu.2.1 hr), fun hr => ?_⟩
  obtain ⟨hi, hb⟩ := hu.2.2 hr
  refine ⟨(hz.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  have hm := hi.aestronglyMeasurable
  rw [← hz.map_eq] at hm hb
  rw [integral_map hz.measurable.aemeasurable hm] at hb
  exact hb

/-- At the sampled points the approximation errors tend to zero almost
surely. Use Borel–Cantelli on the errors themselves at threshold w_j times
their scale. No independence in j or unspecified pointwise version is needed. -/
lemma Cost.ae_eval [IsProbabilityMeasure Q] (hc : Cost g c s b)
    (h : ClassBound Q f g L R) (a : A) :
    ∀ᵐ x ∂Q, Tendsto (fun i => f (c.p (s+i) a) x) atTop (𝓝 (f a x)) := by
  let r i := w (s+i) * dist (g a) (g (c.p (s+i) a))
  have hs : Summable r := summable_of_sum_range_le
    (fun i => mul_nonneg (w_pos _).le dist_nonneg) (hc.2 a)
  let bad (i : ℕ) := {x | L * r i < |f a x - f (c.p (s+i) a) x|}
  have he (i : ℕ) : Q.real (bad i) ≤ 2 * exp (-(i : ℝ)) := by
    have ht := (h.diff a (c.p (s+i) a)).scaled (w_pos (s+i)).le
    rw [w_sq, mul_left_comm (w (s+i))] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
    exact_mod_cast (show i ≤ 2 ^ (s+i) by have := Nat.lt_two_pow_self (n := s+i); omega)
  have hf : (∑' i, Q (bad i)) ≠ ⊤ := by
    have hq : (∑' i, Q (bad i)) ≤ ENNReal.ofReal (∑' i : ℕ, 2 * exp (-(i : ℝ))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (summable_exp_neg_nat.mul_left _)]
      exact tsum_le_tsum fun i =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top Q _) (by positivity)).mpr (he i)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq
  filter_upwards [ae_eventually_notMem hf] with x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hm : Tendsto (fun i => L * r i) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.const_mul L
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hm
  filter_upwards [hx] with i hi
  rw [dist_comm, Real.dist_eq]
  exact not_lt.mp hi

end SomeBounds.Discrepancy.Mendelson
