import SomeBounds.Discrepancy.MendelsonAssembly
import SomeBounds.Discrepancy.MendelsonNets
import SomeBounds.Discrepancy.AdaptiveCosts

/-!
# The countable population-chain estimate

Mendelson, arXiv:1104.1508v1, pp. 30–34, with a direct restricted-link
estimate in place of Section 4. For each confidence parameter the same event
serves every starting level and every nonempty subset. Starting nodes and
proper increments have distinct tags. The estimate is for raw absolute signed
sums. Its radius is a bound on the individual Orlicz scales, and its distance
is any population metric controlling the increment scales. No centering,
Gaussian continuity equivalence or extension to an uncountable class is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open MendelsonPartialColoring.Links GenericChaining
open SomeBounds.Discrepancy.DonskerColoring (signed_sub continuous_signed)
open scoped ENNReal Classical

namespace SomeBounds.Discrepancy.Mendelson
variable {A G E Ω : Type*} [PseudoMetricSpace G] {k : ℕ}
  {f : A → E → ℝ} {g : A → G} {L D R : ℝ} {r : A → ℝ}

def rows (f : A → E → ℝ) (x : Fin k → E) (a : A) : Vec k :=
  WithLp.toLp 2 fun i => f a (x i)

def Signs (v : A → Vec k) (I : Finset (Fin k)) (b : ℝ) : Prop :=
  ∃ e : Fin k → Bool, ∀ a, |signed I e (v a)| ≤ b

lemma Signs.mono {v : A → Vec k} {I : Finset (Fin k)} {a b : ℝ}
    (h : Signs v I a) (hab : a ≤ b) : Signs v I b := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun z => (he z).trans hab⟩

def bound (k n s : ℕ) (D R L b : ℝ) : ℝ :=
  coarse k s D R + 16 * (D * (3 * L * b) * rate k n)

lemma bound_mono {b b' : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hb : b ≤ b') (k n s : ℕ) :
    bound k n s D R L b ≤ bound k n s D R L b' := by
  unfold bound rate
  gcongr

def vec (f : A → E → ℝ) (x : Fin k → E) (c : ℕ → Nets A) (j : ℕ)
    (p : Label c j) : Vec k := WithLp.toLp 2 fun i => eval f p.val (x i)

def scales (g : A → G) (L : ℝ) (r : A → ℝ) (c : ℕ → Nets A) (j : ℕ)
    (p : Label c j) := scale g L r p.val

lemma labels_size (c : ℕ → Nets A) (j : ℕ) : Fintype.card (Label c j) ≤ cap (j+1) := by
  change Fintype.card ↥(labels c j) ≤ cap (j+1)
  rw [Fintype.card_coe]
  exact labels_card c j

/-- Telescope with the signs already fixed, then take the limit at the
finitely many sampled points. -/
theorem chain_signs {x : Fin k → E} {c : ℕ → Nets A} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hr : ∀ a, r a ≤ R)
    (ha : Adaptive (vec f x c) (scales g L r c) D)
    {s : ℕ} {b : ℝ} (hc : Cost g (c s) s b)
    (hlim : ∀ a i, Tendsto (fun n => f ((c s).p (s+n) a) (x i)) atTop (𝓝 (f a (x i))))
    (I : Finset (Fin k)) (hi : 1 ≤ I.card) :
    Signs (rows f x) I (bound k I.card s D R L b) := by
  let T := univ.image (start c s)
  have hT : T.card ≤ cap s := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_coe]
    exact (c s).size s
  have hroot (z : Label c s) (hz : z ∈ T) : scales g L r c s z ≤ R := by
    obtain ⟨u, -, rfl⟩ := mem_image.mp hz
    exact hr u.val
  obtain ⟨e, he, hf⟩ := assemble hD hR (labels_size c) ha s T hT hroot I hi
  refine ⟨e, fun a => ?_⟩
  let u (i : ℕ) := rows f x ((c s).p (s+i) a)
  have h0 : |signed I e (u 0)| ≤ coarse k s D R :=
    he _ (mem_image_of_mem _ (mem_univ (⟨_, (c s).mem s a⟩ : ↥((c s).nodes s))))
  have ht : Tendsto u atTop (𝓝 (rows f x a)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).tendsto _).comp
      (tendsto_pi_nhds.mpr (hlim a))
  apply le_of_tendsto (((continuous_signed I e).tendsto _).comp ht)
  refine Eventually.of_forall fun N => ?_
  let B := (range N).image (path c s a)
  have hb : (∑ p ∈ B, w p.1 * scales g L r c p.1 p.2) ≤ 3 * L * b := by
    unfold B
    rw [sum_image (path_injective c s a).injOn]
    exact hc.edges a N hL
  have hsum := hf B _ (by have := hc.1; positivity) hb
  unfold B at hsum
  rw [sum_image (path_injective c s a).injOn] at hsum
  have heq (i : ℕ) : vec f x c (path c s a i).1 (path c s a i).2 = u (i+1) - u i := by
    ext l
    rfl
  simp_rw [heq, signed_sub] at hsum
  have hd := (abs_sum_le_sum_abs _ _).trans hsum
  rw [sum_range_sub (fun i => signed I e (u i))] at hd
  change |signed I e (u N)| ≤ _
  exact (by simpa only [sub_add_cancel] using
    abs_add_le (signed I e (u N) - signed I e (u 0)) (signed I e (u 0)) :
    |signed I e (u N)| ≤ |signed I e (u N) - signed I e (u 0)| + |signed I e (u 0)|).trans
    ((add_le_add hd h0).trans_eq (add_comm _ _))

variable [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Fin k → Ω → E} {t : ℝ}

/-- One event controls every starting level, even when each level has
its own near-optimal population chain. The confidence parameter is t. -/
theorem countable_of_nets [Countable A]
    (h : ClassBound Q f g L r) (hR : 0 ≤ R) (hr : ∀ a, r a ≤ R)
    (hind : iIndepFun X P) (hx : ∀ i, MeasurePreserving (X i) P Q)
    {c : ℕ → Nets A} {b : ℕ → ℝ} (hc : ∀ s, Cost g (c s) s (b s)) (ht : 0 ≤ t) :
    P.real {ω | ¬ ∀ s (I : Finset (Fin k)), 1 ≤ I.card →
      Signs (rows f (fun i => X i ω)) I (bound k I.card s (72 * (1 + √t)) R L (b s))} ≤
      exp (-t) := by
  let Y (j : ℕ) (p : Label c j) (i : Fin k) (ω : Ω) := eval f p.val (X i ω)
  have hi (j : ℕ) (p : Label c j) : iIndepFun (Y j p) P :=
    hind.comp (fun _ => eval f p.val) (fun _ => (h.tag p.val).1)
  have hm (j : ℕ) (p : Label c j) (i : Fin k) : Measurable (Y j p i) :=
    (h.tag p.val).1.comp (hx i).measurable
  have hp (j : ℕ) (p : Label c j) (i : Fin k) :
      HasPsi2Bound P (Y j p i) (scales g L r c j p) := psi_comp (h.tag p.val).2 (hx i)
  obtain ⟨F, hF, hgood⟩ := adaptive_costs_tail (Label c) Y (scales g L r c)
    (labels_size c) hi hm hp ht
  have hlim : ∀ᵐ ω ∂P, ∀ s a i,
      Tendsto (fun n => f ((c s).p (s+n) a) (X i ω)) atTop (𝓝 (f a (X i ω))) :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun a => ae_all_iff.mpr fun i =>
      (hx i).quasiMeasurePreserving.ae ((hc s).ae_eval h a)
  refine (ENNReal.toReal_mono (measure_ne_top P F) (measure_mono_ae ?_)).trans hF
  filter_upwards [hlim] with ω hω
  intro hbad
  by_contra hf
  have ha : Adaptive (vec f (fun i => X i ω) c) (scales g L r c) (72 * (1 + √t)) := by
    intro n U S B hpos hdec hB hw
    exact hgood ω hf n U (fun _ => S) B hpos hdec hB (fun _ _ => hw)
  exact hbad fun s I hI => chain_signs (by positivity) h.nonneg hR hr ha (hc s) (hω s) I hI

end SomeBounds.Discrepancy.Mendelson
