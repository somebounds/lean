import SomeBounds.Vendor.SLT.CoveringNumber
import SomeBounds.Chaining.FiniteDudley
import SomeBounds.Discrepancy.MendelsonPartialColoring
import SomeBounds.Gaussian.DualSudakov
import SomeBounds.Stochastic.StoppedClockChaining

/-! # Coverings and packings

Nets use closed balls and may have centers outside the set. Packings use
strict separation. Both cardinalities live in `WithTop ℕ`. -/

noncomputable section
open Set Metric MeasureTheory ProbabilityTheory
namespace SomeBounds.Covering

section Metric
variable {A : Type*} [PseudoMetricSpace A] {s r : Set A} {ε δ : ℝ} {t : Finset A}

abbrev IsENet (t : Finset A) (ε : ℝ) (s : Set A) := _root_.IsENet t ε s
abbrev coveringNumber (ε : ℝ) (s : Set A) := _root_.coveringNumber ε s
abbrev IsPacking (t : Finset A) (ε : ℝ) (s : Set A) := _root_.IsPacking t ε s
abbrev packingNumber (ε : ℝ) (s : Set A) := _root_.packingNumber ε s

/-- Real entropy with the natural-number convention (zero at infinity). -/
def metricEntropy (ε : ℝ) (s : Set A) := Real.log (((coveringNumber ε s).untopD 0 : ℕ) : ℝ)

/-- Extended entropy keeps an infinite covering number infinite. -/
def metricEntropyENNReal (ε : ℝ) (s : Set A) : ENNReal :=
  if coveringNumber ε s = ⊤ then ⊤ else ENNReal.ofReal (metricEntropy ε s)

alias coveringNumber_le_card := _root_.coveringNumber_le_card
alias coveringNumber_anti_eps := _root_.coveringNumber_anti_eps
alias coveringNumber_mono_set := _root_.coveringNumber_mono_set
alias coveringNumber_empty := _root_.coveringNumber_empty
alias coveringNumber_lt_top_of_totallyBounded := _root_.coveringNumber_lt_top_of_totallyBounded
alias exists_optimal_enet := _root_.exists_optimal_enet

theorem isENet_iff : IsENet t ε s ↔ ∀ a ∈ s, ∃ b ∈ t, dist a b ≤ ε :=
  by simp only [IsENet, _root_.IsENet, Set.subset_def, mem_iUnion, exists_prop, mem_closedBall]

theorem coveringNumber_le_iff {n : ℕ} :
    coveringNumber ε s ≤ n ↔ ∃ t : Finset A, IsENet t ε s ∧ t.card ≤ n := by
  refine ⟨fun h => ?_, fun ⟨_, ht, hc⟩ => (coveringNumber_le_card ht).trans
    (WithTop.coe_le_coe.mpr hc)⟩
  let sizes := {k : WithTop ℕ | ∃ t : Finset A, IsENet t ε s ∧ (t.card : WithTop ℕ) = k}
  change sInf sizes ≤ (n : WithTop ℕ) at h
  have hs : sizes.Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at h
  obtain ⟨t, ht, he⟩ := csInf_mem hs
  exact ⟨t, ht, WithTop.coe_le_coe.mp (he.le.trans h)⟩

theorem card_le_packingNumber (h : IsPacking t ε s) :
    (t.card : WithTop ℕ) ≤ packingNumber ε s :=
  le_sSup (s := {k : WithTop ℕ | ∃ u : Finset A, IsPacking u ε s ∧ (u.card : WithTop ℕ) = k})
    ⟨t, h, rfl⟩

theorem packingNumber_le {n : WithTop ℕ}
    (h : ∀ t : Finset A, IsPacking t ε s → (t.card : WithTop ℕ) ≤ n) :
    packingNumber ε s ≤ n := by
  apply sSup_le
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem packingNumber_anti_eps (h : ε ≤ δ) : packingNumber δ s ≤ packingNumber ε s :=
  packingNumber_le fun _ ht =>
    card_le_packingNumber ⟨ht.1, fun _ hx _ hy hxy => h.trans_lt (ht.2 hx hy hxy)⟩

theorem packingNumber_mono_set (h : s ⊆ r) : packingNumber ε s ≤ packingNumber ε r :=
  packingNumber_le fun _ ht => card_le_packingNumber ⟨ht.1.trans h, ht.2⟩

theorem packingNumber_finset_le (t : Finset A) : packingNumber ε (t : Set A) ≤ t.card :=
  packingNumber_le fun _ ht => WithTop.coe_le_coe.mpr
    (Finset.card_le_card (Finset.coe_subset.mp ht.1))

theorem coveringNumber_finset_le (hε : 0 ≤ ε) (t : Finset A) :
    coveringNumber ε (t : Set A) ≤ t.card :=
  coveringNumber_le_card (isENet_iff.mpr fun a ha => ⟨a, ha, by simpa using hε⟩)

/-- An attained maximum whenever the packing sizes are bounded. -/
theorem exists_optimal_packing (h : packingNumber ε s ≠ ⊤) :
    ∃ t : Finset A, IsPacking t ε s ∧ (t.card : WithTop ℕ) = packingNumber ε s := by
  let sizes := {n : ℕ | ∃ t : Finset A, IsPacking t ε s ∧ t.card = n}
  obtain ⟨n, hn⟩ := WithTop.untop_of_lt_top (lt_top_iff_ne_top.mpr h)
  have hb : BddAbove sizes := by
    refine ⟨n, ?_⟩
    rintro _ ⟨_, ht, rfl⟩
    exact WithTop.coe_le_coe.mp ((card_le_packingNumber ht).trans_eq hn)
  have he : sizes.Nonempty := ⟨0, ∅, by simp [IsPacking, _root_.IsPacking]⟩
  obtain ⟨t, ht, hc⟩ := Nat.sSup_mem he hb
  refine ⟨t, ht, le_antisymm (card_le_packingNumber ht) (packingNumber_le ?_)⟩
  exact fun u hu => WithTop.coe_le_coe.mpr ((le_csSup hb ⟨u, hu, rfl⟩).trans_eq hc.symm)

/-- Distinct packing points must be assigned distinct net centers. -/
theorem packingNumber_two_mul_le_coveringNumber :
    packingNumber (2 * ε) s ≤ coveringNumber ε s := by
  apply packingNumber_le
  intro t ht
  apply le_sInf
  rintro _ ⟨c, hc, rfl⟩
  have hex (x : t) : ∃ y : c, dist (x : A) (y : A) ≤ ε := by
    obtain ⟨y, hy, hd⟩ := isENet_iff.mp hc x (ht.1 x.property)
    exact ⟨⟨y, hy⟩, hd⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra h
    have hsep := ht.2 x.property y.property (fun e => h (Subtype.ext e))
    have hx := hf x
    rw [hxy] at hx
    have hy := hf y
    rw [dist_comm] at hy
    linarith [dist_triangle (x : A) (f y : A) (y : A)]
  exact WithTop.coe_le_coe.mpr (by simpa using Fintype.card_le_of_injective f hinj)

theorem coveringNumber_le_packingNumber (hε : 0 ≤ ε) :
    coveringNumber ε s ≤ packingNumber ε s := by
  classical
  by_cases h : packingNumber ε s = ⊤
  · rw [h]; exact le_top
  obtain ⟨t, ht, he⟩ := exists_optimal_packing h
  rw [← he]
  apply coveringNumber_le_card
  apply isENet_of_maximal hε
  intro x hx hxt
  by_contra! hdist
  have hmore : IsPacking (insert x t) ε s := by
    rw [IsPacking, _root_.IsPacking, Finset.coe_insert]
    let : Std.Symm (fun a b : A => ε < dist a b) :=
      ⟨fun a b hab => by rwa [dist_comm]⟩
    exact ⟨insert_subset hx ht.1, pairwise_insert_of_symm.mpr
      ⟨ht.2, fun y hy _ => hdist y hy⟩⟩
  have hle := WithTop.coe_le_coe.mp ((card_le_packingNumber hmore).trans_eq he.symm)
  simp [Finset.card_insert_of_notMem hxt] at hle

end Metric

section Empirical
variable {ι A : Type*} (I : Finset ι) (v : A → ι → ℝ) {t : ℝ}

theorem finiteDudley_packSizes_eq_mendelson (t : ℝ) :
    FiniteDudley.packSizes I v t = MendelsonPartialColoring.packSizes I v t := rfl

theorem finiteDudley_packing_eq_mendelson (t : ℝ) :
    FiniteDudley.packing I v t = MendelsonPartialColoring.packing I v t := rfl

/-- Pull back Euclidean distance on the coordinates in I. Rows that agree
on I may have distinct indices, so this is a pseudometric. -/
@[instance_reducible] def empiricalMetric : PseudoMetricSpace A :=
  PseudoMetricSpace.induced
    (fun a => (WithLp.toLp 2 fun i : I => v a i : EuclideanSpace ℝ I)) inferInstance

theorem empirical_dist (a b : A) :
    letI := empiricalMetric I v
    dist a b = Real.sqrt (FiniteDudley.distSq I v a b) := by
  let x (a : A) : EuclideanSpace ℝ I := WithLp.toLp 2 fun i => v a i
  change dist (x a) (x b) = _
  rw [EuclideanSpace.dist_eq, FiniteDudley.distSq, ← I.sum_attach]
  simp only [x, Real.dist_eq, sq_abs]
  rfl

theorem finiteDudley_isPacking (ht : 0 ≤ t) (S : Finset A) :
    letI := empiricalMetric I v
    IsPacking S t univ ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → t^2 < FiniteDudley.distSq I v a b := by
  let := empiricalMetric I v
  have he (a b : A) : t < dist a b ↔ t^2 < FiniteDudley.distSq I v a b := by
    rw [empirical_dist, Real.lt_sqrt ht]
  exact ⟨fun h a ha b hb hab => (he a b).mp (h.2 ha hb hab),
    fun h => ⟨subset_univ _, fun a ha b hb hab => (he a b).mpr (h a ha b hb hab)⟩⟩

/-- Exact comparison before taking suprema, including unbounded families. -/
theorem finiteDudley_packSizes_le_iff (ht : 0 ≤ t) (n : ℕ) :
    letI := empiricalMetric I v
    packingNumber t (univ : Set A) ≤ n ↔ n ∈ upperBounds (FiniteDudley.packSizes I v t) := by
  let := empiricalMetric I v
  constructor
  · rintro h _ ⟨S, rfl, hS⟩
    exact WithTop.coe_le_coe.mp ((card_le_packingNumber
      ((finiteDudley_isPacking I v ht S).mpr hS)).trans h)
  · intro h
    exact packingNumber_le fun S hS => WithTop.coe_le_coe.mpr
      (h ⟨S, rfl, (finiteDudley_isPacking I v ht S).mp hS⟩)

/-- Natural supremum sends unbounded families to zero, matching `untopD 0`. -/
theorem finiteDudley_packing_bridge (ht : 0 ≤ t) :
    letI := empiricalMetric I v
    FiniteDudley.packing I v t = (packingNumber t (univ : Set A)).untopD 0 := by
  let := empiricalMetric I v
  have he := finiteDudley_packSizes_le_iff I v ht
  unfold FiniteDudley.packing
  by_cases hb : BddAbove (FiniteDudley.packSizes I v t)
  · have hne : (FiniteDudley.packSizes I v t).Nonempty :=
      ⟨0, ∅, rfl, by simp⟩
    have eq : packingNumber t (univ : Set A) = ↑(sSup (FiniteDudley.packSizes I v t)) := by
      apply le_antisymm ((he _).mpr (fun _ h => le_csSup hb h))
      obtain ⟨S, hc, hS⟩ := Nat.sSup_mem hne hb
      rw [← hc]
      exact card_le_packingNumber ((finiteDudley_isPacking I v ht S).mpr hS)
    rw [eq]
    rfl
  · have eq : packingNumber t (univ : Set A) = ⊤ := by
      by_contra hn
      obtain ⟨n, hn⟩ := WithTop.untop_of_lt_top (lt_top_iff_ne_top.mpr hn)
      exact hb ⟨n, (he n).mp hn.le⟩
    rw [eq, Nat.sSup_of_not_bddAbove hb]
    rfl

theorem finiteDudley_isENet (ht : 0 ≤ t) (S : Finset A) :
    letI := empiricalMetric I v
    IsENet S t univ ↔ ∀ a, ∃ b ∈ S, FiniteDudley.distSq I v a b ≤ t^2 := by
  let := empiricalMetric I v
  simp only [isENet_iff, mem_univ, forall_const, empirical_dist, Real.sqrt_le_iff, ht, true_and]

theorem finiteDudley_hasNet_bridge (ht : 0 ≤ t) (n : ℕ) :
    letI := empiricalMetric I v
    FiniteDudley.HasNet (FiniteDudley.distSq I v) (t^2) n ↔
      coveringNumber t (univ : Set A) ≤ n := by
  let := empiricalMetric I v
  rw [coveringNumber_le_iff]
  exact ⟨fun ⟨S, hc, h⟩ => ⟨S, (finiteDudley_isENet I v ht S).mpr h, hc⟩,
    fun ⟨S, h, hc⟩ => ⟨S, hc, (finiteDudley_isENet I v ht S).mp h⟩⟩

end Empirical

/-! ## Dual Sudakov -/

@[instance_reducible] def seminormMetric {ι : Type} (p : Seminorm ℝ (ι → ℝ)) : PseudoMetricSpace (ι → ℝ) :=
  p.toAddGroupSeminorm.toSeminormedAddCommGroup.toPseudoMetricSpace

/-- At half the separation, the dual Sudakov net bounds every packing.
The witness attains the packing number in the seminorm metric. -/
theorem dualSudakov_bridge :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (p : Seminorm ℝ (ι → ℝ)),
      (∀ x, p x = 0 → x = 0) → ∀ ε : ℝ, 0 < ε →
      letI := seminormMetric p
      let B := {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}
      ∃ T : Finset (ι → ℝ), IsPacking T ε B ∧ (T.card : WithTop ℕ) = packingNumber ε B ∧
        ε^2 * Real.log T.card ≤ C^2 *
          (∫ x, p x ∂Measure.pi (fun _ : ι => gaussianReal 0 1))^2 := by
  obtain ⟨C, hC, h⟩ := DualSudakov.dualSudakov
  refine ⟨2*C, by positivity, ?_⟩
  intro ι _ p hp ε hε
  let := seminormMetric p
  let B := {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}
  obtain ⟨S, hS, hb⟩ := h ι p hp (ε/2) (by positivity)
  have hn : @IsENet _ (seminormMetric p) S (ε/2) B := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := hS x hx
    have hxy : x ∈ p.closedBall y (ε/2) := hd
    rw [Seminorm.closedBall_eq_metric] at hxy
    exact mem_iUnion₂.mpr ⟨y, hy, hxy⟩
  have hle : packingNumber ε B ≤ S.card := by
    have hle := (packingNumber_two_mul_le_coveringNumber (ε := ε/2) (s := B)).trans
      (coveringNumber_le_card hn)
    simpa only [mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0)] using hle
  obtain ⟨T, hT, he⟩ := exists_optimal_packing (hle.trans_lt (WithTop.coe_lt_top _)).ne
  refine ⟨T, hT, he, ?_⟩
  have hc : T.card ≤ S.card := WithTop.coe_le_coe.mp (he.le.trans hle)
  have hlog : Real.log T.card ≤ Real.log S.card := by
    by_cases ht : T.card = 0
    · rw [ht, Nat.cast_zero, Real.log_zero]
      rcases Nat.eq_zero_or_pos S.card with hs | hs
      · simp [hs]
      exact Real.log_nonneg (by exact_mod_cast hs)
    exact Real.log_le_log (by positivity) (by exact_mod_cast hc)
  apply (mul_le_mul_of_nonneg_left hlog (sq_nonneg ε)).trans
  linarith only [hb]

/-! ## Nets for stopped clocks -/

/-- Pad a net with unused indices to match the prescribed cardinality.
No center is required to be distinct, and only positive radii are queried. -/
def stoppedClock_nets_of_isENet (d : PseudoMetricSpace ℕ) {N : ℝ → ℕ}
    (anti : AntitoneOn N (Ioi 0))
    (h : ∀ u, 0 < u → ∃ t : Finset ℕ, @IsENet ℕ d t u univ ∧ t.card ≤ N u) :
    StoppedClockChaining.Nets (fun i j u => @dist ℕ d.toDist i j ≤ u) N := by
  classical
  have hex (u : ℝ) (hu : 0 < u) :
      ∃ f : Fin (N u) → ℕ, ∀ i : ℕ, ∃ j, @dist ℕ d.toDist i (f j) ≤ u := by
    obtain ⟨t, ht, hc⟩ := h u hu
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card t ≤ Fintype.card (Fin (N u)) by simpa using hc)
    refine ⟨Function.extend e Subtype.val (fun _ => 0), ?_⟩
    intro i
    obtain ⟨j, hj, hd⟩ := isENet_iff.mp ht i (mem_univ _)
    exact ⟨e ⟨j, hj⟩, by rw [e.injective.extend_apply]; exact hd⟩
  choose f hf using hex
  choose idx hidx using hf
  refine ⟨fun u hu => Fin.pos (idx u hu 0), anti,
    fun u => if hu : 0 < u then f u hu else fun _ => 0, idx, ?_⟩
  intro u hu i
  rw [dite_eq_left hu]
  exact hidx u hu i

/-- Turn any antitone upper bound on covering numbers into the data used
by all three stopped-clock estimates. -/
def stoppedClock_nets_of_covering (d : PseudoMetricSpace ℕ) {N : ℝ → ℕ}
    (anti : AntitoneOn N (Ioi 0))
    (h : ∀ u, 0 < u → @coveringNumber ℕ d u univ ≤ (N u : WithTop ℕ)) :
    StoppedClockChaining.Nets (fun i j u => @dist ℕ d.toDist i j ≤ u) N :=
  letI := d
  stoppedClock_nets_of_isENet d anti (fun u hu => coveringNumber_le_iff.mp (h u hu))

end SomeBounds.Covering
