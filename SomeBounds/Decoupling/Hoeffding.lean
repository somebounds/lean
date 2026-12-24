module

public import SomeBounds.Decoupling.FixedPartition
public import SomeBounds.Decoupling.ConvexDecoupling
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Hoeffding

variable {I S : Type*}

/-- The alternating sum over subsets of a given set. -/
def difference (s : Finset I) (v : Finset I → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^(s.card - t.card) * v t

lemma difference_insert {i : I} {s : Finset I} (hi : i ∉ s) (v : Finset I → ℝ) :
    difference (insert i s) v = difference s (fun t => v (insert i t) - v t) := by
  unfold difference
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have h := mem_powerset.mp ht
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono h hi),
    Nat.succ_sub_succ, Nat.succ_sub (card_le_card h), pow_succ]
  ring

lemma inversion (s : Finset I) (v : Finset I → ℝ) :
    (∑ t ∈ s.powerset, difference t v) = v s := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp [difference]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ih]
    have h : (∑ t ∈ s.powerset, difference (insert i t) v) =
        ∑ t ∈ s.powerset, difference t (fun u => v (insert i u) - v u) :=
      sum_congr rfl fun _ ht => difference_insert (notMem_mono (mem_powerset.mp ht) hi) v
    rw [h, ih]
    ring

def Keeps (s : Finset I) (f : (I → S) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def mix (s : Finset I) (x y : I → S) (i : I) := if i ∈ s then x i else y i

variable [Fintype I] [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

abbrev law (I : Type*) [Fintype I] (ν : Measure S) := Measure.pi fun _ : I => ν

/-- Keep the coordinates in s and draw the rest afresh. -/
def average (ν : Measure S) (s : Finset I) (f : (I → S) → ℝ) (x : I → S) : ℝ :=
  ∫ y, f (mix s x y) ∂law I ν

def part (ν : Measure S) (s : Finset I) (f : (I → S) → ℝ) (x : I → S) : ℝ :=
  difference s (fun t => average ν t f x)

lemma reconstruct (f : (I → S) → ℝ) (x : I → S) :
    (∑ s : Finset I, part ν s f x) = f x := by
  unfold part
  rw [← powerset_univ, inversion]
  have he (y) : mix univ x y = x := by ext i; simp [mix]
  simp [average, he]

omit [IsProbabilityMeasure ν] in
lemma part_keeps (s : Finset I) (f : (I → S) → ℝ) : Keeps s (part ν s f) := by
  intro x x' h
  unfold part difference
  refine sum_congr rfl fun t ht => ?_
  have he (y : I → S) : mix t x y = mix t x' y := by
    funext i
    unfold mix
    split
    · rename_i hi
      exact h i (mem_powerset.mp ht hi)
    · rfl
  simp only [average, he]

omit [IsProbabilityMeasure ν] in
lemma vanishes {s t : Finset I} {f : (I → S) → ℝ} (hf : Keeps t f) (h : ¬ s ⊆ t) :
    ∀ x, part ν s f x = 0 := by
  obtain ⟨i,his,hit⟩ := not_subset.mp h
  intro x
  unfold part
  conv_lhs => lhs; rw [← insert_erase his]
  rw [difference_insert (notMem_erase _ _)]
  unfold difference
  refine sum_eq_zero fun u _ => ?_
  have he : average ν (insert i u) f x = average ν u f x := by
    unfold average
    apply integral_congr_ae
    refine .of_forall fun y => hf _ _ fun j hj => ?_
    have hn : j ≠ i := by rintro rfl; exact hit hj
    simp [mix, hn]
  simp only [he, sub_self, mul_zero]

lemma mix_law (s : Finset I) :
    MeasurePreserving (fun p : (I → S) × (I → S) => mix s p.1 p.2)
      ((law I ν).prod (law I ν)) (law I ν) := by
  have k (j : I) : MeasurePreserving (fun p : S × S => if j ∈ s then p.1 else p.2)
      (ν.prod ν) ν := by
    by_cases hj : j ∈ s
    · simp only [ite_eq_left hj]
      exact measurePreserving_fst
    · simp only [ite_eq_right hj]
      exact measurePreserving_snd
  exact (measurePreserving_pi _ _ k).comp
    (measurePreserving_arrowProdEquivProdArrow S S I (fun _ => ν) (fun _ => ν)).symm

variable {f g : (I → S) → ℝ}

lemma average_lp (s : Finset I) (hf : MemLp f 2 (law I ν)) :
    MemLp (average ν s f) 2 (law I ν) := by
  let F := fun p : (I → S) × (I → S) => f (mix s p.1 p.2)
  have hF : MemLp F 2 ((law I ν).prod (law I ν)) := hf.comp_measurePreserving (mix_law s)
  have h1 := hF.integrable (by norm_num)
  have h2 := hF.integrable_sq
  have ha : Integrable (average ν s f) (law I ν) := h1.integral_prod_left
  apply (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr
  refine Integrable.mono' h2.integral_prod_left (ha.aestronglyMeasurable.pow 2) ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hl := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hy
  have hv := variance_nonneg (fun y => F (x,y)) (law I ν)
  rw [variance_eq_sub hl] at hv
  exact sub_nonneg.mp hv

lemma part_lp (s : Finset I) (hf : MemLp f 2 (law I ν)) :
    MemLp (part ν s f) 2 (law I ν) :=
  memLp_finsetSum _ (f := fun t x => (-1 : ℝ)^(s.card - t.card) * average ν t f x)
    (fun t _ => (average_lp t hf).const_mul _)

/-- Exchange just coordinate i between the two independent data sets. -/
def exchange (i : I) (z : (I → S) × (I → S)) : (I → S) × (I → S) :=
  (fun j => if j = i then z.2 j else z.1 j,
   fun j => if j = i then z.1 j else z.2 j)

private lemma exchange_law (i : I) : MeasurePreserving (exchange (S := S) i)
    ((law I ν).prod (law I ν)) ((law I ν).prod (law I ν)) := by
  let F (j : I) (p : S × S) := if j = i then p.swap else p
  have hF (j) : MeasurePreserving (F j) (ν.prod ν) (ν.prod ν) := by
    by_cases hj : j = i
    · simp only [F, hj, ↓reduceIte]
      exact Measure.measurePreserving_swap
    · simp only [F, hj, ↓reduceIte]
      exact MeasurePreserving.id _
  let e := measurePreserving_arrowProdEquivProdArrow S S I (fun _ => ν) (fun _ => ν)
  have h := e.comp ((measurePreserving_pi _ _ hF).comp e.symm)
  convert h using 1
  funext z
  apply Prod.ext
  · funext j
    change _ = (F j (z.1 j,z.2 j)).1
    by_cases hj : j = i <;> simp [F, exchange, hj]
  · funext j
    change _ = (F j (z.1 j,z.2 j)).2
    by_cases hj : j = i <;> simp [F, exchange, hj]

private lemma average_pair (s : Finset I) (hf : MemLp f 2 (law I ν)) (hg : MemLp g 2 (law I ν)) :
    (∫ x, average ν s f x * g x ∂law I ν) =
      ∫ z, f (mix s z.1 z.2) * g z.1 ∂(law I ν).prod (law I ν) := by
  have hi : Integrable (fun z => f (mix s z.1 z.2) * g z.1) ((law I ν).prod (law I ν)) :=
    (hf.comp_measurePreserving (mix_law s)).integrable_mul
      (hg.comp_measurePreserving measurePreserving_fst)
  rw [integral_prod _ hi]
  simp only [average, integral_mul_const]

private lemma remove (i : I) (s : Finset I) (hi : i ∉ s)
    (hf : MemLp f 2 (law I ν)) (hg : MemLp g 2 (law I ν))
    (h : ∀ z, g (exchange i z).1 = g z.1) :
    (∫ x, average ν (insert i s) f x * g x ∂law I ν) =
      ∫ x, average ν s f x * g x ∂law I ν := by
  rw [average_pair _ hf hg, average_pair _ hf hg]
  let F (z : (I → S) × (I → S)) := f (mix (insert i s) z.1 z.2) * g z.1
  have hF : Integrable F ((law I ν).prod (law I ν)) :=
    (hf.comp_measurePreserving (mix_law _)).integrable_mul
      (hg.comp_measurePreserving measurePreserving_fst)
  have he := exchange_law (ν := ν) (S := S) i
  have H : (∫ z, F (exchange i z) ∂(law I ν).prod (law I ν)) =
      ∫ z, F z ∂(law I ν).prod (law I ν) := by
    rw [← integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hF.aestronglyMeasurable),
      he.map_eq]
  refine H.symm.trans ?_
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have hmix : mix (insert i s) (exchange i z).1 (exchange i z).2 = mix s z.1 z.2 := by
    ext j
    by_cases hj : j = i
    · simp [mix, exchange, hj, hi]
    · simp [mix, exchange, hj]
  unfold F
  simp only [hmix, h]

/-- Each component is orthogonal to every square-integrable function
that omits even one of its coordinates. -/
theorem canonical {s : Finset I} {i : I} (hi : i ∈ s)
    (hf : MemLp f 2 (law I ν)) (hg : MemLp g 2 (law I ν))
    (h : ∀ z, g (exchange i z).1 = g z.1) :
    (∫ x, part ν s f x * g x ∂law I ν) = 0 := by
  let w (t : Finset I) := (-1 : ℝ)^(s.card - t.card)
  have hl (t) : Integrable (fun x => w t * average ν t f x * g x) (law I ν) :=
    ((average_lp t hf).const_mul _).integrable_mul hg
  have e : (∫ x, part ν s f x * g x ∂law I ν) =
      difference s (fun t => ∫ x, average ν t f x * g x ∂law I ν) := by
    unfold part difference
    simp only [sum_mul]
    rw [integral_finsetSum _ (f := fun t x => w t * average ν t f x * g x) (fun t _ => hl t)]
    simp only [mul_assoc, integral_const_mul, w]
  rw [e]
  conv_lhs => lhs; rw [← insert_erase hi]
  rw [difference_insert (notMem_erase _ _)]
  apply sum_eq_zero
  intro t ht
  have ht' := notMem_mono (mem_powerset.mp ht) (notMem_erase i s)
  simp only [remove i t ht' hf hg h, sub_self, mul_zero]

theorem orthogonal {s t : Finset I} (hne : s ≠ t) (hf : MemLp f 2 (law I ν))
    (hg : MemLp g 2 (law I ν)) :
    (∫ x, part ν s f x * part ν t g x ∂law I ν) = 0 := by
  have aux {r q : Finset I} {F G : (I → S) → ℝ} (h : ¬ r ⊆ q)
      (hF : MemLp F 2 (law I ν)) (hG : MemLp G 2 (law I ν)) :
      (∫ x, part ν r F x * part ν q G x ∂law I ν) = 0 := by
    obtain ⟨i,hi,hq⟩ := not_subset.mp h
    apply canonical hi hF (part_lp q hG)
    intro z
    refine part_keeps q G _ _ fun j hj => ?_
    have he : j ≠ i := by rintro rfl; exact hq hj
    simp [exchange, he]
  by_cases h : s ⊆ t
  · simp_rw [mul_comm (part ν s f _)]
    exact aux (fun ht => hne (Subset.antisymm h ht)) hg hf
  · exact aux h hf hg

omit [IsProbabilityMeasure ν] in
lemma part_empty (f : (I → S) → ℝ) (x : I → S) :
    part ν ∅ f x = ∫ z, f z ∂law I ν := by
  have h (y) : mix ∅ x y = y := by ext i; simp [mix]
  simp [part, difference, average, h]

lemma centered {s : Finset I} (hs : s.Nonempty) (hf : MemLp f 2 (law I ν)) :
    (∫ x, part ν s f x ∂law I ν) = 0 := by
  obtain ⟨i,hi⟩ := hs
  simpa only [mul_one] using canonical hi hf (g := fun _ => 1) (memLp_const 1) (fun _ => rfl)

/-- The contribution of any collection of coordinate sets. -/
def pieces (ν : Measure S) (a : Finset (Finset I)) (f : (I → S) → ℝ) (x : I → S) :=
  ∑ s ∈ a, part ν s f x

def energy (ν : Measure S) (s : Finset I) (f : (I → S) → ℝ) :=
  ∫ x, part ν s f x ^ 2 ∂law I ν

lemma pieces_lp (a : Finset (Finset I)) (hf : MemLp f 2 (law I ν)) :
    MemLp (pieces ν a f) 2 (law I ν) :=
  memLp_finsetSum _ (f := fun s => part ν s f) (fun s _ => part_lp s hf)

lemma square_pieces (a : Finset (Finset I)) (hf : MemLp f 2 (law I ν)) :
    (∫ x, pieces ν a f x ^ 2 ∂law I ν) = ∑ s ∈ a, energy ν s f := by
  have hi (s t) : Integrable (fun x => part ν s f x * part ν t f x) (law I ν) :=
    (part_lp s hf).integrable_mul (part_lp t hf)
  have hr (s) : Integrable (fun x => ∑ t ∈ a, part ν s f x * part ν t f x) (law I ν) :=
    integrable_finsetSum _ (fun t _ => hi s t)
  simp only [pieces, sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum a (fun s _ => hr s)]
  refine sum_congr rfl fun s hs => ?_
  rw [integral_finsetSum a (fun t _ => hi s t), sum_eq_single_of_mem s hs
    (fun t _ hts => orthogonal hts.symm hf hf)]
  simp only [energy, sq]

lemma pieces_orthogonal {a b : Finset (Finset I)} (h : Disjoint a b)
    (hf : MemLp f 2 (law I ν)) (hg : MemLp g 2 (law I ν)) :
    (∫ x, pieces ν a f x * pieces ν b g x ∂law I ν) = 0 := by
  have hi (s t) : Integrable (fun x => part ν s f x * part ν t g x) (law I ν) :=
    (part_lp s hf).integrable_mul (part_lp t hg)
  have hr (s) : Integrable (fun x => ∑ t ∈ b, part ν s f x * part ν t g x) (law I ν) :=
    integrable_finsetSum _ (fun t _ => hi s t)
  simp only [pieces, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum a (fun s _ => hr s)]
  refine sum_eq_zero fun s hs => ?_
  rw [integral_finsetSum b (fun t _ => hi s t)]
  exact sum_eq_zero fun t ht => orthogonal
    (fun he => disjoint_left.mp h hs (he.symm ▸ ht)) hf hg

def level (ν : Measure S) (k : ℕ) (f : (I → S) → ℝ) :=
  pieces ν (univ.powersetCard k) f

def byOrder (ν : Measure S) (k : ℕ) (f : (I → S) → ℝ) :=
  ∑ s ∈ univ.powersetCard k, energy ν s f

lemma level_orthogonal {k l : ℕ} (hne : k ≠ l)
    (hf : MemLp f 2 (law I ν)) (hg : MemLp g 2 (law I ν)) :
    (∫ x, level ν k f x * level ν l g x ∂law I ν) = 0 := by
  apply pieces_orthogonal _ hf hg
  exact disjoint_left.mpr fun s hk hl =>
    hne ((mem_powersetCard.mp hk).2.symm.trans (mem_powersetCard.mp hl).2)

lemma level_variance {k : ℕ} (hk : 0 < k) (hf : MemLp f 2 (law I ν)) :
    variance (level ν k f) (law I ν) = byOrder ν k f := by
  have hz : (∫ x, level ν k f x ∂law I ν) = 0 := by
    unfold level pieces
    rw [integral_finsetSum _ (f := fun s => part ν s f)
      (fun s _ => (part_lp s hf).integrable (by norm_num))]
    refine sum_eq_zero fun s hs => centered ?_ hf
    exact card_pos.mp ((mem_powersetCard.mp hs).2.symm ▸ hk)
  rw [variance_eq_sub (show MemLp (level ν k f) 2 (law I ν) from pieces_lp _ hf),
    hz, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact square_pieces _ hf

variable {m : ℕ}

def OrderAtMost (ν : Measure S) (m : ℕ) (f : (I → S) → ℝ) : Prop :=
  ∀ᵐ x ∂law I ν, ∀ s : Finset I, m < s.card → part ν s f x = 0

def band (I : Type*) [Fintype I] (r m : ℕ) : Finset (Finset I) :=
  univ.filter fun s => s.card ∈ Icc r m

lemma sum_band (F : Finset I → ℝ) (r m : ℕ) :
    (∑ s ∈ band I r m, F s) = ∑ k ∈ Icc r m, ∑ s ∈ univ.powersetCard k, F s := by
  have h : ∀ s ∈ band I r m, s.card ∈ Icc r m := fun _ hs => (mem_filter.mp hs).2
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) h F]
  refine sum_congr rfl fun k hk => ?_
  have he : (band I r m).filter (fun s => s.card = k) = univ.powersetCard k := by
    ext s
    simp only [band, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun hj => ⟨hj.symm ▸ hk, hj⟩⟩
  rw [he]

omit [IsProbabilityMeasure ν] in
lemma sum_levels (r m : ℕ) (x : I → S) :
    pieces ν (band I r m) f x = ∑ k ∈ Icc r m, level ν k f x :=
  sum_band (fun s => part ν s f x) r m

lemma band_energy (r m : ℕ) (hf : MemLp f 2 (law I ν)) :
    (∫ x, pieces ν (band I r m) f x ^ 2 ∂law I ν) = ∑ k ∈ Icc r m, byOrder ν k f := by
  rw [square_pieces _ hf]
  exact sum_band _ r m

omit [IsProbabilityMeasure ν] in
lemma level_zero (x : I → S) : level ν 0 f x = ∫ y, f y ∂law I ν := by
  simp [level, pieces, part_empty]

/-- The positive orders sum to the centered statistic. -/
theorem expansion (h : OrderAtMost ν m f) :
    ∀ᵐ x ∂law I ν, f x - (∫ y, f y ∂law I ν) = ∑ k ∈ Icc 1 m, level ν k f x := by
  filter_upwards [h] with x hx
  have ha : pieces ν (band I 0 m) f x = f x := by
    refine Eq.trans ?_ (reconstruct (ν := ν) f x)
    refine sum_subset (subset_univ _) fun s _ hs => hx s ?_
    simpa [band] using hs
  rw [sum_levels] at ha
  have he : Icc 0 m = insert 0 (Icc 1 m) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [he, sum_insert (by simp), level_zero] at ha
  linarith

theorem variance_by_order (hf : MemLp f 2 (law I ν)) (h : OrderAtMost ν m f) :
    variance f (law I ν) = ∑ k ∈ Icc 1 m, byOrder ν k f := by
  rw [variance_eq_integral hf.aemeasurable, ← band_energy 1 m hf]
  refine integral_congr_ae ?_
  filter_upwards [expansion h] with x hx
  simp only [sum_levels, hx]

/-- After removing the mean and the linear part, the mean square is
exactly the sum of the variances of orders two and above. -/
theorem after_linear (hm : 0 < m) (hf : MemLp f 2 (law I ν)) (h : OrderAtMost ν m f) :
    (∫ x, (f x - (∫ y, f y ∂law I ν) - level ν 1 f x)^2 ∂law I ν) =
      ∑ k ∈ Icc 2 m, byOrder ν k f := by
  rw [← band_energy 2 m hf]
  apply integral_congr_ae
  filter_upwards [expansion h] with x hx
  have he : Icc 1 m = insert 1 (Icc 2 m) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [he, sum_insert (by simp)] at hx
  simp only [hx, sum_levels, add_sub_cancel_left]

open SomeBounds.Decoupling.FixedPartition

/-- Averaging over tuples commutes with each projection. -/
lemma part_average {B : Type*} [Fintype B] {F : B → (I → S) → ℝ}
    (hF : ∀ b, MemLp (F b) 2 (law I ν)) :
    ∀ᵐ x ∂law I ν, ∀ s, part ν s (fun z => FixedPartition.avg (fun b => F b z)) x =
      FixedPartition.avg (fun b => part ν s (F b) x) := by
  have ha : ∀ᵐ x ∂law I ν, ∀ t : Finset I, ∀ b, Integrable (fun y => F b (mix t x y)) (law I ν) :=
    ae_all_iff.mpr fun t => ae_all_iff.mpr fun b =>
      (((hF b).comp_measurePreserving (mix_law t)).integrable (by norm_num)).prod_right_ae
  filter_upwards [ha] with x hx
  intro s
  have he (t : Finset I) : average ν t (fun z => FixedPartition.avg (fun b => F b z)) x =
      FixedPartition.avg (fun b => average ν t (F b) x) :=
    integral_avg (X := fun b y => F b (mix t x y)) (hx t)
  simp only [part, difference, he]
  simp only [FixedPartition.avg, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

/-- The order cutoff is a consequence of the tuple size, with no
symmetry assumption. -/
lemma average_order {B : Type*} [Fintype B] {F : B → (I → S) → ℝ}
    (hF : ∀ b, MemLp (F b) 2 (law I ν))
    (ht : ∀ b, ∃ t : Finset I, t.card ≤ m ∧ Keeps t (F b)) :
    OrderAtMost ν m (fun z => FixedPartition.avg (fun b => F b z)) := by
  filter_upwards [part_average hF] with x hx
  intro s hs
  rw [hx s]
  have he (b) : part ν s (F b) x = 0 := by
    obtain ⟨t,ht,hk⟩ := ht b
    exact vanishes hk (fun h => hs.not_ge ((card_le_card h).trans ht)) x
  simp [FixedPartition.avg, he]

/-- A common ordered kernel, averaged over all tuples with distinct labels. -/
def statistic (h : (Fin m → S) → ℝ) (x : I → S) :=
  full fun i : Fin m ↪ I => h (x ∘ i)

lemma tuple_law (i : Fin m ↪ I) :
    MeasurePreserving (fun x : I → S => x ∘ i) (law I ν) (law (Fin m) ν) := by
  have hi : iIndepFun (fun a : I => fun x : I → S => x a) (law I ν) :=
    iIndepFun_pi (μ := fun _ => ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (i j)), ?_⟩
  have h := (hi.precomp i.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (i j)).aemeasurable)
  refine h.trans (congrArg (fun Q : Fin m → Measure S => Measure.pi Q) ?_)
  exact funext (fun j => (measurePreserving_eval (fun _ : I => ν) (i j)).map_eq)

lemma statistic_order {h : (Fin m → S) → ℝ} (hh : MemLp h 2 (law (Fin m) ν)) :
    MemLp (statistic (I := I) h) 2 (law I ν) ∧ OrderAtMost ν m (statistic (I := I) h) := by
  let F (i : Fin m ↪ I) (x : I → S) := h (x ∘ i)
  have hl (i : Fin m ↪ I) : MemLp (F i) 2 (law I ν) := hh.comp_measurePreserving (tuple_law i)
  refine ⟨lp_mean hl _, average_order hl fun i => ?_⟩
  refine ⟨univ.image i, card_image_le.trans (by simp), ?_⟩
  intro x y he
  exact congrArg h (funext fun j => he _ (mem_image_of_mem _ (mem_univ j)))

/-- Hoeffding decomposition, including the remainder after the linear projection.
Each order is canonical by `canonical` and distinct orders are orthogonal by
`level_orthogonal`. The tuple kernel need only be square integrable. -/
theorem decomposition (hm : 0 < m) {h : (Fin m → S) → ℝ} (hh : MemLp h 2 (law (Fin m) ν)) :
    let U := statistic (I := I) h
    let θ := ∫ x, U x ∂law I ν
    (∀ᵐ x ∂law I ν, U x - θ = ∑ k ∈ Icc 1 m, level ν k U x) ∧
    variance U (law I ν) = ∑ k ∈ Icc 1 m, byOrder ν k U ∧
    (∫ x, (U x - θ - level ν 1 U x)^2 ∂law I ν) = ∑ k ∈ Icc 2 m, byOrder ν k U := by
  obtain ⟨hf,ho⟩ := statistic_order (I := I) hh
  exact ⟨expansion ho, variance_by_order hf ho, after_linear hm hf ho⟩

omit [IsProbabilityMeasure ν] in
theorem linear (f : (I → S) → ℝ) (x : I → S) :
    level ν 1 f x = ∑ i, (average ν {i} f x - ∫ y, f y ∂law I ν) := by
  unfold level pieces
  rw [powersetCard_one, sum_map]
  refine sum_congr rfl fun i _ => ?_
  change part ν {i} f x = _
  have he (y) : mix ∅ x y = y := by ext j; simp [mix]
  have e : average ν ∅ f x = ∫ y, f y ∂law I ν := by simp [average, he]
  unfold part
  rw [show ({i} : Finset I) = insert i ∅ from rfl, difference_insert (notMem_empty _)]
  simp [difference, e]

omit [Fintype I] in
lemma difference_map {J : Type*} (s : Finset I) (p : I ↪ J) (F : Finset J → ℝ) :
    difference (s.map p) F = difference s (fun t => F (t.map p)) := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [difference]
  | @insert i s h ih =>
    rw [map_insert, difference_insert (by simpa using h), ih, difference_insert h]
    simp only [map_insert]

lemma perm_integral (p : Equiv.Perm I) (F : (I → S) → ℝ) :
    (∫ x, F (x ∘ p) ∂law I ν) = ∫ x, F x ∂law I ν :=
  (measurePreserving_arrowCongr' (fun _ : I => ν) (fun _ => ν) p.symm
    (MeasurableEquiv.refl S) (fun _ => MeasurePreserving.id _)).integral_comp' _

omit [MeasurableSpace S] in
private lemma statistic_perm (p : Equiv.Perm I) (h : (Fin m → S) → ℝ) (x : I → S) :
    statistic h (x ∘ p) = statistic h x := by
  unfold statistic full orderedSum
  exact congrArg (· / (Fintype.card (Fin m ↪ I) : ℝ))
    (Fintype.sum_equiv ((Equiv.refl (Fin m)).embeddingCongr p)
      (fun i => h ((x ∘ p) ∘ i)) (fun i => h (x ∘ i)) (fun _ => rfl))

lemma part_perm (p : Equiv.Perm I) (s : Finset I) (h : (Fin m → S) → ℝ) (x : I → S) :
    part ν (s.map p.toEmbedding) (statistic h) x = part ν s (statistic h) (x ∘ p) := by
  unfold part
  rw [difference_map]
  refine sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  change average ν (t.map p.toEmbedding) (statistic h) x = average ν t (statistic h) (x ∘ p)
  unfold average
  rw [← perm_integral (ν := ν) p (fun y => statistic h (mix t (x ∘ p) y))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : mix t (x ∘ p) (y ∘ p) = mix (t.map p.toEmbedding) x y ∘ p := by
    funext i
    have hi : p i ∈ t.map p.toEmbedding ↔ i ∈ t := mem_map' _
    simp only [Function.comp_apply, mix, hi]
  simp only [he, statistic_perm]

/-- At order k every coordinate set has the same contribution.
This counts each set once even though the statistic uses ordered tuples. -/
theorem common_energy (ν : Measure S) [IsProbabilityMeasure ν] (s : Finset I)
    (h : (Fin m → S) → ℝ) :
    byOrder ν s.card (statistic (I := I) h) =
      ((Fintype.card I).choose s.card : ℝ) * energy ν s (statistic h) := by
  have he (t : Finset I) (ht : t ∈ univ.powersetCard s.card) :
      energy ν t (statistic h) = energy ν s (statistic h) := by
    obtain ⟨p,rfl⟩ := Equiv.Perm.exists_map_finset_eq s t (mem_powersetCard.mp ht).2.symm
    unfold energy
    simp_rw [part_perm]
    exact perm_integral p (fun x => part ν s (statistic h) x ^ 2)
  unfold byOrder
  rw [sum_congr rfl he, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

private def covers (s : Finset I) (i : Fin m ↪ I) : ℝ := if s ⊆ univ.map i then 1 else 0

/-- Count tuples containing a given k-set by counting the k-sets inside
each tuple. -/
private lemma proportion (hn : m ≤ Fintype.card I) (s : Finset I) :
    FixedPartition.avg (fun i : Fin m ↪ I => covers s i) =
      (m.choose s.card : ℝ) / (Fintype.card I).choose s.card := by
  have same (t : Finset I) (ht : t ∈ univ.powersetCard s.card) :
      (∑ i : Fin m ↪ I, covers t i) = ∑ i : Fin m ↪ I, covers s i := by
    obtain ⟨p,rfl⟩ := Equiv.Perm.exists_map_finset_eq s t (mem_powersetCard.mp ht).2.symm
    symm
    refine Fintype.sum_equiv ((Equiv.refl (Fin m)).embeddingCongr p) _ _ fun i => ?_
    change covers s i = covers (s.map p.toEmbedding) (i.trans p.toEmbedding)
    unfold covers
    simp only [← Finset.map_map, Finset.map_subset_map]
  have per (i : Fin m ↪ I) :
      (∑ t ∈ univ.powersetCard s.card, covers t i) = m.choose s.card := by
    have he : (univ.powersetCard s.card).filter (fun t => t ⊆ univ.map i) =
        (univ.map i).powersetCard s.card := by
      ext t
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
    unfold covers
    rw [← sum_filter, he, sum_const, card_powersetCard, card_map, card_univ, Fintype.card_fin]
    simp
  have h : (∑ t ∈ univ.powersetCard s.card, ∑ i : Fin m ↪ I, covers t i) =
      ∑ _ : Fin m ↪ I, (m.choose s.card : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => per i
  rw [sum_congr rfl same, sum_const, card_powersetCard, card_univ,
    sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h
  unfold FixedPartition.avg
  have h1 : 0 < (Fintype.card (Fin m ↪ I) : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_pos.mpr hn
  have h2 : 0 < ((Fintype.card I).choose s.card : ℝ) :=
    by exact_mod_cast Nat.choose_pos (card_le_univ s)
  rw [div_eq_div_iff h1.ne' h2.ne', mul_comm _ ((Fintype.card I).choose s.card : ℝ), mul_comm
    (m.choose s.card : ℝ)]
  exact h

omit [Fintype I] in
/-- Two tuples containing s can be matched by a permutation of their
slots followed by relabeling the observations outside s. -/
lemma align {s : Finset I} {i j : Fin m ↪ I} (hi : s ⊆ univ.map i) (hj : s ⊆ univ.map j) :
    ∃ (p : Equiv.Perm (Fin m)) (e : Equiv.Perm I),
      (∀ a ∈ s, e a = a) ∧ ∀ l, e (i l) = j (p l) := by
  have pick (v : Fin m ↪ I) (hv : s ⊆ univ.map v) :
      ∃ a : ↥s → Fin m, Function.Injective a ∧ ∀ x, v (a x) = x.val := by
    have H (x : ↥s) : ∃ l, v l = x.val := by
      obtain ⟨l,_,he⟩ := mem_map.mp (hv x.property)
      exact ⟨l,he⟩
    choose a ha using H
    exact ⟨a, fun x y h => Subtype.ext ((ha x).symm.trans ((congrArg v h).trans (ha y))), ha⟩
  obtain ⟨a,ia,ha⟩ := pick i hi
  obtain ⟨b,ib,hb⟩ := pick j hj
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair a b ia ib
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair i (j ∘ p) i.injective (j.injective.comp p.injective)
  refine ⟨p,e,?_,he⟩
  intro l hl
  have H := he (a ⟨l,hl⟩)
  rw [ha, Function.comp_apply, hp, hb] at H
  exact H

private lemma part_congr (s : Finset I) (h : f =ᵐ[law I ν] g) :
    part ν s f =ᵐ[law I ν] part ν s g := by
  have H : ∀ᵐ x ∂law I ν, ∀ t, average ν t f x = average ν t g x := by
    refine ae_all_iff.mpr fun t => ?_
    have he := (mix_law (ν := ν) t).quasiMeasurePreserving.ae h
    filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
    exact integral_congr_ae hx
  filter_upwards [H] with x hx
  simp only [part, hx]

abbrev Symmetric (ν : Measure S) (h : (Fin m → S) → ℝ) : Prop :=
  ∀ p : Equiv.Perm (Fin m), ∀ᵐ x ∂law (Fin m) ν, h (x ∘ p) = h x

private lemma same_part {h : (Fin m → S) → ℝ} (hh : Symmetric ν h)
    {s : Finset I} {i j : Fin m ↪ I} (hi : s ⊆ univ.map i) (hj : s ⊆ univ.map j) :
    part ν s (fun x => h (x ∘ i)) =ᵐ[law I ν] part ν s (fun x => h (x ∘ j)) := by
  obtain ⟨p,e,he,hp⟩ := align hi hj
  have hperm : (fun x : I → S => h ((x ∘ j) ∘ p)) =ᵐ[law I ν] fun x => h (x ∘ j) :=
    (tuple_law (ν := ν) j).quasiMeasurePreserving.ae (hh p)
  refine Filter.EventuallyEq.trans ?_ (part_congr s hperm)
  apply Filter.Eventually.of_forall
  intro x
  unfold part difference
  refine sum_congr rfl fun t ht => congrArg (_ * ·) ?_
  change average ν t (fun z => h (z ∘ i)) x = average ν t (fun z => h ((z ∘ j) ∘ p)) x
  unfold average
  rw [← perm_integral (ν := ν) e (fun y => h (mix t x y ∘ i))]
  refine integral_congr_ae (.of_forall fun y => congrArg h (funext fun l => ?_))
  have hmem : e (i l) ∈ t ↔ i l ∈ t := by
    constructor
    · intro h1
      have heq := e.injective (he _ (mem_powerset.mp ht h1))
      rwa [heq] at h1
    · intro h1
      rwa [he _ (mem_powerset.mp ht h1)]
  change mix t x (y ∘ e) (i l) = mix t x y (j (p l))
  rw [← hp]
  simp only [mix, Function.comp_apply, hmem]
  split
  · rename_i h1
    rw [he _ (mem_powerset.mp ht h1)]
  · rfl

private lemma pull_integral {g : (Fin m → S) → ℝ} (i : Fin m ↪ I)
    (hg : Integrable g (law (Fin m) ν)) :
    (∫ x, g (x ∘ i) ∂law I ν) = ∫ z, g z ∂law (Fin m) ν := by
  have he := tuple_law (ν := ν) i
  rw [← integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hg.aestronglyMeasurable), he.map_eq]

set_option maxHeartbeats 500000 in
private lemma tuple_part (i : Fin m ↪ I) (r : Finset (Fin m))
    {h : (Fin m → S) → ℝ} (hh : MemLp h 2 (law (Fin m) ν)) :
    ∀ᵐ x ∂law I ν, part ν (r.map i) (fun z => h (z ∘ i)) x = part ν r h (x ∘ i) := by
  have H (t : Finset (Fin m)) : ∀ᵐ z ∂law (Fin m) ν,
      Integrable (fun y => h (mix t z y)) (law (Fin m) ν) :=
    ((hh.comp_measurePreserving (mix_law t)).integrable (by norm_num)).prod_right_ae
  have hgood : ∀ᵐ x ∂law I ν, ∀ t, Integrable (fun y => h (mix t (x ∘ i) y)) (law (Fin m) ν) :=
    (tuple_law (ν := ν) i).quasiMeasurePreserving.ae (ae_all_iff.mpr H)
  filter_upwards [hgood] with x hx
  unfold part
  rw [difference_map]
  refine sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  have e (y : I → S) : mix (t.map i) x y ∘ i = mix t (x ∘ i) (y ∘ i) := by
    funext j
    simp only [mix, Function.comp_apply, mem_map']
  change average ν (t.map i) (fun z => h (z ∘ i)) x = average ν t h (x ∘ i)
  simp only [average, e]
  exact pull_integral (g := fun y => h (mix t (x ∘ i) y)) i (hx t)

/-- The projection on specified labels equals the projection of the
kernel on the corresponding slots times the fraction of tuples containing
those labels. -/
theorem projection (hn : m ≤ Fintype.card I) (i : Fin m ↪ I) (r : Finset (Fin m))
    {h : (Fin m → S) → ℝ} (hl : MemLp h 2 (law (Fin m) ν)) (hs : Symmetric ν h) :
    ∀ᵐ x ∂law I ν, part ν (r.map i) (statistic h) x =
      ((m.choose r.card : ℝ) / (Fintype.card I).choose r.card) * part ν r h (x ∘ i) := by
  let F (j : Fin m ↪ I) (x : I → S) := h (x ∘ j)
  have hf (j) : MemLp (F j) 2 (law I ν) := hl.comp_measurePreserving (tuple_law j)
  have he : ∀ᵐ x ∂law I ν, ∀ j : Fin m ↪ I, part ν (r.map i) (F j) x =
      covers (r.map i) j * part ν (r.map i) (F i) x := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hsub : r.map i ⊆ univ.map j
    · simp only [covers, ite_eq_left hsub, one_mul]
      exact same_part hs hsub (Finset.map_subset_map.mpr (subset_univ _))
    · have hk : Keeps (univ.map j) (F j) := fun x y e =>
        congrArg h (funext fun l => e _ (mem_map_of_mem j (mem_univ l)))
      exact Filter.Eventually.of_forall fun x => by
        simp only [vanishes hk hsub, covers, ite_eq_right hsub, zero_mul]
  filter_upwards [part_average hf, he, tuple_part i r hl] with x h1 h2 h3
  refine (h1 (r.map i)).trans ?_
  have hc := proportion (m := m) hn (r.map i)
  rw [card_map] at hc
  rw [← hc, ← h3]
  unfold FixedPartition.avg
  rw [sum_congr rfl (fun j _ => h2 j), ← sum_mul, div_mul_eq_mul_div]

/-- The variance contributed by order k = |r| is the kernel projection's
second moment multiplied by choose(m,k)^2 / choose(n,k). -/
theorem kernel_variance (hn : m ≤ Fintype.card I) (i : Fin m ↪ I) (r : Finset (Fin m))
    {h : (Fin m → S) → ℝ} (hl : MemLp h 2 (law (Fin m) ν)) (hs : Symmetric ν h) :
    byOrder ν r.card (statistic (I := I) h) =
      (m.choose r.card : ℝ)^2 / (Fintype.card I).choose r.card * energy ν r h := by
  have hc := common_energy ν (r.map i) h
  rw [card_map] at hc
  rw [hc]
  have he : energy ν (r.map i) (statistic h) =
      ((m.choose r.card : ℝ) / (Fintype.card I).choose r.card)^2 * energy ν r h := by
    have hi := (part_lp r hl).integrable_sq
    unfold energy
    rw [← pull_integral i hi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [projection hn i r hl hs] with x hx
    simp only [hx, mul_pow]
  have hpos : 0 < ((Fintype.card I).choose r.card : ℝ) := by
    have hle : r.card ≤ m := by simpa using card_le_univ r
    exact_mod_cast Nat.choose_pos (hle.trans hn)
  rw [he]
  field_simp

end SomeBounds.Decoupling.Hoeffding
