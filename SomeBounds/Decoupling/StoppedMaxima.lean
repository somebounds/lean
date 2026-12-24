import Mathlib

/-! Two paths with exchangeable future increments. The time may use both
pasts. A swap after k preserves the decision to take step k+1. -/

noncomputable section
open MeasureTheory Set
open scoped Function Classical

namespace SomeBounds.Decoupling.StoppedMax
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {P : Measure Ω} {n : ℕ} {S R : ℕ → Ω → E} {T : Ω → ℕ}

structure Pair (P : Measure Ω) (S R : ℕ → Ω → E) (T : Ω → ℕ) where
  zero : ∀ ω, S 0 ω = 0
  zero' : ∀ ω, R 0 ω = 0
  active : ∀ j, MeasurableSet {ω | j ≤ T ω}
  meas : ∀ j, Measurable (fun ω => ‖S j ω‖)
  meas' : ∀ j, Measurable (fun ω => ‖R j ω‖)
  jump : ∀ i, Measurable (fun ω => ‖S (i+1) ω - S i ω‖)
  jump' : ∀ i, Measurable (fun ω => ‖R (i+1) ω - R i ω‖)
  swap : ℕ → Ω → Ω
  law : ∀ i, MeasurePreserving (swap i) P P
  before : ∀ i j, j ≤ i → ∀ ω, S j (swap i ω) = S j ω
  before' : ∀ i j, j ≤ i → ∀ ω, R j (swap i ω) = R j ω
  keep : ∀ i j, j ≤ i+1 → ∀ ω, j ≤ T (swap i ω) ↔ j ≤ T ω
  after : ∀ i j, i ≤ j → ∀ ω, S j (swap i ω) - S i (swap i ω) = R j ω - R i ω
  after' : ∀ i j, i ≤ j → ∀ ω, R j (swap i ω) - R i (swap i ω) = S j ω - S i ω

def Pair.symm (h : Pair P S R T) : Pair P R S T :=
  ⟨h.zero',h.zero,h.active,h.meas',h.meas,h.jump',h.jump,h.swap,h.law,
    h.before',h.before,h.keep,h.after',h.after⟩

def large (S : ℕ → Ω → E) (T : Ω → ℕ) (a : ℝ) (i : ℕ) :=
  {ω | i ≤ T ω ∧ a < ‖S i ω‖}

def tail (S : ℕ → Ω → E) (T : Ω → ℕ) (n : ℕ) (a : ℝ) :=
  ⋃ i ∈ Finset.range (n+1), large S T a i

def jumps (S R : ℕ → Ω → E) (T : Ω → ℕ) (r : ℝ) (i : ℕ) :=
  {ω | i + 1 ≤ T ω ∧ (2*r < ‖S (i+1) ω - S i ω‖ ∨ 2*r < ‖R (i+1) ω - R i ω‖)}

def big (S R : ℕ → Ω → E) (T : Ω → ℕ) (n : ℕ) (r : ℝ) :=
  ⋃ i ∈ Finset.range n, jumps S R T r i

omit [MeasurableSpace Ω] in
lemma first_mem (B : ℕ → Set Ω) (n : ℕ) :
    (⋃ i ∈ Finset.range n, disjointed B i) = ⋃ i ∈ Finset.range n, B i := by
  ext ω
  simp only [mem_iUnion,Finset.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,disjointed_subset B i h⟩
  · rintro ⟨i,hi,h⟩
    have he : ∃ i, ω ∈ B i := ⟨i,h⟩
    refine ⟨Nat.find he,lt_of_le_of_lt (Nat.find_min' he h) hi,?_⟩
    simp only [disjointed_eq_inter_compl,mem_inter_iff,mem_iInter,mem_compl_iff]
    exact ⟨Nat.find_spec he,fun _ hj => Nat.find_min he hj⟩

lemma first_meas {B : ℕ → Set Ω} (hm : ∀ i, MeasurableSet (B i)) (i : ℕ) :
    MeasurableSet (disjointed B i) := by
  rw [disjointed_eq_inter_compl]
  exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)

omit [MeasurableSpace Ω] in
lemma moved (B : ℕ → Set Ω) (i : ℕ) {x y : Ω} (hx : x ∈ disjointed B i)
    (he : ∀ j ≤ i, y ∈ B j ↔ x ∈ B j) : y ∈ disjointed B i := by
  simp only [disjointed_eq_inter_compl,mem_inter_iff,mem_iInter,mem_compl_iff] at hx ⊢
  exact ⟨(he i le_rfl).mpr hx.1, fun j hj h => hx.2 j hj ((he j hj.le).mp h)⟩

omit [MeasurableSpace Ω] in
lemma tail_iff {a : ℝ} {ω : Ω} :
    ω ∈ tail S T n a ↔ ∃ i ≤ n, i ≤ T ω ∧ a < ‖S i ω‖ := by
  simp only [tail,large,mem_iUnion,Finset.mem_range,Nat.lt_succ_iff,Set.mem_ofPred_eq,exists_prop]

omit [MeasurableSpace Ω] in
lemma small {r : ℝ} {ω : Ω} (h : ω ∉ tail S T n r)
    (i : ℕ) (hi : i ≤ n) (ht : i ≤ T ω) : ‖S i ω‖ ≤ r :=
  le_of_not_gt fun hn => h (tail_iff.mpr ⟨i,hi,ht,hn⟩)

lemma move_le (x y : E) : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _

lemma farther (x y : E) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
  simpa using norm_add_le (x-y) y

variable (h : Pair P S R T)
include h

lemma tail_meas (n : ℕ) (a : ℝ) : MeasurableSet (tail S T n a) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (h.active i).inter (measurableSet_lt measurable_const (h.meas i))

lemma jumps_meas (r : ℝ) (i : ℕ) : MeasurableSet (jumps S R T r i) :=
  (h.active (i+1)).inter ((measurableSet_lt measurable_const (h.jump i)).union
    (measurableSet_lt measurable_const (h.jump' i)))

lemma swap_jump (r : ℝ) (i : ℕ) {ω : Ω} (hw : ω ∈ disjointed (jumps S R T r) i) :
    h.swap i ω ∈ disjointed (jumps S R T r) i := by
  refine moved _ _ hw fun j hj => ?_
  simp only [jumps,Set.mem_ofPred_eq,h.keep i _ (Nat.succ_le_succ hj)]
  rcases hj.eq_or_lt with rfl|lt
  · rw [h.after _ _ (Nat.le_succ _),h.after' _ _ (Nat.le_succ _),or_comm]
  · rw [h.before _ _ lt,h.before _ _ lt.le,h.before' _ _ lt,h.before' _ _ lt.le]

lemma swap_first (a : ℝ) (i : ℕ) {ω : Ω} (hw : ω ∈ disjointed (large S T a) i) :
    h.swap i ω ∈ disjointed (large S T a) i := by
  refine moved _ _ hw fun j hj => ?_
  simp only [large,Set.mem_ofPred_eq,h.keep i _ (hj.trans (Nat.le_succ i)),h.before i j hj]

variable [IsFiniteMeasure P]

/-- The first large jump of either path can be assigned to the second path
with probability at least one half, even if both jumped. -/
theorem big_bound (n : ℕ) (r : ℝ) :
    P.real (big S R T n r) ≤ 2 * P.real (big S R T n r ∩ tail R T n r) := by
  let A := disjointed (jumps S R T r)
  let B i := A i ∩ tail R T n r
  have hm (i) : MeasurableSet (B i) :=
    (first_meas (jumps_meas h r) i).inter (tail_meas h.symm n r)
  have hd : Pairwise (Disjoint on B) := fun _ _ hij =>
    (disjoint_disjointed _ hij).mono inter_subset_left inter_subset_left
  have step (i : ℕ) (hi : i ∈ Finset.range n) : P.real (A i) ≤ 2 * P.real (B i) := by
    have sub : A i ⊆ B i ∪ h.swap i ⁻¹' B i := by
      intro ω hw
      by_cases hl : ω ∈ tail R T n r
      · exact Or.inl ⟨hw,hl⟩
      refine Or.inr ⟨swap_jump h r i hw,?_⟩
      have h₁ := Finset.mem_range.mp hi
      obtain ⟨ht,hj⟩ := disjointed_subset (jumps S R T r) i hw
      have far : 2*r < ‖S (i+1) ω - S i ω‖ := by
        rcases hj with he|he
        · exact he
        · linarith [move_le (R (i+1) ω) (R i ω),small hl (i+1) h₁ ht,
            small hl i h₁.le (Nat.le_of_succ_le ht)]
      by_contra fail
      have ht' := (h.keep i (i+1) le_rfl ω).mpr ht
      rw [← h.after' i (i+1) (Nat.le_succ i) ω] at far
      linarith [move_le (R (i+1) (h.swap i ω)) (R i (h.swap i ω)),small fail (i+1) h₁ ht',
        small fail i h₁.le (Nat.le_of_succ_le ht')]
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_def,measureReal_def,(h.law i).measure_preimage (hm i).nullMeasurableSet,two_mul]
  unfold big
  rw [← first_mem]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum step).trans ?_)
  rw [← Finset.mul_sum,← measureReal_biUnion_finset (μ := P) (s := Finset.range n)
    (f := B) (fun _ _ _ _ hij => hd hij) (fun i _ => hm i)]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)
  refine iUnion_subset fun i => iUnion_subset fun hi ω hw => ?_
  exact ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hw.1⟩⟩,hw.2⟩

end SomeBounds.Decoupling.StoppedMax
end

/-! Compare two maxima at the same bounded stopping time. -/

noncomputable section
open MeasureTheory Set
open scoped Function Classical

namespace SomeBounds.Decoupling.StoppedMax
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {P : Measure Ω} {n i : ℕ} {S R : ℕ → Ω → E} {T : Ω → ℕ} {r a : ℝ}

def win (S R : ℕ → Ω → E) (T : Ω → ℕ) (n : ℕ) (r a : ℝ) :=
  tail S T n (a+4*r) \ (big S R T n r ∪ tail R T n r)

variable (h : Pair P S R T)
include h

lemma overshoot (ha : 0 ≤ a) (hr : 0 ≤ r) {ω : Ω}
    (hi : i ≤ n) (hw : ω ∈ disjointed (large S T a) i) (hb : ω ∉ big S R T n r) :
    ‖S i ω‖ ≤ a + 2*r := by
  cases i with
  | zero => rw [h.zero,norm_zero]; positivity
  | succ j =>
    have ht := (disjointed_subset (large S T a) _ hw).1
    have prev : ‖S j ω‖ ≤ a := by
      simp only [disjointed_eq_inter_compl,mem_inter_iff,mem_iInter,mem_compl_iff] at hw
      exact le_of_not_gt fun e => hw.2 j (Nat.lt_succ_self _)
        ⟨Nat.le_of_succ_le ht,e⟩
    have step : ‖S (j+1) ω - S j ω‖ ≤ 2*r := by
      refine le_of_not_gt fun e => hb ?_
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hi,ht,Or.inl e⟩⟩
    linarith [farther (S (j+1) ω) (S j ω)]

lemma incompatible (ha : 0 ≤ a) (hr : 0 ≤ r) (hi : i ≤ n) {ω : Ω}
    (hw : ω ∈ disjointed (large S T a) i)
    (hx : ω ∈ win S R T n r a) (hy : h.swap i ω ∈ win S R T n r a) : False := by
  obtain ⟨j,hj,tj,ej⟩ := tail_iff.mp hx.1
  obtain ⟨k,hk,tk,ek⟩ := tail_iff.mp hy.1
  have left := overshoot h ha hr hi hw (fun e => hx.2 (.inl e))
  have right := overshoot h ha hr hi (swap_first h a i hw) (fun e => hy.2 (.inl e))
  have low {x : Ω} (hx : x ∈ disjointed (large S T a) i) {l : ℕ} (tl : l ≤ T x)
      (el : a + 4*r < ‖S l x‖) : i ≤ l := by
    simp only [disjointed_eq_inter_compl,mem_inter_iff,mem_iInter,mem_compl_iff] at hx
    exact le_of_not_gt fun e => hx.2 l e ⟨tl,by linarith⟩
  have ij := low hw tj ej
  have ik := low (swap_first h a i hw) tk ek
  rcases le_total j k with hjk|hkj
  · have hs := small (S := R) (T := T) (n := n) (r := r) (ω := h.swap i ω)
      (fun e => hy.2 (.inr e))
    have hm := move_le (R j (h.swap i ω)) (R i (h.swap i ω))
    rw [h.after' i j ij] at hm
    linarith [farther (S j ω) (S i ω),hs j hj (hjk.trans tk),hs i hi (ik.trans tk)]
  · have hs := small (S := R) (T := T) (n := n) (r := r) (ω := ω) (fun e => hx.2 (.inr e))
    have hm := farther (S k (h.swap i ω)) (S i (h.swap i ω))
    rw [h.after i k ik] at hm
    linarith [move_le (R k ω) (R i ω),hs k hk (hkj.trans tj),hs i hi (ij.trans tj)]

variable [IsFiniteMeasure P]

theorem step (ha : 0 ≤ a) (hr : 0 ≤ r) (n : ℕ) :
    P.real (tail S T n (a+4*r)) ≤ 2 * P.real (tail R T n r) + P.real (tail S T n a)/2 := by
  let A := disjointed (large S T a)
  let D := big S R T n r ∪ tail R T n r
  let W := win S R T n r a
  have md : MeasurableSet D := (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => jumps_meas h r i).union (tail_meas h.symm n r)
  have mw : MeasurableSet W := (tail_meas h n _).diff md
  have ma (i : ℕ) : MeasurableSet (A i) := first_meas (fun j =>
    (h.active j).inter (measurableSet_lt measurable_const (h.meas j))) i
  have probD : P.real D ≤ 2 * P.real (tail R T n r) := by
    have hi := measureReal_union_add_inter (μ := P) (s := big S R T n r) (tail_meas h.symm n r)
    have hsub : P.real (big S R T n r ∩ tail R T n r) ≤ P.real (tail R T n r) :=
      measureReal_mono inter_subset_right
    unfold D
    linarith [big_bound h n r]
  let B i := A i ∩ W
  have one (i : ℕ) (hi : i ∈ Finset.range (n+1)) : P.real (B i) ≤ P.real (A i)/2 := by
    have mb := (ma i).inter mw
    have dis : Disjoint (B i) (h.swap i ⁻¹' B i) := Set.disjoint_left.mpr fun _ he he' =>
      incompatible h ha hr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he.1 he.2 he'.2
    have same : P.real (h.swap i ⁻¹' B i) = P.real (B i) := by
      exact congrArg ENNReal.toReal ((h.law i).measure_preimage mb.nullMeasurableSet)
    have sub : B i ∪ h.swap i ⁻¹' B i ⊆ A i := by
      rintro x (hx|hx)
      · exact hx.1
      · apply moved (large S T a) i hx.1
        intro j hj
        simp only [large,Set.mem_ofPred_eq,h.keep i _ (hj.trans (Nat.le_succ i)),h.before i j hj]
    have hu : P.real (B i ∪ h.swap i ⁻¹' B i) ≤ P.real (A i) := measureReal_mono sub
    rw [measureReal_union' dis mb,same] at hu
    linarith
  have probW : P.real W ≤ P.real (tail S T n a)/2 := by
    have sub : W ⊆ ⋃ i ∈ Finset.range (n+1), B i := by
      intro x hx
      have hl : x ∈ tail S T n a := by
        obtain ⟨j,hj,tj,ej⟩ := tail_iff.mp hx.1
        exact tail_iff.mpr ⟨j,hj,tj,by linarith⟩
      unfold tail at hl
      rw [← first_mem] at hl
      simp only [mem_iUnion] at hl ⊢
      obtain ⟨j,hj,hxj⟩ := hl
      exact ⟨j,hj,hxj,hx⟩
    refine (measureReal_mono sub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum one).trans ?_))
    unfold tail
    rw [← first_mem,measureReal_biUnion_finset (fun _ _ _ _ hij => disjoint_disjointed _ hij)
      (fun i _ => ma i),← Finset.sum_div]
  have hall : tail S T n (a+4*r) ⊆ D ∪ W := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun hd => ⟨hx,hd⟩
  exact (measureReal_mono hall).trans ((measureReal_union_le _ _).trans (add_le_add probD probW))

theorem good_lambda (hr : 0 ≤ r) (n j : ℕ) :
    P.real (tail S T n ((4*j+1)*r)) ≤
      4 * P.real (tail R T n r) + (1/2:ℝ)^j * P.real (tail S T n r) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,pow_zero]
    exact le_add_of_nonneg_left (by positivity)
  | succ j ih =>
    have next := step h (show 0 ≤ (4*(j:ℝ)+1)*r by positivity) hr n
    rw [show (4*((j+1:ℕ):ℝ)+1)*r = (4*(j:ℝ)+1)*r + 4*r by push_cast; ring,pow_succ]
    linarith

end SomeBounds.Decoupling.StoppedMax
end

/-! Realize the future swaps on an independent pair of increment sequences. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace SomeBounds.Decoupling.StoppedMax
variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

abbrev Paths (n : ℕ) (E : Type*) := Fin n → E × E

def partialSum (f : E × E → E) (i : ℕ) (x : Paths n E) :=
  ∑ j : Fin n, if j.val < i then f (x j) else 0

def change (i : ℕ) (x : Paths n E) (k : Fin n) :=
  if k.val < i then x k else (x k).swap

lemma unchanged (f : E × E → E) (i j : ℕ) (hj : j ≤ i) (x : Paths n E) :
    partialSum f j (change i x) = partialSum f j x := by
  unfold partialSum
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < j
  · simp [change,hk,hk.trans_le hj]
  · rw [ite_eq_right hk,ite_eq_right hk]

lemma exchanged (f g : E × E → E) (fg : ∀ z, f z.swap = g z)
    (i j : ℕ) (hj : i ≤ j) (x : Paths n E) :
    partialSum f j (change i x) - partialSum f i (change i x) = partialSum g j x - partialSum g i x := by
  unfold partialSum
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < i
  · simp [hk,hk.trans_le hj]
  · simp [change,hk,fg]

/-- Whether step j is reached depends only on the preceding pairs. -/
def Nonanticipating (T : Paths n E → ℕ) :=
  ∀ j x y, (∀ k : Fin n, k.val + 1 < j → x k = y k) → (j ≤ T x ↔ j ≤ T y)

variable [MeasurableSpace E]

def law (P : Fin n → Measure E) : Measure (Paths n E) :=
  Measure.pi fun i => (P i).prod (P i)

variable (P : Fin n → Measure E) [∀ i, IsProbabilityMeasure (P i)]

instance : IsProbabilityMeasure (law P) := by unfold law; infer_instance

omit [NormedAddCommGroup E] in
lemma change_law (i : ℕ) : MeasurePreserving (change i) (law P) (law P) := by
  unfold law
  refine measurePreserving_pi _ _ (f := fun (k : Fin n) (z : E × E) => if k.val < i then z else z.swap) ?_
  intro k
  by_cases hk : k.val < i
  · simp only [ite_eq_left hk]
    exact MeasurePreserving.id _
  · simp only [ite_eq_right hk]
    exact Measure.measurePreserving_swap

variable [BorelSpace E] [SecondCountableTopology E]

lemma partialSum_meas {f : E × E → E} (hf : Measurable f) (i : ℕ) :
    Measurable (partialSum (n := n) f i) := by
  unfold partialSum
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hj : j.val < i
  · simp only [ite_eq_left hj]
    exact hf.comp (measurable_pi_apply j)
  · simp only [ite_eq_right hj]
    exact measurable_const

def independent_pair (T : Paths n E → ℕ) (hm : Measurable T) (hp : Nonanticipating T) :
    Pair (law P) (partialSum Prod.fst) (partialSum Prod.snd) T where
  zero := fun x => by simp [partialSum]
  zero' := fun x => by simp [partialSum]
  active j := measurableSet_le measurable_const hm
  meas j := (partialSum_meas measurable_fst j).norm
  meas' j := (partialSum_meas measurable_snd j).norm
  jump i := ((partialSum_meas measurable_fst (i+1)).sub (partialSum_meas measurable_fst i)).norm
  jump' i := ((partialSum_meas measurable_snd (i+1)).sub (partialSum_meas measurable_snd i)).norm
  swap := change
  law := change_law P
  before := unchanged _
  before' := unchanged _
  keep i j hj x := hp j _ _ (fun k hk => ite_eq_left (show k.val < i by omega))
  after := exchanged _ _ (fun _ => rfl)
  after' := exchanged _ _ (fun _ => rfl)

theorem both_tails (T : Paths n E → ℕ) (hm : Measurable T) (hp : Nonanticipating T)
    {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    let p := fun f a => (law P).real (tail (partialSum f) T n a)
    let C := 4*(j:ℝ)+1
    p Prod.fst (C*r) ≤ 4*p Prod.snd r + (1/2:ℝ)^j * p Prod.fst r ∧
    p Prod.snd (C*r) ≤ 4*p Prod.fst r + (1/2:ℝ)^j * p Prod.snd r :=
  ⟨good_lambda (independent_pair P T hm hp) hr n j,
    good_lambda (independent_pair P T hm hp).symm hr n j⟩

end SomeBounds.Decoupling.StoppedMax
end

/-! Integrate a strict tail inequality for an arbitrary increasing loss.
The small gap between C and D covers jumps of the loss. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SomeBounds.Decoupling.StoppedMax
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {M L : Ω → ℝ} {C D G δ : ℝ} {Φ : ℝ → ℝ}

lemma upper_tail (hm : ∀ x, 0 ≤ M x) (hl : ∀ x, 0 ≤ L x)
    (hc : 0 < C) (hd : C < D) (hδ : 0 ≤ δ)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {x | C*r < M x} ≤
      4 * P.real {x | r < L x} + δ * P.real {x | r < M x})
    (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ u, 0 ≤ u → Φ (D*u) ≤ G * Φ u) (hg : 0 < G)
    (u : ℝ) (hu : 0 < u) :
    P.real {x | u < Φ (M x)/G} ≤
      4 * P.real {x | u < Φ (L x)} + δ * P.real {x | u < Φ (M x)} := by
  let A := {s : ℝ | 0 ≤ s ∧ u < Φ s}
  have dp := hc.trans hd
  have enter (x) (hx : u < Φ (M x)/G) : M x / D ∈ A := by
    have hp := div_nonneg (hm x) dp.le
    have eq := growth _ hp
    rw [mul_div_cancel₀ _ dp.ne'] at eq
    refine ⟨hp,lt_of_mul_lt_mul_left ?_ hg.le⟩
    exact (lt_div_iff₀ hg |>.mp hx |>.trans_le eq) |> fun e => by rwa [mul_comm u] at e
  by_cases h : A.Nonempty
  · let r := sInf A
    have lower : 0 ∈ lowerBounds A := fun _ ha => ha.1
    have hr : 0 ≤ r := le_csInf h lower
    have sub : {x | u < Φ (M x)/G} ⊆ {x | C*r < M x} := by
      intro x hx
      have hin := enter x hx
      have pos : 0 < M x / D := lt_of_le_of_ne hin.1 fun e => by
        have ht' := hin.2
        rw [← e,zero] at ht'
        exact hu.not_ge ht'.le
      exact (mul_le_mul_of_nonneg_left (csInf_le ⟨0,lower⟩ hin) hc.le).trans_lt
        ((mul_lt_mul_of_pos_right hd pos).trans_eq (mul_div_cancel₀ _ dp.ne'))
    have up (Y : Ω → ℝ) (hy : ∀ x, 0 ≤ Y x) : {x | r < Y x} ⊆ {x | u < Φ (Y x)} := by
      intro x hx
      obtain ⟨s,hs,hxy⟩ := exists_lt_of_csInf_lt h (show r < Y x from hx)
      exact hs.2.trans_le (mono hs.1 (hy x) hxy.le)
    exact (measureReal_mono sub (measure_ne_top P _)).trans ((ht r hr).trans (add_le_add
      (mul_le_mul_of_nonneg_left (measureReal_mono (up L hl)) (by norm_num))
      (mul_le_mul_of_nonneg_left (measureReal_mono (up M hm)) hδ)))
  · have e : {x | u < Φ (M x)/G} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h ⟨_, enter x hx⟩
    rw [e,measureReal_empty]
    positivity

lemma comparison_integral {F H : Ω → ℝ} (hf : Integrable F P) (hh : Integrable H P)
    (fnn : ∀ x, 0 ≤ F x) (hnn : ∀ x, 0 ≤ H x) (hg : 0 < G)
    (hδ : 0 ≤ δ) (tiny : G*δ ≤ 1/2)
    (ht : ∀ u : ℝ, 0 < u → P.real {x | u < F x/G} ≤
      4 * P.real {x | u < H x} + δ * P.real {x | u < F x}) :
    (∫ x, F x ∂P) ≤ 8 * G * ∫ x, H x ∂P := by
  have tm (Y : Ω → ℝ) : Measurable (fun t : ℝ => P {x | t < Y x}) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hx => h.trans_lt hx
  have he (Y : Ω → ℝ) (hi : Integrable Y P) (hn : ∀ x, 0 ≤ Y x) :
      ENNReal.ofReal (∫ x, Y x ∂P) = ∫⁻ t in Ioi (0:ℝ), P {x | t < Y x} := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hn) hi.aemeasurable
  have fpos := integral_nonneg (μ := P) fnn
  have hpos := integral_nonneg (μ := P) hnn
  have bound : (∫ x, F x/G ∂P) ≤ 4 * (∫ x, H x ∂P) + δ * ∫ x, F x ∂P := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_mul hδ,
      he _ (hf.div_const G) (fun x => div_nonneg (fnn x) hg.le),he H hh hnn,he F hf fnn,
      ← lintegral_const_mul _ (tm H),← lintegral_const_mul _ (tm F),
      ← lintegral_add_left (show Measurable (fun t : ℝ => ENNReal.ofReal 4 * P {x | t < H x})
        from measurable_const.mul (tm H))]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht'
    have b := ENNReal.ofReal_le_ofReal (ht t ht')
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_mul hδ] at b
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P _)] using b
  rw [integral_div,div_le_iff₀ hg] at bound
  linarith [mul_le_mul_of_nonneg_right tiny fpos]

end SomeBounds.Decoupling.StoppedMax
end

/-! First truncate the loss, then remove the truncation. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SomeBounds.Decoupling.StoppedMax
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {M L : Ω → ℝ} {C D G δ : ℝ} {Φ : ℝ → ℝ}

def cost (P : Measure Ω) (Φ : ℝ → ℝ) (M : Ω → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (Φ (M x)) ∂P

theorem compare (hm : ∀ x, 0 ≤ M x) (hl : ∀ x, 0 ≤ L x)
    (mm : Measurable M) (ml : Measurable L)
    (hc : 0 < C) (hd : C < D) (hδ : 0 ≤ δ)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {x | C*r < M x} ≤
      4 * P.real {x | r < L x} + δ * P.real {x | r < M x})
    (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ u, 0 ≤ u → Φ (D*u) ≤ G * Φ u) (hg : 1 ≤ G) (tiny : G*δ ≤ 1/2) :
    cost P Φ M ≤ ENNReal.ofReal (8*G) * cost P Φ L := by
  have gp : 0 < G := zero_lt_one.trans_le hg
  let ψ (n : ℕ) (x : ℝ) := min (Φ x) (n:ℝ)
  have mp (n : ℕ) : MonotoneOn (ψ n) (Ici 0) :=
    fun _ hx _ hy h => min_le_min_right _ (mono hx hy h)
  have mp' (n : ℕ) : Measurable (fun x : ℝ => ψ n (max x 0)) :=
    Monotone.measurable fun x y h =>
      mp n (mem_Ici.mpr (le_max_right x 0)) (mem_Ici.mpr (le_max_right y 0))
        (max_le_max h le_rfl)
  have zp (n : ℕ) : ψ n 0 = 0 := by simp [ψ,zero]
  have nn (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ψ n x :=
    (zp n).symm.le.trans (mp n (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
  have g (n : ℕ) (u : ℝ) (hu : 0 ≤ u) : ψ n (D*u) ≤ G * ψ n u := by
    unfold ψ
    rcases le_total (Φ u) n with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (growth _ hu)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hg)
  have hi (n : ℕ) (Y : Ω → ℝ) (hy : ∀ x, 0 ≤ Y x) (my : Measurable Y) :
      Integrable (fun x => ψ n (Y x)) P := by
    have eq : (fun x => ψ n (Y x)) = (fun z => ψ n (max z 0)) ∘ Y := by
      ext x
      simp [max_eq_left (hy x)]
    refine (integrable_const (n:ℝ)).mono' ?_ (ae_of_all P fun x => ?_)
    · rw [eq]
      exact ((mp' n).comp my).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (nn n (hy x))]
      exact min_le_right _ _
  have bound (n : ℕ) : cost P (ψ n) M ≤ ENNReal.ofReal (8*G) * cost P Φ L := by
    have hM := hi n M hm mm
    have hL := hi n L hl ml
    have res := comparison_integral hM hL (fun x => nn n (hm x)) (fun x => nn n (hl x))
      gp hδ tiny (upper_tail hm hl hc hd hδ ht (mp n) (zp n) (g n) gp)
    have b := ENNReal.ofReal_le_ofReal res
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8*G),
      ofReal_integral_eq_lintegral_ofReal hM (ae_of_all P fun x => nn n (hm x)),
      ofReal_integral_eq_lintegral_ofReal hL (ae_of_all P fun x => nn n (hl x))] at b
    exact b.trans (mul_le_mul_of_nonneg_left (lintegral_mono
      (fun x => ENNReal.ofReal_le_ofReal (min_le_left (Φ (L x)) (n:ℝ)))) (by positivity))
  have eq : (fun x => ENNReal.ofReal (Φ (M x))) =
      fun x => ⨆ n, ENNReal.ofReal (ψ n (M x)) := by
    funext x
    obtain ⟨n,hn⟩ := exists_nat_ge (Φ (M x))
    apply le_antisymm
    · exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
    · exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  unfold cost
  rw [eq,lintegral_iSup' (fun n => (hi n M hm mm).aemeasurable.ennreal_ofReal)]
  · exact iSup_le bound
  · exact ae_of_all P fun _ _ _ hij =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))

end SomeBounds.Decoupling.StoppedMax
end

/-! Express the simultaneous crossings as a tail of the stopped maximum. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology

namespace SomeBounds.Decoupling.StoppedMax
variable {Ω E : Type*} [NormedAddCommGroup E]

def maximum (S : ℕ → Ω → E) (T : Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (min n (T ω)+1)).sup' nonempty_range_add_one fun i => ‖S i ω‖

lemma maximum_nonneg (S : ℕ → Ω → E) (T : Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ maximum S T n ω :=
  (norm_nonneg (S 0 ω)).trans (le_sup' (f := fun i => ‖S i ω‖)
    (mem_range.mpr (Nat.zero_lt_succ _)))

lemma level (S : ℕ → Ω → E) (T : Ω → ℕ) (n : ℕ) (u : ℝ) :
    {ω | u < maximum S T n ω} = tail S T n u := by
  ext ω
  rw [tail_iff]
  simp only [Set.mem_ofPred_eq,maximum,Finset.lt_sup'_iff,mem_range,Nat.lt_succ_iff,le_min_iff,
    and_assoc]

lemma maximum_meas [MeasurableSpace Ω] {P : Measure Ω} {S R : ℕ → Ω → E} {T : Ω → ℕ}
    (h : Pair P S R T) (n : ℕ) : Measurable (maximum S T n) := by
  apply measurable_of_Ioi
  intro u
  change MeasurableSet {ω | u < maximum S T n ω}
  rw [level]
  exact tail_meas h n u

lemma index (α : ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ (4*(j:ℝ)+2)^α * (1/2:ℝ)^j ≤ 1/2 := by
  obtain ⟨k,hk⟩ := exists_nat_ge α
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one k (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul ((6:ℝ)^k)
  rw [mul_zero] at lim
  obtain ⟨j,hj,small⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have cmp : (4*(j:ℝ)+2)^α ≤ (6:ℝ)^k * (j:ℝ)^k := by
    rw [← mul_pow,← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4*(j:ℝ)+2) hk).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  refine ⟨j,hj,(mul_le_mul_of_nonneg_right cmp (by positivity)).trans ?_⟩
  rw [mul_assoc]
  exact small.le

end SomeBounds.Decoupling.StoppedMax
end

/-! Comparison of stopped maxima for moderate losses. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SomeBounds.Decoupling.StoppedMax

def factor (α : ℝ) := 8 * (4*((index α).choose:ℝ)+2)^α

lemma factor_pos (α : ℝ) : 0 < factor α := by unfold factor; positivity

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}
  [IsFiniteMeasure P] {S R : ℕ → Ω → E} {T : Ω → ℕ} {α : ℝ} {Φ : ℝ → ℝ}

theorem moderate (h : Pair P S R T) (n : ℕ) (ha : 0 < α)
    (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ c : ℝ, 2 < c → ∀ u : ℝ, 0 < u → Φ (c*u) ≤ c^α * Φ u) :
    cost P Φ (maximum S T n) ≤ ENNReal.ofReal (factor α) * cost P Φ (maximum R T n) := by
  let j := (index α).choose
  have hspec := (index α).choose_spec
  have jh : 1 ≤ j := hspec.1
  have hj : 1 ≤ (j:ℝ) := by exact_mod_cast jh
  let C := 4*(j:ℝ)+1
  let D := 4*(j:ℝ)+2
  have hd : 2 < D := by unfold D; linarith
  have ht (r : ℝ) (hr : 0 ≤ r) :
      P.real {x | C*r < maximum S T n x} ≤ 4 * P.real {x | r < maximum R T n x} +
      (1/2:ℝ)^j * P.real {x | r < maximum S T n x} := by
    rw [level,level,level]
    exact good_lambda h hr n j
  have hg (u : ℝ) (hu : 0 ≤ u) : Φ (D*u) ≤ D^α * Φ u := by
    rcases hu.eq_or_lt with he|he
    · rw [← he,mul_zero,zero,mul_zero]
    · exact growth D hd u he
  exact compare (maximum_nonneg S T n) (maximum_nonneg R T n)
    (maximum_meas h n) (maximum_meas h.symm n) (show 0 < C by unfold C; positivity)
    (show C < D by unfold C D; linarith) (by positivity) ht mono zero hg
    (Real.one_le_rpow (by linarith) ha.le) hspec.2

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {n : ℕ} (Q : Fin n → Measure E) [∀ i, IsProbabilityMeasure (Q i)]

/-- Both paths use the same stopping time. The next increments are
independent draws with common step-specific law Q i. -/
theorem both (U : Paths n E → ℕ) (hm : Measurable U) (hp : Nonanticipating U)
    (ha : 0 < α) (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ c : ℝ, 2 < c → ∀ u : ℝ, 0 < u → Φ (c*u) ≤ c^α * Φ u) :
    let A := cost (law Q) Φ (maximum (partialSum Prod.fst) U n)
    let B := cost (law Q) Φ (maximum (partialSum Prod.snd) U n)
    A ≤ ENNReal.ofReal (factor α) * B ∧ B ≤ ENNReal.ofReal (factor α) * A :=
  ⟨moderate (independent_pair Q U hm hp) n ha mono zero growth,
    moderate (independent_pair Q U hm hp).symm n ha mono zero growth⟩

/-- Any positive power, allowing infinite expectations. -/
theorem powers (U : Paths n E → ℕ) (hm : Measurable U) (hp : Nonanticipating U)
    {p : ℝ} (hpos : 0 < p) :
    let A := cost (law Q) (fun x => x^p) (maximum (partialSum Prod.fst) U n)
    let B := cost (law Q) (fun x => x^p) (maximum (partialSum Prod.snd) U n)
    A ≤ ENNReal.ofReal (factor p) * B ∧ B ≤ ENNReal.ofReal (factor p) * A :=
  both Q U hm hp hpos (Φ := fun x => x^p)
    (fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy hpos.le) (Real.zero_rpow hpos.ne')
    (fun c hc u hu => (Real.mul_rpow (by linarith : 0 ≤ c) hu.le).le)

end SomeBounds.Decoupling.StoppedMax
end
