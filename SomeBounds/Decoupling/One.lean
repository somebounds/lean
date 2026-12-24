module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The single-observation tail

Center every partial sum using the negative of the remaining sum.
Three likely events force these centers to be approximately additive.
-/
open MeasureTheory Finset
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.One

variable {I S K : Type*} [Fintype I] [MeasurableSpace S] [Countable K]

def size (v : K → ℝ) : ℝ≥0∞ := ⨆ k, ENNReal.ofReal |v k|

def total (h : K → S → ℝ) (s : Finset I) (x : I → S) (k : K) := ∑ i ∈ s, h k (x i)

abbrev law (I : Type*) [Fintype I] (ν : Measure S) := Measure.pi fun _ : I => ν

omit [Countable K] [Fintype I] in
lemma measurable_total {h : K → S → ℝ} (hh : ∀ k, Measurable (h k)) (s : Finset I) (k : K) :
    Measurable (fun x => total h s x k) :=
  Finset.measurable_fun_sum s (fun i _ => (hh k).comp (measurable_pi_apply i))

lemma measurable_size {X : Type*} [MeasurableSpace X] {v : X → K → ℝ}
    (hv : ∀ k, Measurable (fun x => v x k)) : Measurable (fun x => size (v x)) :=
  Measurable.iSup fun k => (hv k).norm.ennreal_ofReal

variable (ν : Measure S) [IsProbabilityMeasure ν] {h : K → S → ℝ}

def fill (s : Finset I) (z : (I → S) × (I → S)) (i : I) := if i ∈ s then z.2 i else z.1 i

private lemma fill_law (s : Finset I) :
    MeasurePreserving (fill s) ((law I ν).prod (law I ν)) (law I ν) := by
  have he (i : I) : MeasurePreserving (fun p : S × S => if i ∈ s then p.2 else p.1)
      (ν.prod ν) ν := by
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi]
      exact measurePreserving_snd
    · simp only [ite_eq_right hi]
      exact measurePreserving_fst
  exact (measurePreserving_pi _ _ he).comp
    (measurePreserving_arrowProdEquivProdArrow S S I (fun _ => ν) (fun _ => ν)).symm

omit [MeasurableSpace S] [Countable K] in
private lemma decompose (s : Finset I) (x y : I → S) :
    total h univ (fill s (y,x)) = total h s x - (-total h sᶜ y) := by
  rw [sub_neg_eq_add]
  ext k
  simp only [total, Pi.add_apply]
  rw [← sum_add_sum_compl s]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · simp [fill,hi]
  · simp [fill,mem_compl.mp hi]

theorem center (hh : ∀ k, Measurable (h k)) (s : Finset I) (t : ℝ) :
    ∃ a : K → ℝ, law I ν {x | ENNReal.ofReal t ≤ size (total h s x - a)} ≤
      law I ν {x | ENNReal.ofReal t ≤ size (total h univ x)} := by
  let A := {x : I → S | ENNReal.ofReal t ≤ size (total h univ x)}
  have hm : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_size (measurable_total hh univ))
  have hp := (fill_law ν s).measurable hm
  have he := (fill_law ν s).measure_preimage hm.nullMeasurableSet
  rw [Measure.prod_apply hp] at he
  obtain ⟨y,hy⟩ := exists_le_lintegral
    (μ := law I ν) (measurable_measure_prodMk_left (ν := law I ν) hp).aemeasurable
  refine ⟨-total h sᶜ y, ?_⟩
  apply le_trans _ (hy.trans_eq he)
  exact measure_mono fun x hx => by
    change ENNReal.ofReal t ≤ size (total h univ (fill s (y,x)))
    rwa [decompose]

private lemma simultaneous {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A B C : Set X} {q : ℝ≥0∞} (hq : (3:ℝ≥0∞)*q < 1)
    (ha : μ A ≤ q) (hb : μ B ≤ q) (hc : μ C ≤ q) : ∃ x, x ∉ A ∧ x ∉ B ∧ x ∉ C := by
  by_contra! hn
  have he : A ∪ B ∪ C = Set.univ := Set.eq_univ_of_forall fun x => by
    by_cases h : x ∈ A ∪ B
    · exact Or.inl h
    exact Or.inr (hn x (fun a => h (Or.inl a)) (fun b => h (Or.inr b)))
  have hl := (measure_union_le (μ := μ) (A ∪ B) C).trans
    (add_le_add ((measure_union_le A B).trans (add_le_add ha hb)) hc)
  rw [he, measure_univ] at hl
  exact hq.not_ge (hl.trans_eq (by ring))

omit [Countable K] in
private lemma coordinate {v : K → ℝ} {t : ℝ} (hv : ¬ ENNReal.ofReal t ≤ size v) (k : K) :
    |v k| < t := by
  have he : ENNReal.ofReal |v k| ≤ size v := le_iSup (fun j => ENNReal.ofReal |v j|) k
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp
    (he.trans_lt (lt_of_not_ge hv))

omit [Countable K] in
private lemma center_bound {t : ℝ} {q : ℝ≥0∞} (hq : (3:ℝ≥0∞)*q < 1)
    (a : Finset I → K → ℝ) (c : K → ℝ) (h0 : a ∅ = 0)
    (ha : ∀ s, law I ν {x | ENNReal.ofReal t ≤ size (total h s x - a s)} ≤ q)
    (hc : ∀ i, law I ν {x | ENNReal.ofReal t ≤ size ((fun k => h k (x i)) - c)} ≤ q)
    (s : Finset I) (k : K) : |a s k - s.card * c k| ≤ s.card * (3*t) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    obtain ⟨x,hx,hy,hz⟩ := simultaneous hq (ha s) (hc i) (ha (insert i s))
    have hu := abs_lt.mp (coordinate hx k)
    have hv := abs_lt.mp (coordinate hy k)
    have hw := abs_lt.mp (coordinate hz k)
    simp only [Pi.sub_apply, total, sum_insert hi] at hu hv hw
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at ih ⊢
    constructor <;> linarith

omit [Countable K] in
private lemma shift {t : ℝ} (ht : 0 < t) {c v : K → ℝ} (hc : ∀ k, |c k| ≤ 3*t)
    (hv : ENNReal.ofReal (4*t) ≤ size v) : ENNReal.ofReal t ≤ size (v - c) := by
  by_contra! hn
  have hf : size (v - c) ≠ ∞ := (hn.trans_le le_top).ne
  have he := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hn
  rw [ENNReal.toReal_ofReal ht.le] at he
  have hb : size v ≤ ENNReal.ofReal ((size (v - c)).toReal + 3*t) := by
    refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
    have hh := (ENNReal.ofReal_le_iff_le_toReal hf).mp
      (show ENNReal.ofReal |(v-c) k| ≤ size (v-c) from le_iSup (fun j => ENNReal.ofReal |(v-c) j|) k)
    rw [Pi.sub_apply] at hh
    have h1 := abs_sub_le (v k) (c k) 0
    simpa using h1.trans (show |v k - c k| + |c k - 0| ≤ _ from by
      simpa only [sub_zero] using add_le_add hh (hc k))
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 4*t)).mpr
    (show (size (v-c)).toReal + 3*t < 4*t by linarith) |>.not_ge (hv.trans hb)

/-- If the ordinary sum has a sufficiently small tail, its one-step
tail at four times the threshold is no larger. -/
theorem small_tail [Nonempty I] (hh : ∀ k, Measurable (h k)) {t : ℝ} (ht : 0 < t)
    {q : ℝ≥0∞} (hq : 3*q < 1)
    (hb : law I ν {x | ENNReal.ofReal t ≤ size (total h univ x)} ≤ q) :
    ν {x | ENNReal.ofReal (4*t) ≤ size (fun k => h k x)} ≤ q := by
  have ha (s : Finset I) : ∃ b : K → ℝ, ((s = ∅ ∨ s = univ) → b = 0) ∧
      law I ν {x | ENNReal.ofReal t ≤ size (total h s x - b)} ≤ q := by
    by_cases he : s = ∅ ∨ s = univ
    · refine ⟨0, fun _ => rfl, ?_⟩
      rcases he with rfl|rfl
      · simp [size, total, ENNReal.ofReal_eq_zero, ht.not_ge]
      · simpa using hb
    obtain ⟨b,hb'⟩ := center ν hh s t
    exact ⟨b, fun h => False.elim (he h), hb'.trans hb⟩
  choose a ha0 ha using ha
  obtain ⟨i⟩ := ‹Nonempty I›
  let c := a {i}
  let A := {x : S | ENNReal.ofReal t ≤ size ((fun k => h k x) - c)}
  have hm : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_size (fun k => (hh k).sub measurable_const))
  have hi : ν A ≤ q := by
    rw [← (measurePreserving_eval (fun _ : I => ν) i).measure_preimage hm.nullMeasurableSet]
    have he (x : I → S) : total h {i} x = fun k => h k (x i) := by ext k; simp [total]
    exact le_trans (measure_mono fun x hx => by
      change ENNReal.ofReal t ≤ size (total h {i} x - c)
      rwa [he]) (ha {i})
  have hc (j : I) : law I ν {x | ENNReal.ofReal t ≤ size ((fun k => h k (x j)) - c)} ≤ q :=
    ((measurePreserving_eval (fun _ : I => ν) j).measure_preimage_le A).trans hi
  have hnorm (k : K) : |c k| ≤ 3*t := by
    have he := center_bound ν hq a c (ha0 _ (Or.inl rfl)) ha hc univ k
    rw [ha0 _ (Or.inr rfl), Pi.zero_apply, zero_sub, abs_neg, abs_mul, abs_of_nonneg
      (Nat.cast_nonneg _)] at he
    exact le_of_mul_le_mul_left he (by simpa using (Fintype.card_pos (α := I)))
  exact (measure_mono fun _ hx => shift ht hnorm hx).trans hi

/-- This handles the single-observation signed tail, since multiplying
a vector by a single sign preserves its norm. -/
theorem one_step [Nonempty I] (hh : ∀ k, Measurable (h k)) {t : ℝ} (ht : 0 < t) :
    ν {x | ENNReal.ofReal (4*t) ≤ size (fun k => h k x)} ≤
      4 * law I ν {x | ENNReal.ofReal t ≤ size (total h univ x)} := by
  let q := law I ν {x | ENNReal.ofReal t ≤ size (total h univ x)}
  rcases lt_or_ge (4*q) 1 with hq | hq
  · have hq' : 3*q < 1 := lt_of_le_of_lt (mul_le_mul_left (by norm_num : (3:ℝ≥0∞) ≤ 4) q) hq
    exact (small_tail (I := I) ν hh ht hq' le_rfl).trans (le_mul_of_one_le_left bot_le (by norm_num))
  · exact (prob_le_one).trans hq

def signed (h : K → S → ℝ) (e : I → Bool) (y : I → S) (k : K) :=
  ∑ i, if e i then h k (y i) else -h k (y i)

abbrev Labels (b : ℕ) (I : Type*) := Fin (b+1) ⊕ I

def chosen (b : ℕ) (g e : I → Bool) (a : Bool × Bool) : Finset (Labels b I) :=
  univ.filter fun z => match z with
    | .inl _ => True
    | .inr i => g i = a.1 ∧ e i = a.2

omit [MeasurableSpace S] [Countable K] in
theorem difference (b : ℕ) (g e : I → Bool) (x : Labels b I → S) (k : K) :
    signed h e (x ∘ Sum.inr) k =
      ∑ j : Bool, (total h (chosen b g e (j,true)) x k - total h (chosen b g e (j,false)) x k) := by
  unfold total chosen
  simp only [sum_filter, ← sum_sub_distrib]
  rw [sum_comm, Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, ite_true, sub_self, sum_const_zero, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (g i) with hg | hg <;>
    rcases Bool.eq_false_or_eq_true (e i) with he | he <;> simp [hg,he]

lemma chosen_size (b : ℕ) (g e : I → Bool) (hg : Function.Surjective g) (a : Bool × Bool) :
    b < (chosen b g e a).card ∧ (chosen b g e a).card ≤ b + Fintype.card I := by
  constructor
  · let u : Fin (b+1) ↪ Labels b I := ⟨Sum.inl, Sum.inl_injective⟩
    have hs : univ.map u ⊆ chosen b g e a := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨mem_univ _, trivial⟩
    simpa using card_le_card hs
  · obtain ⟨i,hi⟩ := hg (!a.1)
    have he : (Sum.inr i : Labels b I) ∉ chosen b g e a := by
      rw [chosen,mem_filter]
      simp [hi]
    have hl := card_le_univ (insert (Sum.inr i) (chosen b g e a))
    rw [card_insert_of_notMem he] at hl
    simp only [Labels,Fintype.card_sum,Fintype.card_fin] at hl
    omega

omit [Countable K] [MeasurableSpace S] in
private lemma four (b : ℕ) (g e : I → Bool) (x : Labels b I → S) {t : ℝ} (ht : 0 < t)
    (hz : ENNReal.ofReal (4*t) ≤ size (signed h e (x ∘ Sum.inr))) :
    ∃ a, ENNReal.ofReal t ≤ size (total h (chosen b g e a) x) := by
  let M (a) := size (total h (chosen b g e a) x)
  obtain ⟨a,_,ha⟩ := exists_max_image univ M univ_nonempty
  refine ⟨a, ?_⟩
  change ENNReal.ofReal t ≤ M a
  by_contra! hn
  have hf : M a ≠ ∞ := (hn.trans_le le_top).ne
  have he := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hn
  rw [ENNReal.toReal_ofReal ht.le] at he
  apply ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 4*t)).mpr
    (show 4*(M a).toReal < 4*t by linarith)).not_ge
  refine hz.trans (iSup_le fun k => ENNReal.ofReal_le_ofReal ?_)
  have hu (p) : |total h (chosen b g e p) x k| ≤ (M a).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hf).mp
      ((le_iSup (fun j => ENNReal.ofReal |total h (chosen b g e p) x j|) k).trans (ha p (mem_univ p)))
  rw [difference b g, Fintype.sum_bool, abs_le]
  have hh (p) := abs_le.mp (hu p)
  constructor <;> linarith only [hh (true,true), hh (true,false), hh (false,true), hh (false,false)]

open ProbabilityTheory

private lemma extract {J : Type*} [Fintype J] (u : J ↪ I) :
    MeasurePreserving (fun x : I → S => x ∘ u) (law I ν) (law J ν) := by
  have hi : iIndepFun (fun a : I => fun x : I → S => x a) (law I ν) :=
    iIndepFun_pi (μ := fun _ => ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (u j)), ?_⟩
  have h := (hi.precomp u.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (u j)).aemeasurable)
  refine h.trans (congrArg (fun Q : J → Measure S => Measure.pi Q) ?_)
  exact funext (fun j => (measurePreserving_eval (fun _ : I => ν) (u j)).map_eq)

omit [Countable K] in
lemma restrict (s : Finset I) (h : K → S → ℝ) (t : ℝ) :
    law I ν {x | ENNReal.ofReal t ≤ size (total h s x)} ≤
      law (Fin s.card) ν {x | ENNReal.ofReal t ≤ size (total h univ x)} := by
  let u : Fin s.card ↪ I := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  have he (x : I → S) : total h s x = total h univ (x ∘ u) := by
    funext k
    refine (sum_attach s (fun i => h k (x i))).symm.trans ?_
    exact (Equiv.sum_comp s.equivFin.symm (fun i : s => h k (x i))).symm
  simp only [he]
  exact (extract ν u).measure_preimage_le {x | ENNReal.ofReal t ≤ size (total h univ x)}

lemma signed_measurable (hh : ∀ k, Measurable (h k)) (e : I → Bool) :
    Measurable (fun y => size (signed h e y)) := by
  refine measurable_size fun k => Finset.measurable_fun_sum _ fun i _ => ?_
  by_cases he : e i
  · simp only [ite_eq_left he]
    exact (hh k).comp (measurable_pi_apply i)
  simp only [ite_eq_right he]
  exact ((hh k).comp (measurable_pi_apply i)).neg

theorem two_groups [Nontrivial I] (b : ℕ) (hh : ∀ k, Measurable (h k)) (e : I → Bool)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ k, b < k → k ≤ b + Fintype.card I →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ size (total h univ x)} ≤ B) :
    law I ν {y | ENNReal.ofReal (4*t) ≤ size (signed h e y)} ≤ 4*B := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let g : I → Bool := fun l => decide (l = i)
  have hg : Function.Surjective g := by
    rintro (_|_)
    · exact ⟨j,by simp [g,hij.symm]⟩
    · exact ⟨i,by simp [g]⟩
  let u : I ↪ Labels b I := ⟨Sum.inr,Sum.inr_injective⟩
  let A (a) := {x | ENNReal.ofReal t ≤ size (total h (chosen b g e a) x)}
  have hm := measurableSet_le (measurable_const (a := ENNReal.ofReal (4*t))) (signed_measurable hh e)
  rw [← (extract ν u).measure_preimage hm.nullMeasurableSet]
  calc
    _ ≤ law (Labels b I) ν (⋃ a, A a) :=
      measure_mono fun x hx => Set.mem_iUnion.mpr (four b g e x ht hx)
    _ ≤ ∑' a, law (Labels b I) ν (A a) := measure_iUnion_le A
    _ ≤ ∑ _ : Bool × Bool, B := by
      rw [tsum_fintype]
      refine sum_le_sum fun a _ => ?_
      exact (restrict ν (chosen b g e a) h t).trans
        (hb _ (chosen_size b g e hg a).1 (chosen_size b g e hg a).2)
    _ = _ := by norm_num

theorem fixed [Nonempty I] (b : ℕ) (hh : ∀ k, Measurable (h k)) (e : I → Bool)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ k, b < k → k ≤ b + Fintype.card I →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ size (total h univ x)} ≤ B) :
    law I ν {y | ENNReal.ofReal (4*t) ≤ size (signed h e y)} ≤ 4*B := by
  rcases subsingleton_or_nontrivial I with hI | hI
  · let i : I := Classical.arbitrary I
    have hunit : (univ : Finset I) = {i} := by
      ext l
      simp [Subsingleton.elim l i]
    have he (y : I → S) : size (signed h e y) = size (fun k => h k (y i)) := by
      refine iSup_congr fun k => ?_
      by_cases hi : e i <;> simp [signed, hunit, hi]
    have hp := hb (b+1) (Nat.lt_succ_self _) (Nat.add_le_add_left Fintype.card_pos _)
    simp only [he]
    refine le_trans ((measurePreserving_eval (fun _ : I => ν) i).measure_preimage_le
      {x | ENNReal.ofReal (4*t) ≤ size (fun k => h k x)}) ?_
    exact (one_step (I := Fin (b+1)) ν hh ht).trans (mul_le_mul_right hp _)
  · exact two_groups ν b hh e ht hb

/-- The printed comparison window at order one, including a nonempty
initial sample. The signs may have any law independent of the data. -/
theorem signed_tail [Nonempty I] {R : Type*} [Countable R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ρ : Measure R) [IsProbabilityMeasure ρ]
    (b : ℕ) (hh : ∀ k, Measurable (h k)) (e : R → I → Bool)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ k, b < k → k ≤ b + Fintype.card I →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ size (total h univ x)} ≤ B) :
    (ρ.prod (law I ν)) {z | ENNReal.ofReal (4*t) ≤ size (signed h (e z.1) z.2)} ≤ 4*B := by
  have hm : Measurable (fun z : R × (I → S) => size (signed h (e z.1) z.2)) :=
    measurable_from_prod_countable_right fun r => signed_measurable hh (e r)
  rw [Measure.prod_apply (measurableSet_le measurable_const hm)]
  exact (lintegral_mono (g := fun _ => 4*B) (fun r => fixed ν b hh (e r) ht hb)).trans (by simp)

end SomeBounds.Decoupling.One
