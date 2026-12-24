module

public import SomeBounds.Decoupling.Partial

/-!
# Slot weights on tuples

Color each observation with one of finitely many colors. Weight each
tuple by a bounded function of the ordered colors. Group its projections
by the set of active labels. Within a group the kernel projection is the
same, and the average weight depends only on the counts of the colors
among the active labels. Separate those counts by retaining each
observation independently at a rate determined by its color.
-/
open MeasureTheory Finset
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Partial
open Hoeffding

variable {I S C : Type*} [Fintype I] {m : ℕ} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν]

def counts (e : I → C) (A : Finset I) (b : C) := (A.filter fun i => e i = b).card

omit [Fintype I] in
lemma counts_le (e : I → C) (A : Finset I) (b : C) : counts e A b ≤ A.card :=
  card_filter_le _ _

omit [Fintype I] in
lemma match_labels {e : I → C} {A B : Finset I} (he : counts e A = counts e B) :
    ∃ p : Equiv.Perm I, (∀ i, e (p i) = e i) ∧ A.map p.toEmbedding = B := by
  have hperm (b : C) : ∃ q : Equiv.Perm {i // e i = b},
      (A.subtype (fun i => e i = b)).map q.toEmbedding = B.subtype (fun i => e i = b) := by
    apply Equiv.Perm.exists_map_finset_eq
    rw [card_subtype, card_subtype]
    exact congrFun he b
  choose q hq using hperm
  let f := Equiv.sigmaFiberEquiv e
  let p : Equiv.Perm I := (f.symm.trans (Equiv.sigmaCongrRight q)).trans f
  have hp (i : I) : e (p i) = e i := (q (e i) ⟨i,rfl⟩).property
  refine ⟨p,hp,?_⟩
  have heq (i : I) : p i ∈ B ↔ i ∈ A := by
    change (q (e i) ⟨i,rfl⟩).val ∈ B ↔ _
    rw [← mem_subtype (p := fun l => e l = e i), ← hq]
    exact (mem_map' (q (e i)).toEmbedding).trans mem_subtype
  ext j
  obtain ⟨i,rfl⟩ := p.surjective j
  exact (mem_map' p.toEmbedding).trans (heq i).symm

abbrev Index (I : Type*) (m : ℕ) := Finset (Fin m) × (Fin m ↪ I)

def active (v : Index I m) := v.1.map v.2

def factorOn (R : (Fin m → C) → ℝ) (e : I → C) (v : Index I m) :=
  R (e ∘ v.2)

def fiber (m : ℕ) (A : Finset I) : Finset (Index I m) :=
  univ.filter fun v => active v = A

def ratioOn (R : (Fin m → C) → ℝ) (e : I → C) (A : Finset I) :=
  (∑ v ∈ fiber m A, factorOn R e v) / (fiber m A).card

lemma ratio_le (R : (Fin m → C) → ℝ) (hR : ∀ z, |R z| ≤ 1)
    (e : I → C) (A : Finset I) :
    |ratioOn R e A| ≤ 1 := by
  unfold ratioOn
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (fiber m A).card : (0:ℝ) ≤ (fiber m A).card)]
  rcases (fiber m A).eq_empty_or_nonempty with h | h
  · simp [h]
  apply (div_le_one (by exact_mod_cast card_pos.mpr h)).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _v ∈ fiber m A, (1:ℝ) := sum_le_sum fun v _ => hR (e ∘ v.2)
    _ = _ := by simp

lemma ratio_eq (R : (Fin m → C) → ℝ) {e : I → C} {A B : Finset I}
    (he : counts e A = counts e B) : ratioOn R e A = ratioOn R e B := by
  obtain ⟨p,hp,rfl⟩ := match_labels he
  let q : Equiv.Perm (Index I m) :=
    (Equiv.refl _).prodCongr ((Equiv.refl (Fin m)).embeddingCongr p)
  have ht (v : Index I m) : active (q v) = (active v).map p.toEmbedding := by
    simp only [active, map_map]
    rfl
  have hf : fiber m (A.map p.toEmbedding) = (fiber m A).map q.toEmbedding := by
    ext u
    obtain ⟨v,rfl⟩ := q.surjective u
    rw [show q v ∈ (fiber m A).map q.toEmbedding ↔ v ∈ fiber m A from mem_map' q.toEmbedding]
    simp only [fiber, mem_filter, ht, map_inj, mem_univ]
  have hw (v : Index I m) : factorOn R e (q.toEmbedding v) = factorOn R e v := by
    exact congrArg R (funext fun l => hp (v.2 l))
  unfold ratioOn
  rw [hf, card_map, sum_map]
  simp only [hw]

def component (ν : Measure S) (h : (Fin m → S) → ℝ) (x : I → S) (v : Index I m) :=
  projection ν h x v.1 v.2

omit [Fintype I] in
private lemma component_eq {h : (Fin m → S) → ℝ}
    (hs : ∀ z (p : Equiv.Perm (Fin m)), h (z ∘ p) = h z)
    (x : I → S) {v w : Index I m} (hw : active v = active w) :
    component ν h x v = component ν h x w := by
  rcases v with ⟨J,i⟩
  rcases w with ⟨L,j⟩
  change J.map i = L.map j at hw
  obtain ⟨p,q,hq,he⟩ := Hoeffding.align (i := i) (j := j) (s := J.map i)
    (map_subset_map.mpr (subset_univ _)) (hw ▸ map_subset_map.mpr (subset_univ _))
  have ht (l) (hl : l ∈ J) : j (p l) = i l :=
    (he l).symm.trans (hq _ (mem_map_of_mem i hl))
  have hm : J.map p.toEmbedding = L := by
    apply (map_inj (f := j)).mp
    rw [map_map, ← hw]
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro a ha
    obtain ⟨l,hl,rfl⟩ := mem_map.mp ha
    change j (p l) ∈ J.map i
    rw [ht l hl]
    exact mem_map_of_mem i hl
  change projection ν h x J i = projection ν h x L j
  rw [← hm, projection_equivariant hs]
  exact part_keeps J h _ _ (fun l hl => congrArg x (ht l hl).symm)

private lemma replace_weights (R : (Fin m → C) → ℝ) (e : I → C)
    (F : Index I m → ℝ) (hf : ∀ v w, active v = active w → F v = F w) :
    ∑ v, factorOn R e v * F v = ∑ v, ratioOn R e (active v) * F v := by
  rw [← sum_fiberwise univ active, ← sum_fiberwise univ active (fun v => ratioOn R e (active v) * F v)]
  refine sum_congr rfl fun A _ => ?_
  change ∑ v ∈ fiber m A, factorOn R e v * F v =
    ∑ v ∈ fiber m A, ratioOn R e (active v) * F v
  rcases (fiber m A).eq_empty_or_nonempty with ha|ha
  · simp [ha]
  obtain ⟨v,hv⟩ := ha
  have he (w) (hw : w ∈ fiber m A) := (mem_filter.mp hw).2
  have hF (w) (hw : w ∈ fiber m A) := hf w v ((he w hw).trans (he v hv).symm)
  rw [sum_congr rfl (fun w hw => congrArg (factorOn R e w * ·) (hF w hw)),
    sum_congr rfl (fun w hw => congrArg₂ (· * ·) (congrArg (ratioOn R e) (he w hw)) (hF w hw)),
    ← sum_mul, sum_const, nsmul_eq_mul, ← mul_assoc]
  have hp : (0:ℝ) < (fiber m A).card := by exact_mod_cast card_pos.mpr ⟨v,hv⟩
  rw [ratioOn, mul_div_cancel₀ _ hp.ne']

variable [Fintype C]

abbrev Grid (C : Type*) (m : ℕ) := C → Fin (m+1)

def profile (e : I → C) (v : Index I m) (b : C) : Fin (m+1) :=
  ⟨counts e (active v) b, Nat.lt_succ_of_le ((counts_le _ _ _).trans
    (by simp only [active, card_map]; simpa using card_le_univ v.1))⟩

def multiplierOn (R : (Fin m → C) → ℝ) (e : I → C) (j : Grid C m) :=
  if h : ∃ v : Index I m, profile e v = j then ratioOn R e (active h.choose) else 0

lemma multiplier_bound (R : (Fin m → C) → ℝ) (hR : ∀ z, |R z| ≤ 1)
    (e : I → C) (j : Grid C m) :
    |multiplierOn R e j| ≤ 1 := by
  unfold multiplierOn
  split
  · exact ratio_le _ hR _ _
  · simp

lemma multiplier_profile (R : (Fin m → C) → ℝ) (e : I → C) (v : Index I m) :
    multiplierOn R e (profile e v) = ratioOn R e (active v) := by
  unfold multiplierOn
  split
  · rename_i hv
    exact ratio_eq R (funext fun b => congrArg Fin.val (congrFun hv.choose_spec b))
  · rename_i hv
    exact (hv ⟨v,rfl⟩).elim

def weightOn (R : (Fin m → C) → ℝ) (e : I → C) (a : Grid C m) :=
  ∑ j : Grid C m, multiplierOn R e j * tableCoeff j a

lemma interpolate_weights (R : (Fin m → C) → ℝ) (e : I → C) (k : Grid C m) :
    ∑ a, weightOn R e a * power a k = multiplierOn R e k := by
  simp only [weightOn, sum_mul, mul_assoc]
  rw [sum_comm]
  have he (j : Grid C m) : (∑ a : Grid C m, tableCoeff j a * power a k) =
      if j = k then 1 else 0 := table_identity j k
  simp [← mul_sum, he]

lemma mass_bound (R : (Fin m → C) → ℝ) (hR : ∀ z, |R z| ≤ 1)
    (e : I → C) :
    (∑ a, |weightOn R e a|) ≤ colorConstant C m := by
  unfold colorConstant
  rw [sum_comm]
  unfold weightOn
  refine sum_le_sum fun a _ => ?_
  refine (abs_sum_le_sum_abs (fun j : Grid C m => multiplierOn R e j * tableCoeff j a) univ).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (multiplier_bound R hR e j)

def evaluation (ν : Measure S) (e : I → C) (a : Grid C m)
    (h : (Fin m → S) → ℝ) (x : I → S) :=
  ∑ v : Index I m, power a (profile e v) * component ν h x v

def weightedSum (R : (Fin m → C) → ℝ) (h : (Fin m → S) → ℝ) (e : I → C) (x : I → S) :=
  ∑ i : Fin m ↪ I, R (e ∘ i) * h (x ∘ i)

/-- Each retention rate corresponds to one color. -/
lemma expand (ν : Measure S) [IsProbabilityMeasure ν] (R : (Fin m → C) → ℝ) (e : I → C)
    {h : (Fin m → S) → ℝ} (hs : ∀ x (p : Equiv.Perm (Fin m)), h (x ∘ p) = h x)
    (x : I → S) : weightedSum R h e x = ∑ a, weightOn R e a * evaluation ν e a h x := by
  have h1 : weightedSum R h e x = ∑ v : Index I m, factorOn R e v * component ν h x v := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [weightedSum, factorOn, component, projection, ← mul_sum, reconstruct]
  rw [h1, replace_weights R e _ (fun _ _ h => component_eq hs x h)]
  simp only [evaluation, mul_sum, ← mul_assoc]
  rw [sum_comm (f := fun a v => weightOn R e a * power a (profile e v) * component ν h x v)]
  simp only [← sum_mul, interpolate_weights, multiplier_profile]

/-- Keep each observation independently at the rate for its color. -/
def colored (e : I → C) (a : Grid C m) (w : I → Bool) :=
  ∏ i, coin (grid (a (e i))) (w i)

omit [Fintype C] in
lemma colored_nonneg (e : I → C) (a : Grid C m) (w : I → Bool) : 0 ≤ colored e a w := by
  apply prod_nonneg
  intro i _
  have ht := grid_mem (a (e i))
  unfold coin
  split
  · exact ht.1
  · exact sub_nonneg.mpr ht.2

omit [Fintype C] in
lemma colored_sum (e : I → C) (a : Grid C m) : ∑ w, colored e a w = 1 := by
  unfold colored
  rw [← Fintype.prod_sum (fun i : I => coin (grid (a (e i))))]
  simp [coin]

def chosen (w : I → Bool) := univ.filter fun i => w i = true

lemma hit (e : I → C) (a : Grid C m) (v : Index I m) :
    (∑ w, colored e a w * if active v ⊆ chosen w then 1 else 0) = power a (profile e v) := by
  let A := active v
  let f (i : I) (b : Bool) := coin (grid (a (e i))) b * if i ∈ A then gate b else 1
  have h1 (i : I) : (∑ b, f i b) = if i ∈ A then grid (a (e i)) else 1 := by
    by_cases hi : i ∈ A <;> simp [f, coin, gate, hi]
  have h2 (w : I → Bool) : (∏ i, f i (w i)) =
      colored e a w * if active v ⊆ chosen w then 1 else 0 := by
    simp only [f, colored, prod_mul_distrib, prod_ite_mem, univ_inter]
    congr 1
    simp [gate, prod_ite_zero, subset_iff, chosen, A]
  simp_rw [← h2]
  rw [← Fintype.prod_sum f]
  simp only [h1, prod_ite_mem, univ_inter]
  rw [← prod_fiberwise A e]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_congr rfl (g := fun _ => grid (a b)) (fun i hi => by rw [(mem_filter.mp hi).2]),
    prod_const]
  rfl

def resample (ν : Measure S) (e : I → C) (a : Grid C m) (f : (I → S) → ℝ) (x : I → S) :=
  ∑ w, colored e a w * Hoeffding.average ν (chosen w) f x

omit [IsProbabilityMeasure ν] in
lemma evaluating (e : I → C) (a : Grid C m) (h : (Fin m → S) → ℝ) (x : I → S) :
    evaluation ν e a h x = ∑ w, colored e a w *
      ∑ i : Fin m ↪ I, Hoeffding.average ν (slots (chosen w) i) h (x ∘ i) := by
  unfold evaluation
  simp_rw [← hit, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, Fintype.sum_prod_type, sum_comm]
  simp only [active, component, subset_sum]
  congr 1

lemma unsigned_average {h : (Fin m → S) → ℝ}
    (hi : Integrable h (law (Fin m) ν)) (w : I → Bool) :
    ∀ᵐ x ∂law I ν, (∑ i : Fin m ↪ I, Hoeffding.average ν (slots (chosen w) i) h (x ∘ i)) =
      Hoeffding.average ν (chosen w) (U h) x := by
  have he : keep (fun _ => true) w = chosen w := by ext; simp [keep, chosen]
  simpa [he, signedAverage, randomized, U, Hoeffding.average] using
    conditional_average ∅ hi (fun _ => true) w

lemma from_unsigned (R : (Fin m → C) → ℝ) (e : I → C) {h : (Fin m → S) → ℝ}
    (hs : ∀ x (p : Equiv.Perm (Fin m)), h (x ∘ p) = h x)
    (hi : Integrable h (law (Fin m) ν)) :
    ∀ᵐ x ∂law I ν, weightedSum R h e x = ∑ a, weightOn R e a * resample ν e a (U h) x := by
  filter_upwards [ae_all_iff.mpr (unsigned_average (I := I) hi)] with x hx
  rw [expand ν R e hs]
  refine sum_congr rfl fun a _ => ?_
  simp only [evaluating, hx, resample]

variable {K : Type*} [Countable K] {p : ℝ}

omit [Fintype C] in
lemma resample_measurable (e : I → C) (a : Grid C m) {f : (I → S) → ℝ} (hf : Measurable f) :
    Measurable (resample ν e a f) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (conditional_measurable _ hf)

omit [Fintype C] in
lemma resample_bound (e : I → C) (a : Grid C m) (hp : 1 ≤ p)
    (F : K → (I → S) → ℝ) (hf : ∀ k, Measurable (F k)) :
    moment p (law I ν) (fun k => resample ν e a (F k)) ≤ moment p (law I ν) F := by
  let T (w : I → Bool) (k : K) := Hoeffding.average ν (chosen w) (F k)
  have hw := colored_nonneg e a
  refine (positive_mix (law I ν) hp (colored e a) hw (colored_sum e a) T
    (fun w k => conditional_measurable _ (hf k))).trans ?_
  exact weighted_le _ hw (colored_sum e a) _ (fun w => contraction (chosen w) hp F hf)

lemma U_measurable {h : (Fin m → S) → ℝ} (hh : Measurable h) :
    Measurable (U (I := I) h) :=
  Finset.measurable_fun_sum _ fun i _ =>
    hh.comp (Measurable.of_eval fun j => measurable_pi_apply (i j))

/-- For a bounded function of the ordered colors, the comparison constant
depends only on the order and the number of colors. -/
theorem weighted_upper (R : (Fin m → C) → ℝ) (hR : ∀ z, |R z| ≤ 1)
    (e : I → C) (hp : 1 ≤ p) (H : K → (Fin m → S) → ℝ)
    (hm : ∀ k, Measurable (H k)) (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k x (q : Equiv.Perm (Fin m)), H k (x ∘ q) = H k x) :
    moment p (law I ν) (fun k => weightedSum R (H k) e) ≤
      ENNReal.ofReal ((colorConstant C m)^p) * moment p (law I ν) (fun k => U (H k)) := by
  let T (a : Grid C m) (k : K) := resample ν e a (U (H k))
  have hme (k : K) : Measurable (U (I := I) (H k)) := U_measurable (hm k)
  have he : moment p (law I ν) (fun k => weightedSum R (H k) e) =
      moment p (law I ν) (fun k x => ∑ a, weightOn R e a * T a k x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun k => from_unsigned R e (hs k) (hi k))] with x hx
    exact iSup_congr fun k => by simp only [hx k, T]
  rw [he]
  refine (bound_with_signs _ hp _ T (fun a k => resample_measurable e a (hme k))
    (fun a => resample_bound e a hp _ hme)).trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (sum_nonneg fun _ _ => abs_nonneg _) ?_ (by linarith))) _
  exact mass_bound R hR e

def slotSign (R : Finset (Fin m)) (z : Fin m → Bool) := ∏ j ∈ R, sign (z j)

lemma slotSign_abs (R : Finset (Fin m)) (z : Fin m → Bool) : |slotSign R z| = 1 := by
  have he (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  simp [slotSign, abs_prod, he]

/-- For a fixed sign on each observation, signing any subset of the kernel
positions costs a constant depending only on the order. -/
theorem upper_fixed (R : Finset (Fin m)) (e : I → Bool) (hp : 1 ≤ p) (H : K → (Fin m → S) → ℝ)
    (hm : ∀ k, Measurable (H k)) (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k x (q : Equiv.Perm (Fin m)), H k (x ∘ q) = H k x) :
    moment p (law I ν) (fun k => randomized R (H k) e) ≤
      ENNReal.ofReal ((colorConstant Bool m)^p) * moment p (law I ν) (fun k => U (H k)) := by
  have ht := weighted_upper (I := I) (slotSign R) (fun z => (slotSign_abs R z).le) e hp H hm hi hs
  have he (k : K) : weightedSum (slotSign R) (H k) e = randomized R (H k) e := by
    funext x
    simp only [weightedSum, randomized, slotSign, prod_map, Function.comp_apply]
  simpa only [he] using ht

/-- The fixed-sign inequality also bounds the moment averaged over signs.
No vanishing of lower projections is needed in this direction. -/
theorem upper (R : Finset (Fin m)) (hp : 1 ≤ p) (H : K → (Fin m → S) → ℝ)
    (hm : ∀ k, Measurable (H k)) (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k x (q : Equiv.Perm (Fin m)), H k (x ∘ q) = H k x) :
    randomizedMoment (I := I) p (law I ν) (fun e k => randomized R (H k) e) ≤
      ENNReal.ofReal ((colorConstant Bool m)^p) * moment p (law I ν) (fun k => U (H k)) := by
  let q := fun _ : I → Bool => (Fintype.card (I → Bool) : ℝ)⁻¹
  have hq : ∑ e, q e = 1 := by simp [q]
  exact weighted_le q (fun _ => by unfold q; positivity) hq _
    (fun e => upper_fixed R e hp H hm hi hs)

omit [Countable K] in
lemma real_scale {A : Type*} [MeasurableSpace A] {C : ℝ} (hc : 0 ≤ C) (ρ : Measure A)
    (F : K → A → ℝ) :
    (∫⁻ x, ⨆ k, ENNReal.ofReal ((C * |F k x|)^p) ∂ρ) =
      ENNReal.ofReal (C^p) * moment p ρ F := by
  unfold moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun k => ?_
  rw [Real.mul_rpow hc (abs_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]

end SomeBounds.Decoupling.Partial
