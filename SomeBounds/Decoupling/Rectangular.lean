module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Option

/-!
# Rectangular sums with fixed signs

For comparison with Giné, Theorem 2.8, signed_tail states its range
explicitly. For the unsigned comparison only the actual subset sums of block sizes
need to be tested. A gap among those sizes can remove the lower endpoint.

A label either belongs to a block or stays in the common initial sample.
Choose one sign for each block and keep all labels of the chosen sign.
Alternating these ordinary sums cancels every tuple missing a block.
-/
open Finset MeasureTheory
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Rectangular

variable {m : ℕ} {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def sign (b : Bool) : ℝ := if b then 1 else -1

def weight (a : Fin m → Bool) : ℝ := ∏ j, sign (a j)

def block (c : I → Option (Fin m)) (e : I → Bool) (a : Fin m → Bool) : Finset I :=
  univ.filter fun i => ∀ k, c i = some k → e i = a k

def ordinary (A : Finset I) (f : (Fin m ↪ I) → E) : E :=
  ∑ i : Fin m ↪ I, if ∀ j, i j ∈ A then f i else 0

def rectangle (c : I → Option (Fin m)) (e : I → Bool) (f : (Fin m ↪ I) → E) : E :=
  ∑ i : Fin m ↪ I, if ∀ j, c (i j) = some j then weight (e ∘ i) • f i else 0

private def flip (k : Fin m) : Equiv.Perm (Fin m → Bool) where
  toFun a j := if j = k then !(a j) else a j
  invFun a j := if j = k then !(a j) else a j
  left_inv a := by funext j; by_cases h : j = k <;> simp [h]
  right_inv a := by funext j; by_cases h : j = k <;> simp [h]

private lemma flip_weight (a : Fin m → Bool) (k : Fin m) :
    weight (flip k a) = - weight a := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ (fun j => sign (a j)) (mem_univ k)]
  have h : (∏ j ∈ univ.erase k, sign (flip k a j)) =
      ∏ j ∈ univ.erase k, sign (a j) := by
    exact prod_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1]
  rw [h]
  cases ha : a k <;> simp [flip, sign, ha]

variable (c : I → Option (Fin m)) (e : I → Bool) (i : Fin m ↪ I)

private def contribution (v : E) (a : Fin m → Bool) : E :=
  weight a • (if ∀ j, i j ∈ block c e a then v else 0)

omit [Fintype I] in
private lemma permute (hs : ∀ k, ∃ j, c (i j) = some k) :
    ∃ p : Equiv.Perm (Fin m), ∀ j, c (i j) = some (p j) := by
  choose b hb using hs
  have hi : Function.Injective b := by
    intro j k h
    exact Option.some.inj ((hb j).symm.trans (by rw [h, hb]))
  let q := Equiv.ofBijective b (Finite.injective_iff_bijective.mp hi)
  exact ⟨q.symm, fun j => by
    have h : c (i (q (q.symm j))) = some (q.symm j) := hb _
    rwa [q.apply_symm_apply] at h⟩

private lemma cancel (v : E) (k : Fin m) (hk : ∀ j, c (i j) ≠ some k) :
    ∑ a, contribution c e i v a = 0 := by
  have h (a : Fin m → Bool) (j : Fin m) :
      i j ∈ block c e (flip k a) ↔ i j ∈ block c e a := by
    simp only [block, mem_filter, mem_univ, true_and]
    have ht (l : Fin m) (hl : c (i j) = some l) : (flip k a) l = a l := by
      have hn : l ≠ k := by rintro rfl; exact hk j hl
      simp [flip, hn]
    exact forall_congr' fun l => forall_congr' fun hl => by rw [ht l hl]
  have eq : (∑ a, contribution c e i v a) = -(∑ a, contribution c e i v a) := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (flip k) _ _ fun a => ?_
    simp only [contribution, flip_weight, h, neg_smul, neg_neg]
  have hz : (2 : ℝ) • (∑ a, contribution c e i v a) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp eq
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private lemma retain (v : E) (p : Equiv.Perm (Fin m)) (hp : ∀ j, c (i j) = some (p j)) :
    ∑ a, contribution c e i v a = weight (e ∘ i) • v := by
  let b : Fin m → Bool := fun k => e (i (p.symm k))
  have hall (a : Fin m → Bool) : (∀ j, i j ∈ block c e a) ↔ b = a := by
    simp [block, hp]
    constructor
    · exact fun h => funext fun k => by simpa [b] using h (p.symm k)
    · rintro rfl j
      simp [b]
  have hw : weight b = weight (e ∘ i) := Equiv.prod_comp p.symm (fun j => sign (e (i j)))
  simp [contribution, hall, hw]

private lemma single (v : E) :
    ∑ a, contribution c e i v a =
      ∑ p : Equiv.Perm (Fin m), if ∀ j, c (i j) = some (p j) then
        weight (e ∘ i) • v else 0 := by
  by_cases hs : ∀ k, ∃ j, c (i j) = some k
  · obtain ⟨p, hp⟩ := permute c i hs
    rw [retain c e i v p hp]
    have he (q : Equiv.Perm (Fin m)) : (∀ j, c (i j) = some (q j)) ↔ p = q :=
      ⟨fun h => Equiv.ext fun j => Option.some.inj ((hp j).symm.trans (h j)), by rintro rfl; exact hp⟩
    simp [he]
  · push Not at hs
    obtain ⟨k,hk⟩ := hs
    rw [cancel c e i v k hk]
    symm
    refine sum_eq_zero fun p _ => ite_eq_right fun hp => ?_
    exact hk (p.symm k) (by simpa using hp (p.symm k))

def Symmetric (f : (Fin m ↪ I) → E) : Prop :=
  ∀ (i : Fin m ↪ I) (p : Equiv.Perm (Fin m)), f (p.toEmbedding.trans i) = f i

private lemma reorder {f : (Fin m ↪ I) → E} (hs : Symmetric f) (p : Equiv.Perm (Fin m)) :
    (∑ i : Fin m ↪ I, if ∀ j, c (i j) = some (p j) then weight (e ∘ i) • f i else 0) =
      rectangle c e f := by
  symm
  refine Fintype.sum_equiv (p.symm.embeddingCongr (Equiv.refl I)) _ _ fun i => ?_
  have he : (∀ j, c (i (p j)) = some (p j)) ↔ ∀ j, c (i j) = some j :=
    ⟨fun h j => by simpa using h (p.symm j), fun h j => h (p j)⟩
  have hw : weight (e ∘ (p.toEmbedding.trans i)) = weight (e ∘ i) :=
    Equiv.prod_comp p fun j => sign (e (i j))
  change _ = if ∀ j, c (i (p j)) = some (p j) then
    weight (e ∘ (p.toEmbedding.trans i)) • f (p.toEmbedding.trans i) else 0
  simp only [he, hw, hs i p]

theorem expansion {f : (Fin m ↪ I) → E} (hs : Symmetric f) :
    (∑ a, weight a • ordinary (block c e a) f) =
      (m.factorial : ℝ) • rectangle c e f := by
  calc
    _ = ∑ i, ∑ a, contribution c e i (f i) a := by
      simp only [contribution, ordinary, smul_sum]
      rw [sum_comm]
    _ = _ := by
      simp only [single]
      rw [sum_comm]
      simp only [reorder c e hs, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]

lemma abs_weight (a : Fin m → Bool) : |weight a| = 1 := by
  have h (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  simp [weight, Finset.abs_prod, h]

theorem witness {f : (Fin m ↪ I) → E} (hs : Symmetric f) {t : ℝ}
    (ht : 2^m * t / m.factorial ≤ ‖rectangle c e f‖) :
    ∃ a, t ≤ ‖ordinary (block c e a) f‖ := by
  by_contra! hn
  have h : ‖(m.factorial : ℝ) • rectangle c e f‖ < 2^m * t := by
    rw [← expansion c e hs]
    apply lt_of_le_of_lt (norm_sum_le _ _)
    calc
      _ < ∑ _ : Fin m → Bool, t := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_weight, one_mul]
        exact hn a
      _ = _ := by simp
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] at h
  exact h.not_ge ((div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp ht)

variable {H : Type*}

/-- The largest of finitely many ordinary suprema suffices even if no
single kernel attains the rectangular supremum. -/
theorem class_witness (f : H → (Fin m ↪ I) → E) (hs : ∀ l, Symmetric (f l)) {t : ℝ}
    (ht : ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖rectangle c e (f l)‖) :
    ∃ a, ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖ordinary (block c e a) (f l)‖ := by
  let M (a : Fin m → Bool) := ⨆ l, ENNReal.ofReal ‖ordinary (block c e a) (f l)‖
  obtain ⟨a,_,ha⟩ := exists_max_image univ M univ_nonempty
  refine ⟨a, ?_⟩
  change ENNReal.ofReal t ≤ M a
  by_contra! hn
  have hp : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt hn)
  have hf : M a ≠ ∞ := (hn.trans_le le_top).ne
  have hl := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hn
  rw [ENNReal.toReal_ofReal hp.le] at hl
  obtain ⟨u,hu,hut⟩ := exists_between hl
  have hlt : ENNReal.ofReal (2^m * u / m.factorial) <
      ENNReal.ofReal (2^m * t / m.factorial) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hut (by positivity)) (by positivity)
  apply hlt.not_ge
  refine ht.trans (iSup_le fun l => ENNReal.ofReal_le_ofReal ?_)
  by_contra! hc
  obtain ⟨b,hb⟩ := witness c e (hs l) hc.le
  have hm : ENNReal.ofReal ‖ordinary (block c e b) (f l)‖ ≤ M a := by
    apply le_trans _ (ha b (mem_univ b))
    exact le_iSup (fun k => ENNReal.ofReal ‖ordinary (block c e b) (f k)‖) l
  exact hu.not_ge (hb.trans ((ENNReal.ofReal_le_iff_le_toReal hf).mp hm))

/-- The one-sided bound is uniform in the signs. Each choice of signs
in the blocks contributes just one ordinary sum. -/
theorem tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → H → (Fin m ↪ I) → E) (hs : ∀ x l, Symmetric (F x l)) (t : ℝ) {B : ℝ≥0∞}
    (hb : ∀ a, μ {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖ordinary (block c e a) (F x l)‖} ≤ B) :
    μ {x | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖rectangle c e (F x l)‖} ≤ 2^m * B := by
  let A (a : Fin m → Bool) := {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖ordinary (block c e a) (F x l)‖}
  calc
    _ ≤ μ (⋃ a, A a) := measure_mono fun x hx => Set.mem_iUnion.mpr (class_witness c e (F x) (hs x) hx)
    _ ≤ ∑' a, μ (A a) := measure_iUnion_le A
    _ ≤ ∑ _ : Fin m → Bool, B := by
      rw [tsum_fintype]
      exact sum_le_sum fun a _ => hb a
    _ = _ := by simp

open ProbabilityTheory
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
abbrev law (I : Type*) [Fintype I] (ν : Measure S) := Measure.pi fun _ : I => ν

def entries (h : (Fin m → S) → E) (x : I → S) (i : Fin m ↪ I) := h (x ∘ i)

def sumOn (k : ℕ) (h : (Fin m → S) → E) (x : Fin k → S) :=
  ∑ i : Fin m ↪ Fin k, entries h x i

private lemma extract {J : Type*} [Fintype J] (u : J ↪ I) :
    MeasurePreserving (fun x : I → S => x ∘ u) (law I ν) (law J ν) := by
  have hi : iIndepFun (fun a : I => fun x : I → S => x a) (law I ν) :=
    iIndepFun_pi (μ := fun _ => ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (u j)), ?_⟩
  have h := (hi.precomp u.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (u j)).aemeasurable)
  refine h.trans (congrArg (fun Q : J → Measure S => Measure.pi Q) ?_)
  exact funext (fun j => (measurePreserving_eval (fun _ : I => ν) (u j)).map_eq)

omit [NormedSpace ℝ E] [MeasurableSpace S] in
lemma ordinary_extract (A : Finset I) (h : (Fin m → S) → E) (x : I → S) :
    ordinary A (entries h x) = sumOn A.card h (fun j => x (A.equivFin.symm j)) := by
  let u : Fin A.card ↪ I := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  unfold ordinary sumOn
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => i.trans u)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, fun j => (A.equivFin.symm (i j)).property⟩)
    (fun i _ k _ he => Function.Embedding.ext fun j => u.injective (congrArg (· j) he))
    ?_ (fun i _ => rfl)
  intro i hi
  let b := i.codRestrict (A : Set I) (mem_filter.mp hi).2
  refine ⟨b.trans A.equivFin.toEmbedding, mem_univ _, Function.Embedding.ext fun j => ?_⟩
  change (A.equivFin.symm (A.equivFin (b j))).val = i j
  rw [Equiv.symm_apply_apply]
  rfl

/-- The tail of a rectangular sum is controlled by the ordinary tails at
the sizes of the selected sets. The signs may be arbitrary and fixed. -/
theorem iid (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → E) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (t : ℝ) {B : ℝ≥0∞}
    (hb : ∀ a, let k := (block c e a).card; law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    law I ν {x | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖rectangle c e (entries (h l) x)‖} ≤ 2^m * B := by
  refine tail c e (law I ν) (fun x l => entries (h l) x) (fun x l i p => hs l (x ∘ i) p) t (fun a => ?_)
  let A := block c e a
  let u : Fin A.card ↪ I := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  simp only [ordinary_extract]
  exact ((extract (ν := ν) u).measure_preimage_le {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn A.card (h l) x‖}).trans (hb a)

variable {D : Fin m → Type*} [∀ j, Fintype (D j)]

abbrev Labels (b : ℕ) (D : Fin m → Type*) := Fin b ⊕ (Σ j, D j)

def tag (b : ℕ) (D : Fin m → Type*) : Labels b D → Option (Fin m)
  | .inl _ => none
  | .inr p => some p.1

def select (b : ℕ) (u : ∀ j, D j) : Fin m ↪ Labels b D where
  toFun j := Sum.inr ⟨j, u j⟩
  inj' := fun _ _ h => congrArg Sigma.fst (Sum.inr.inj h)

def productSum (e : (j : Fin m) → D j → Bool) (h : (Fin m → S) → E)
    (y : (Σ j, D j) → S) : E :=
  ∑ u : ∀ j, D j, weight (fun j => e j (u j)) • h (fun j => y ⟨j, u j⟩)

def extend (b : ℕ) (e : (j : Fin m) → D j → Bool) : Labels b D → Bool
  | .inl _ => true
  | .inr p => e p.1 p.2

omit [∀ j, Fintype (D j)] in
private lemma select_eq {b : ℕ} {j : Fin m} (l : Labels b D) (hl : tag b D l = some j) :
    ∃ d : D j, Sum.inr (α := Fin b) (Sigma.mk j d) = l := by
  rcases l with a | ⟨k, d⟩
  · simp [tag] at hl
  · change some k = some j at hl
    obtain rfl := Option.some.inj hl
    exact ⟨d,rfl⟩

omit [MeasurableSpace S] in
lemma product_eq (b : ℕ) (e : (j : Fin m) → D j → Bool) (h : (Fin m → S) → E)
    (x : Labels b D → S) :
    productSum e h (x ∘ Sum.inr) = rectangle (tag b D) (extend b e) (entries h x) := by
  unfold productSum rectangle
  rw [← sum_filter]
  refine sum_bij (fun u _ => select b u)
    (fun u _ => mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩) ?_ ?_ (fun _ _ => rfl)
  · intro u _ v _ h
    funext j
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg (· j) h))).2
  · intro i hi
    choose u hu using fun j => select_eq (i j) ((mem_filter.mp hi).2 j)
    exact ⟨u, mem_univ _, Function.Embedding.ext hu⟩

lemma sizes (b : ℕ) (e : (j : Fin m) → D j → Bool) (a : Fin m → Bool) :
    b ≤ (block (tag b D) (extend b e) a).card ∧
      (block (tag b D) (extend b e) a).card ≤ b + ∑ j, Fintype.card (D j) := by
  constructor
  · let u : Fin b ↪ Labels b D := ⟨Sum.inl, Sum.inl_injective⟩
    have hl : univ.map u ⊆ block (tag b D) (extend b e) a := by
      intro i hi
      obtain ⟨l,_,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, fun k h => by cases h⟩
    simpa using card_le_card hl
  · simpa [Labels, Fintype.card_sigma] using card_le_univ (block (tag b D) (extend b e) a)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma measurable_product (e : (j : Fin m) → D j → Bool)
    {h : (Fin m → S) → E} (hh : Measurable h) : Measurable (productSum e h) := by
  exact Finset.measurable_fun_sum _ fun u _ =>
    (hh.comp (Measurable.of_eval fun j => measurable_pi_apply (Sigma.mk j (u j)))).const_smul _

variable [Countable H]

/-- Only the sizes selected by individual sign patterns are needed. -/
theorem selected_tail (ν : Measure S) [IsProbabilityMeasure ν] (b : ℕ)
    (e : (j : Fin m) → D j → Bool)
    {h : H → (Fin m → S) → E} (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (t : ℝ) {B : ℝ≥0∞}
    (hb : ∀ a, let k := (block (tag b D) (extend b e) a).card;
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    law (Σ j, D j) ν {y | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖productSum e (h l) y‖} ≤ 2^m * B := by
  let u : (Σ j, D j) ↪ Labels b D := ⟨Sum.inr, Sum.inr_injective⟩
  have hmeas : MeasurableSet {y | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖productSum e (h l) y‖} :=
    measurableSet_le measurable_const (Measurable.iSup fun l => (measurable_product e (hh l)).norm.ennreal_ofReal)
  rw [← (extract (ν := ν) u).measure_preimage hmeas.nullMeasurableSet]
  change law (Labels b D) ν
    {x | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖productSum e (h l) (x ∘ Sum.inr)‖} ≤ _
  simp only [product_eq]
  exact iid _ _ ν h hs t hb

/-- The sets indexing two slots may coincide. The slot is part of the
sample label, so observations from different slots are independent. -/
theorem product_tail (ν : Measure S) [IsProbabilityMeasure ν] (b : ℕ)
    (e : (j : Fin m) → D j → Bool)
    {h : H → (Fin m → S) → E} (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (t : ℝ) {B : ℝ≥0∞}
    (hb : ∀ k, b ≤ k → k ≤ b + ∑ j, Fintype.card (D j) →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    law (Σ j, D j) ν {y | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖productSum e (h l) y‖} ≤ 2^m * B := by
  exact selected_tail ν b e hh hs t (fun a => hb _ (sizes b e a).1 (sizes b e a).2)

variable {R : Type*} [Countable R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Any distribution of signs independent of the observations is allowed.
Signs may be shared between slots. -/
theorem random_tail (ν : Measure S) [IsProbabilityMeasure ν] (b : ℕ)
    (ρ : Measure R) [IsProbabilityMeasure ρ] (e : R → (j : Fin m) → D j → Bool)
    {h : H → (Fin m → S) → E} (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (t : ℝ) {B : ℝ≥0∞}
    (hb : ∀ k, b ≤ k → k ≤ b + ∑ j, Fintype.card (D j) →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    (ρ.prod (law (Σ j, D j) ν))
      {z | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖productSum (e z.1) (h l) z.2‖} ≤ 2^m * B := by
  have hm (l : H) : Measurable (fun z : R × ((Σ j, D j) → S) => productSum (e z.1) (h l) z.2) :=
    measurable_from_prod_countable_right fun r => measurable_product (e r) (hh l)
  rw [Measure.prod_apply (measurableSet_le measurable_const (Measurable.iSup fun l => (hm l).norm.ennreal_ofReal))]
  refine (lintegral_mono (g := fun _ => 2^m * B) (fun r => product_tail ν b (e r) hh hs t hb)).trans ?_
  simp

omit [Countable H] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma short_tail (ν : Measure S) (h : H → (Fin m → S) → E) {k : ℕ} (ho : k < m)
    {t : ℝ} (ht : 0 < t) :
    law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} = 0 := by
  let : IsEmpty (Fin m ↪ Fin k) := ⟨fun i => ho.not_ge (by
    simpa using Fintype.card_le_of_injective i i.injective)⟩
  have hz (l : H) (x : Fin k → S) : sumOn k (h l) x = 0 := by simp [sumOn]
  simp [hz, ht.not_ge, ENNReal.ofReal_eq_zero]

/-- The strict lower endpoint is harmless when the initial sample is
empty. When it is nonempty, add one extra observation to the common
sample. There is room for this whenever the order is at least two. -/
theorem signed_tail (ν : Measure S) [IsProbabilityMeasure ν] (n₀ n : ℕ) (hn : n₀ < n)
    (ho : 0 < m) (room : n₀ = 0 ∨ 2 ≤ m)
    (ρ : Measure R) [IsProbabilityMeasure ρ] (e : R → Fin (n - n₀) → Bool)
    {h : H → (Fin m → S) → E} (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ k, n₀ < k → k ≤ n*m → law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    (ρ.prod (law (Σ _ : Fin m, Fin (n - n₀)) ν))
      {z | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖productSum (D := fun _ => Fin (n - n₀))
        (fun _ => e z.1) (h l) z.2‖} ≤ 2^m * B := by
  let b := if n₀ = 0 then 0 else n₀ + 1
  refine random_tail ν b ρ (fun r _ => e r) hh hs t fun k hlo hhi => ?_
  have le : b + m * (n - n₀) ≤ n*m := by
    have he : n*m = m*n₀ + m*(n-n₀) := by rw [← mul_add, Nat.add_sub_of_le hn.le, mul_comm]
    rw [he]
    refine Nat.add_le_add_right ?_ _
    by_cases h0 : n₀ = 0
    · simp [b,h0]
    have hh' := room.resolve_left h0
    simp only [b, ite_eq_right h0]
    have hmul := Nat.mul_le_mul_right n₀ hh'
    omega
  have hk : k ≤ n*m := (show k ≤ b + m * (n - n₀) by simpa using hhi).trans le
  by_cases h0 : n₀ = 0
  · subst n₀
    rcases k with _ | k
    · rw [short_tail ν h ho ht]
      exact bot_le
    · exact hb _ (Nat.succ_pos _) hk
  · exact hb _ (by simpa [b,h0] using hlo) hk

def unsigned (D : Fin m → Type*) [∀ j, Fintype (D j)]
    (h : (Fin m → S) → E) (y : (Σ j, D j) → S) : E :=
  ∑ u : ∀ j, D j, h (fun j => y ⟨j, u j⟩)

/-- Any initial size b is allowed when the comparison includes b.
For b < m, the ordinary sum at size b is empty, so the comparison
only needs the strictly larger sample sizes. -/
theorem unsigned_tail (ν : Measure S) [IsProbabilityMeasure ν] (b : ℕ)
    {h : H → (Fin m → S) → E} (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ k, max b m ≤ k → k ≤ b + ∑ j, Fintype.card (D j) →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    law (Σ j, D j) ν {y | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖unsigned D (h l) y‖} ≤ 2^m * B := by
  have ha (k : ℕ) (hl : b ≤ k) (hu : k ≤ b + ∑ j, Fintype.card (D j)) :
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B := by
    rcases lt_or_ge k m with hk | hk
    · rw [short_tail ν h hk ht]
      exact bot_le
    exact hb k (max_le hl hk) hu
  simpa [productSum, weight, sign, unsigned] using
    product_tail ν b (D := D) (fun _ _ => true) hh hs t ha

lemma selected_size (b : ℕ) (a : Fin m → Bool) :
    (block (tag b D) (extend b (D := D) (fun _ _ => true)) a).card =
      b + ∑ j ∈ univ.filter (fun j => a j = true), Fintype.card (D j) := by
  let P (i : Labels b D) := ∀ j, tag b D i = some j →
    extend b (D := D) (fun _ _ => true) i = a j
  have h : (univ.filter P).card = ∑ i, if P i then 1 else 0 := by
    rw [← sum_filter]
    simp
  change (univ.filter P).card = _
  rw [h, Fintype.sum_sum_type, Fintype.sum_sigma, sum_filter]
  simp [P, tag, extend, eq_comm (a := true)]

/-- The common sample can have any size b up to the stated initial
size. The strict bound follows if all selected sums are either empty
because their order is too high, or large enough to be in range. -/
theorem unsigned_gap (ν : Measure S) [IsProbabilityMeasure ν] (n₀ b : ℕ) (hle : b ≤ n₀)
    (hgap : ∀ J : Finset (Fin m), b + ∑ j ∈ J, Fintype.card (D j) < m ∨
      n₀ < b + ∑ j ∈ J, Fintype.card (D j))
    {h : H → (Fin m → S) → E} (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    law (Σ j, D j) ν {y | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖unsigned D (h l) y‖} ≤ 2^m * B := by
  let e := fun (j : Fin m) (_ : D j) => true
  have ha (a : Fin m → Bool) :
      let k := (block (tag b D) (extend b e) a).card
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B := by
    have hhigh := (sizes b e a).2.trans (Nat.add_le_add_right hle _)
    dsimp only
    have he := selected_size (D := D) b a
    have hg := hgap (univ.filter (fun j => a j = true))
    rw [← he] at hg
    rcases hg with hl|hl
    · rw [short_tail ν h hl ht]
      exact bot_le
    exact hb _ hl hhigh
  simpa [productSum, weight, sign, unsigned, e] using selected_tail ν b e hh hs t ha

/-- When the initial sum itself may be nonempty, use m-1 common
observations. A single selected block then takes us above n₀. -/
theorem unsigned_large (ν : Measure S) [IsProbabilityMeasure ν] (n₀ : ℕ)
    (ho : 0 < m) (hlarge : ∀ j, n₀ + 2 ≤ m + Fintype.card (D j))
    {h : H → (Fin m → S) → E} (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) →
      law (Fin k) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖} ≤ B) :
    law (Σ j, D j) ν {y | ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖unsigned D (h l) y‖} ≤ 2^m * B := by
  by_cases hn : n₀ < m
  · exact unsigned_tail ν n₀ hh hs ht
      (fun k hl hu => hb k (hn.trans_le ((le_max_right _ _).trans hl)) hu)
  refine unsigned_gap ν n₀ (m-1) (by omega) ?_ hh hs ht hb
  intro J
  rcases J.eq_empty_or_nonempty with hJ|⟨j,hj⟩
  · left
    simp only [hJ, sum_empty, add_zero]
    omega
  right
  have ha : Fintype.card (D j) ≤ ∑ l ∈ J, Fintype.card (D l) :=
    single_le_sum (f := fun l => Fintype.card (D l)) (fun _ _ => Nat.zero_le _) hj
  have hlt := hlarge j
  omega

end SomeBounds.Decoupling.Rectangular
