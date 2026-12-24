module

public import SomeBounds.Decoupling.Ordered
public import SomeBounds.Decoupling.PartitionChoice
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance

/-!
# Uniform partitions with prescribed block sizes

For a fixed ordered list of distinct blocks, choose one label from each block.
Every ordered tuple of distinct labels has the same chance of being selected.
Thus the average over partitions of the split statistic is the full statistic.

The variance bound centers each split by its own mean. It allows dependent
observations and kernels that depend on the labels. Independence is needed
for the block vectors. With identically distributed independent observations
and a common kernel, any one fixed split gives the same variance bound.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public noncomputable section

namespace SomeBounds.Decoupling.FixedPartition

variable {I B : Type*} {m : ℕ} {b : B → ℕ}

abbrev Part (I : Type*) (b : B → ℕ) :=
  {p : I → B // ∀ c, Nat.card {i // p i = c} = b c}

abbrev Aligned (p : I → B) (t : Fin m ↪ B) :=
  {i : Fin m ↪ I // ∀ j, p (i j) = t j}

def eligibleEquiv (p : I → B) (t : Fin m ↪ B) :
    Eligible p t ≃ Aligned p t where
  toFun x := ⟨⟨x.1, fun _ _ => x.2.2 _ _⟩, x.2.1⟩
  invFun i := ⟨i.1, i.2, fun _ _ h => i.1.injective h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def choiceEquiv (p : I → B) (t : Fin m ↪ B) :
    Choice p t ≃ Aligned p t :=
  let ht : ∀ a b, t a = t b → a = b := fun _ _ h => t.injective h
  (Equiv.mk (toTuple ht) toChoice (toChoice_toTuple ht) (toTuple_toChoice ht)).trans
    (eligibleEquiv p t)

variable [Fintype I] [Fintype B]

theorem available (hs : ∑ c, b c = Fintype.card I) : Nonempty (Part I b) := by
  let e : I ≃ Σ c, Fin (b c) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hs])
  refine ⟨fun i => (e i).1, fun c => ?_⟩
  let d : {x : Σ c, Fin (b c) // x.1 = c} ≃ Fin (b c) :=
    { toFun := fun x => Fin.cast (congrArg b x.2) x.1.2
      invFun := fun j => ⟨⟨c, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨a, j⟩, h⟩; change a = c at h; subst a; rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr ((e.subtypeEquiv (fun _ => Iff.rfl)).trans d)).trans
    (Nat.card_fin _)

omit [Fintype B] in
theorem aligned_card (p : Part I b) (t : Fin m ↪ B) :
    Fintype.card (Aligned p.val t) = ∏ j, b (t j) := by
  rw [← Fintype.card_congr (choiceEquiv p.val t), Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => (Nat.card_eq_fintype_card.symm.trans (p.2 (t j)))

def relabel (e : Equiv.Perm I) : Equiv.Perm (Part I b) :=
  (Equiv.arrowCongr e (Equiv.refl B)).subtypeEquiv fun p => by
    change (∀ c, Nat.card {i // p i = c} = b c) ↔ ∀ c, Nat.card {i // p (e.symm i) = c} = b c
    exact forall_congr' fun c => by
      rw [Nat.card_congr (e.subtypeEquiv (p := fun i => p i = c)
        (q := fun i => p (e.symm i) = c) (by simp))]

def splitSum (p : Part I b) (t : Fin m ↪ B) (f : (Fin m ↪ I) → ℝ) : ℝ :=
  ∑ i : Aligned p.val t, f i.val

def split (p : Part I b) (t : Fin m ↪ B) (f : (Fin m ↪ I) → ℝ) : ℝ :=
  splitSum p t f / (∏ j, b (t j) : ℕ)

def full (f : (Fin m ↪ I) → ℝ) : ℝ := orderedSum f / Fintype.card (Fin m ↪ I)

def avg {A : Type*} [Fintype A] (f : A → ℝ) := (∑ a, f a) / Fintype.card A

private def hit (p : Part I b) (t : Fin m ↪ B) (i : Fin m ↪ I) : ℝ :=
  if ∀ j, p.val (i j) = t j then 1 else 0

omit [Fintype B] in
private theorem hit_sum (p : Part I b) (t : Fin m ↪ B) (f : (Fin m ↪ I) → ℝ) :
    ∑ i, hit p t i * f i = ∑ i : Aligned p.val t, f i.val := by
  simp only [hit, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

private theorem symmetry (t : Fin m ↪ B) (i k : Fin m ↪ I) :
    ∑ p : Part I b, hit p t i = ∑ p : Part I b, hit p t k := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair i k i.injective k.injective
  apply Fintype.sum_equiv (relabel e)
  intro p
  change hit p t i = if ∀ j, p.val (e.symm (k j)) = t j then 1 else 0
  simp [hit, ← he]

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (r : ℝ) :
    avg (fun _ : A => r) = r := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [avg, mul_comm, h]

/-- Each tuple has the same coefficient. Evaluating on one fixes that coefficient. -/
theorem normalized (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (t : Fin m ↪ B) (f : (Fin m ↪ I) → ℝ) :
    avg (fun p : Part I b => split p t f) = full f := by
  let := available hs
  let p₀ := Classical.choice (available hs)
  have hd : 0 < ∏ j, b (t j) := Finset.prod_pos fun j _ => hb _
  have hex : Nonempty (Aligned p₀.val t) :=
    Fintype.card_pos_iff.mp (by rw [aligned_card p₀]; exact hd)
  let i₀ := (Classical.choice hex).val
  let : Nonempty (Fin m ↪ I) := ⟨i₀⟩
  let a := (∑ p : Part I b, hit p t i₀) / (∏ j, b (t j) : ℕ) / Fintype.card (Part I b)
  have lin (g : (Fin m ↪ I) → ℝ) :
      avg (fun p : Part I b => split p t g) = a * ∑ i, g i := by
    unfold avg split splitSum
    simp_rw [← hit_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, fun i => symmetry (b := b) t i i₀]
    rw [← Finset.mul_sum]
    unfold a
    ring
  have hd' : (↑(∏ j, b (t j) : ℕ) : ℝ) ≠ 0 := by positivity
  have ha := lin (fun _ => 1)
  have one (p : Part I b) : split p t (fun _ => 1) = 1 := by
    simp only [split, splitSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      aligned_card p, div_self hd']
  simp only [one, avg_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at ha
  rw [lin, show a = 1 / (Fintype.card (Fin m ↪ I) : ℝ) from
    (eq_div_iff (by positivity)).mpr ha.symm]
  unfold full orderedSum
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem lp_mean {A : Type*} [Fintype A] {X : A → Ω → ℝ}
    (h : ∀ i, MemLp (X i) 2 μ) (r : ℝ) :
    MemLp (fun ω => (∑ i, X i ω) / r) 2 μ := by
  simp only [div_eq_mul_inv]
  exact (memLp_finsetSum _ (f := X) fun i _ => h i).mul_const _

omit [IsProbabilityMeasure μ] in
theorem integral_avg {A : Type*} [Fintype A] {X : A → Ω → ℝ}
    (h : ∀ i, Integrable (X i) μ) :
    (∫ ω, avg (fun i => X i ω) ∂μ) = avg (fun i => ∫ ω, X i ω ∂μ) := by
  unfold avg
  rw [integral_div, integral_finsetSum _ (f := X) (fun i _ => h i)]

/-- Jensen applied to the separately centered random variables. -/
theorem variance_avg {A : Type*} [Fintype A] {X : A → Ω → ℝ}
    (h : ∀ i, MemLp (X i) 2 μ) :
    variance (fun ω => avg (fun i => X i ω)) μ ≤ avg (fun i => variance (X i) μ) := by
  let Z (i : A) (ω : Ω) := X i ω - ∫ x, X i x ∂μ
  have hz (i : A) : MemLp (Z i) 2 μ := (h i).sub (memLp_const _)
  have hc (ω : Ω) : avg (fun i => X i ω) - (∫ x, avg (fun i => X i x) ∂μ) =
      avg (fun i => Z i ω) := by
    rw [integral_avg (X := X) (fun i => (h i).integrable (by norm_num))]
    simp only [avg, Z, Finset.sum_sub_distrib, sub_div]
  have hv (i : A) : variance (X i) μ = ∫ ω, Z i ω ^ 2 ∂μ :=
    variance_eq_integral (h i).aemeasurable
  rw [variance_eq_integral (X := fun ω => avg (fun i => X i ω)) (lp_mean h _).aemeasurable]
  simp_rw [hc, hv]
  have hi (i : A) := (hz i).integrable_sq
  rw [← integral_avg (X := fun i ω => Z i ω ^ 2) hi]
  apply integral_mono (lp_mean hz _).integrable_sq
    ((integrable_finsetSum _ (fun i _ => hi i)).div_const _)
  intro ω
  simpa only [Finset.card_univ, avg] using
    (sum_div_card_sq_le_sum_sq_div_card (s := Finset.univ) (f := fun i => Z i ω))

omit [Fintype B] in
omit [IsProbabilityMeasure μ] in
theorem lp_split {f : (Fin m ↪ I) → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
    (p : Part I b) (t : Fin m ↪ B) :
    MemLp (fun ω => split p t (fun i => f i ω)) 2 μ :=
  lp_mean (X := fun i : Aligned p.val t => f i.val) (fun i => hf i.val) _

theorem variance_bound (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (t : Fin m ↪ B) {f : (Fin m ↪ I) → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    variance (fun ω => full (fun i => f i ω)) μ ≤
      avg (fun p : Part I b => variance (fun ω => split p t (fun i => f i ω)) μ) := by
  simp_rw [← normalized hb hs t]
  exact variance_avg (X := fun p ω => split p t (fun i => f i ω)) (fun p => lp_split hf p t)

variable {S : Type*} [MeasurableSpace S] {O : I → Ω → S}

/-- Enumerate each fiber in its prescribed size. -/
def slots (p : Part I b) (c : B) : Fin (b c) ≃ {i // p.val i = c} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, p.2 c])

def labels (p : Part I b) : (Σ c, Fin (b c)) ≃ I :=
  (Equiv.sigmaCongrRight (slots p)).trans (Equiv.sigmaFiberEquiv p.val)

def block (p : Part I b) (O : I → Ω → S) (c : B) (ω : Ω) (j : Fin (b c)) : S :=
  O (labels p ⟨c, j⟩) ω

omit [Fintype B] in
theorem block_label (p : Part I b) (c : B) (j : Fin (b c)) :
    p.val (labels p ⟨c, j⟩) = c := (slots p c j).property

omit [Fintype B] in
theorem independent_blocks (p : Part I b) (ho : iIndepFun O μ)
    (hm : ∀ i, Measurable (O i)) : iIndepFun (block p O) μ := by
  let X (a : Σ c, Fin (b c)) := O (labels p a)
  have hx : iIndepFun X μ := ho.precomp (labels p).injective
  have mx : ∀ a, Measurable (X a) := fun a => hm _
  have mb : ∀ c, Measurable (block p O c) := fun c => Measurable.of_eval (fun j => hm (labels p ⟨c, j⟩))
  have hc : (MeasurableEquiv.piCurry (fun c (_ : Fin (b c)) => S)) ∘
      (fun ω a => X a ω) = fun ω c => block p O c ω := rfl
  have : ∀ a, IsProbabilityMeasure (μ.map (X a)) := fun a =>
    ⟨by rw [Measure.map_apply (mx a) MeasurableSet.univ]; simp⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map mb, ← hc, ← Measure.map_map
    (MeasurableEquiv.measurable _) (show Measurable (fun ω a => X a ω) from .of_eval mx),
    (iIndepFun_iff_map_fun_eq_infinitePi_map mx).mp hx,
    Measure.infinitePi_map_piCurry (fun c j => μ.map (X ⟨c, j⟩))]
  congr 1
  funext c
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun j : Fin (b c) => X ⟨c, j⟩) (fun j => mx _)).mp
      (hx.precomp (fun _ _ h => by cases h; rfl))).symm

omit [Fintype B] in
theorem independent_selected (p : Part I b) (t : Fin m ↪ B) (ho : iIndepFun O μ)
    (hm : ∀ i, Measurable (O i)) : iIndepFun (fun j => block p O (t j)) μ :=
  (independent_blocks p ho hm).precomp t.injective

def statistic (p : Part I b) (t : Fin m ↪ B) (h : (Fin m → S) → ℝ) (x : I → S) :=
  split p t (fun i => h (fun j => x (i j)))

omit [Fintype B] in
omit [IsProbabilityMeasure μ] in
theorem split_law (p q : Part I b) (t : Fin m ↪ B)
    (ho : iIndepFun O μ) (hi : ∀ i j, IdentDistrib (O i) (O j) μ μ)
    {h : (Fin m → S) → ℝ} (hm : Measurable h) :
    IdentDistrib (fun ω => statistic p t h (fun i => O i ω))
      (fun ω => statistic q t h (fun i => O i ω)) μ μ := by
  let d (c : B) := (slots p c).symm.trans (slots q c)
  let e := Equiv.ofFiberEquiv (f := p.val) (g := q.val) d
  have he (i : I) : q.val (e i) = p.val i := Equiv.ofFiberEquiv_map d i
  let a : Aligned p.val t ≃ Aligned q.val t :=
    (Equiv.embeddingCongr (Equiv.refl _) e).subtypeEquiv fun i => by
      change (∀ j, p.val (i j) = t j) ↔ (∀ j, q.val (e (i j)) = t j)
      simp only [he]
  have reindex (x : I → S) : statistic q t h x = statistic p t h (fun i => x (e i)) := by
    unfold statistic split splitSum
    exact congrArg (· / (↑(∏ j, b (t j) : ℕ) : ℝ)) (Fintype.sum_equiv a _ _ (fun _ => rfl)).symm
  have ms : Measurable (statistic p t h) := by
    unfold statistic split splitSum
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i _
    exact hm.comp (show Measurable (fun x : I → S => fun j => x (i.val j)) from
      .of_eval (fun j => measurable_pi_apply _))
  simp_rw [reindex]
  exact (IdentDistrib.pi (X := O) (Y := fun i => O (e i)) (fun i => hi i (e i)) ho
    (ho.precomp e.injective)).comp ms

/-- For a common kernel the mean is the full data mean and any fixed split
controls the full variance. Only evaluations on distinct tuples need be L². -/
theorem iid_fixed (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (p : Part I b) (t : Fin m ↪ B) (ho : iIndepFun O μ)
    (hi : ∀ i j, IdentDistrib (O i) (O j) μ μ)
    {h : (Fin m → S) → ℝ} (hm : Measurable h)
    (hl : ∀ i : Fin m ↪ I, MemLp (fun ω => h (fun j => O (i j) ω)) 2 μ) :
    (∫ ω, full (fun i : Fin m ↪ I => h (fun j => O (i j) ω)) ∂μ) =
      (∫ ω, statistic p t h (fun i => O i ω) ∂μ) ∧
    variance (fun ω => full (fun i : Fin m ↪ I => h (fun j => O (i j) ω))) μ ≤
      variance (fun ω => statistic p t h (fun i => O i ω)) μ := by
  have : Nonempty (Part I b) := ⟨p⟩
  let X (q : Part I b) (ω : Ω) := statistic q t h (fun i => O i ω)
  let f (i : Fin m ↪ I) (ω : Ω) := h (fun j => O (i j) ω)
  have law (q : Part I b) : IdentDistrib (X q) (X p) μ μ := split_law q p t ho hi hm
  constructor
  · simp_rw [← normalized hb hs t]
    change (∫ ω, avg (fun q => X q ω) ∂μ) = ∫ ω, X p ω ∂μ
    rw [integral_avg (X := X) (fun q => (lp_split (f := f) hl q t).integrable (by norm_num))]
    simp_rw [fun q => (law q).integral_eq, avg_const]
  · apply (variance_bound hb hs t (f := f) hl).trans
    change avg (fun q => variance (X q) μ) ≤ variance (X p) μ
    simp_rw [fun q => (law q).variance_eq, avg_const]
    exact le_rfl

def partAvg (g : Part I b → ℝ) := avg g

omit [Fintype B] in
theorem aligned_nat (p : Part I b) (t : Fin m ↪ B) :
    Nat.card (Aligned p.val t) = ∏ j, b (t j) :=
  Nat.card_eq_fintype_card.trans (aligned_card p t)

namespace Test

/-- Zero-based block labels. The middle singleton is unused. -/
def sizes : Fin 3 → ℕ := ![2, 1, 3]

def reversed : Fin 2 ↪ Fin 3 :=
  ⟨![2, 0], by intro x y; fin_cases x <;> fin_cases y <;> decide⟩

theorem reversed_test (f : (Fin 2 ↪ Fin 6) → ℝ) :
    Nonempty (Part (Fin 6) sizes) ∧
    (∀ p : Part (Fin 6) sizes, Nat.card (Aligned p.val reversed) = 6) ∧
    partAvg (fun p : Part (Fin 6) sizes =>
      splitSum p reversed f / 6) = orderedSum f / 30 := by
  have hs : ∑ c, sizes c = Fintype.card (Fin 6) := by decide
  have hb : ∀ c, 0 < sizes c := by decide
  have hd : ∏ j, sizes (reversed j) = 6 := by decide
  have hn : Fintype.card (Fin 2 ↪ Fin 6) = 30 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    decide
  refine ⟨available hs, fun p => (aligned_nat p reversed).trans hd, ?_⟩
  simpa only [partAvg, split, hd, full, hn, Nat.cast_ofNat] using normalized hb hs reversed f

end Test
end SomeBounds.Decoupling.FixedPartition
