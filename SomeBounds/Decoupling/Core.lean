import SomeBounds.Decoupling.Ordered
import SomeBounds.Decoupling.PartitionChoice
import SomeBounds.Decoupling.FixedPartition
import SomeBounds.Decoupling.ConvexDecoupling

/-!
# Canonical core definitions and bridges for decoupling

This module exposes the small shared vocabulary of the decoupling library in the
notation a statistician writes:

- `orderedSum f` — sum over ordered `m`-tuples of distinct labels `Fin m ↪ I`.
- `uStat h x` / `uStatAvg f` / `uStatAvgOf h x` — unnormalized and normalized
  ordered U-statistics.
- `decoupledSum h y` and `copyLaw P m` — decoupled U-sum using an independent
  copy of the sample in each slot.
- `IsSlotCentered Q f` / `IsCanonical P h` — slotwise zero-mean (canonical)
  kernels.
- `IsArgSymmetric h` / `IsSimultaneouslySymmetric h` — argument symmetry and
  joint label–argument permutation symmetry.
- Order-2 off-diagonal bridges connecting `∑ t, ∑ s, if t ≠ s then ... else 0`
  directly to `orderedSum`, `uStat`, `decoupledSum`, and `convexDecoupling_canonical`.
-/

open MeasureTheory Finset
open scoped Classical ENNReal

noncomputable section

namespace SomeBounds.Decoupling

variable {I S E : Type*}

/-! ## Core U-statistic and decoupled-sum notation -/

/-- Unnormalized ordered U-statistic sum `∑_{i : Fin m ↪ I} h_i(x_{i₁}, …, x_{iₘ})`. -/
def uStat [Fintype I] [AddCommMonoid E] {m : ℕ}
    (h : (Fin m ↪ I) → (Fin m → S) → E) (x : I → S) : E :=
  orderedSum fun i => h i (fun j => x (i j))

/-- Normalized ordered U-statistic average `(n^{\underline m})⁻¹ ∑_{i : Fin m ↪ I} f(i)`. -/
abbrev uStatAvg [Fintype I] {m : ℕ} (f : (Fin m ↪ I) → ℝ) : ℝ :=
  FixedPartition.full f

/-- Normalized ordered U-statistic for a common index-independent kernel `h`. -/
def uStatAvgOf [Fintype I] {m : ℕ} (h : (Fin m → S) → ℝ) (x : I → S) : ℝ :=
  FixedPartition.full (fun i : Fin m ↪ I => h (x ∘ i))

/-- Decoupled ordered U-sum where slot `j` reads independent copy `j` of the sample. -/
def decoupledSum [Fintype I] [AddCommMonoid E] {m : ℕ}
    (h : (Fin m ↪ I) → (Fin m → S) → E) (y : I → Fin m → S) : E :=
  orderedSum fun i => h i (fun j => y (i j) j)

/-- Independent-copy product law: row `a` has `m` i.i.d. copies drawn from `P a`. -/
abbrev copyLaw [Fintype I] [MeasurableSpace S] (P : I → Measure S) (m : ℕ) :
    Measure (I → Fin m → S) :=
  Measure.pi (fun a => Measure.pi fun _ : Fin m => P a)

theorem uStat_eq_coupled [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (h : (Fin m ↪ I) → (Fin m → S) → E) (x : I → S) :
    uStat h x = coupled h x := rfl

theorem decoupledSum_eq_decoupled [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (h : (Fin m ↪ I) → (Fin m → S) → E) (y : I → Fin m → S) :
    decoupledSum h y = decoupled h y := rfl

/-! ## Kernel centering and symmetry predicates -/

/-- A kernel of order `n + 1` is slot-centered under `Q` if integrating out any
single coordinate gives zero almost everywhere in the remaining coordinates. -/
abbrev IsSlotCentered [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (Q : Fin (n + 1) → Measure S) (f : (Fin (n + 1) → S) → E) : Prop :=
  SlotZero Q f

/-- A tuple-dependent kernel family `h` is canonical under observation laws `P` if
each `h i` is slot-centered under the marginal laws `j ↦ P (i j)`. -/
def IsCanonical [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (P : I → Measure S) (h : (Fin (n + 1) ↪ I) → (Fin (n + 1) → S) → E) : Prop :=
  ∀ i : Fin (n + 1) ↪ I, IsSlotCentered (fun j => P (i j)) (h i)

/-- Argument permutation symmetry for an index-independent kernel `h : (Fin m → S) → E`. -/
def IsArgSymmetric {m : ℕ} (h : (Fin m → S) → E) : Prop :=
  ∀ (x : Fin m → S) (p : Equiv.Perm (Fin m)), h (x ∘ p) = h x

/-- Simultaneous permutation symmetry of observation labels and kernel arguments. -/
abbrev IsSimultaneouslySymmetric {m : ℕ}
    (h : (Fin m ↪ I) → (Fin m → S) → E) : Prop :=
  SimultaneousSymmetry h

/-- Any common argument-symmetric kernel automatically has simultaneous label–argument symmetry. -/
theorem IsArgSymmetric.simultaneous {m : ℕ} {h : (Fin m → S) → E}
    (hs : IsArgSymmetric h) :
    IsSimultaneouslySymmetric (fun _ : Fin m ↪ I => h) :=
  fun _ x p => hs x p

/-! ## Order-2 off-diagonal bridges -/

/-- Construct the ordered distinct pair embedding `![t, s] : Fin 2 ↪ I` when `t ≠ s`. -/
def pairEmb {t s : I} (h : t ≠ s) : Fin 2 ↪ I :=
  ⟨![t, s], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

/-- Equivalence between `Fin 2 ↪ I` and off-diagonal pairs `{p : I × I // p.1 ≠ p.2}`. -/
def fin2EmbEquivOffDiag : (Fin 2 ↪ I) ≃ {p : I × I // p.1 ≠ p.2} where
  toFun i := ⟨(i 0, i 1), fun h => by have := i.injective h; norm_num at this⟩
  invFun p := pairEmb p.2
  left_inv i := by
    ext j
    fin_cases j <;> rfl
  right_inv p := by
    ext <;> rfl

/-- Order-2 `orderedSum` equals the standard off-diagonal double sum `∑_{t ≠ s}`. -/
theorem orderedSum_fin2_eq_offDiag [Fintype I] [AddCommMonoid E]
    (g : I → I → E) :
    orderedSum (fun i : Fin 2 ↪ I => g (i 0) (i 1)) =
      ∑ t : I, ∑ s : I, if t ≠ s then g t s else 0 := by
  unfold orderedSum
  have heq :
      (∑ i : Fin 2 ↪ I, g (i 0) (i 1)) =
        ∑ p : {p : I × I // p.1 ≠ p.2}, g p.1.1 p.1.2 :=
    Fintype.sum_equiv fin2EmbEquivOffDiag
      (fun i : Fin 2 ↪ I => g (i 0) (i 1))
      (fun p : {p : I × I // p.1 ≠ p.2} => g p.1.1 p.1.2)
      (fun _ => rfl)
  rw [heq, ← Finset.sum_subtype (Finset.univ.filter fun p : I × I => p.1 ≠ p.2)
    (fun p => by simp) (fun p => g p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]

/-- Order-2 `uStat` for a binary kernel `k t s x y` equals the off-diagonal sum. -/
theorem uStat_fin2_eq_offDiag [Fintype I] [AddCommMonoid E]
    (k : I → I → S → S → E) (x : I → S) :
    uStat (fun i : Fin 2 ↪ I => fun z : Fin 2 → S => k (i 0) (i 1) (z 0) (z 1)) x =
      ∑ t : I, ∑ s : I, if t ≠ s then k t s (x t) (x s) else 0 :=
  orderedSum_fin2_eq_offDiag (fun t s => k t s (x t) (x s))

/-- Order-2 `decoupledSum` for a binary kernel `k t s x y` equals the off-diagonal sum
on independent copies `(y t 0, y s 1)`. -/
theorem decoupledSum_fin2_eq_offDiag [Fintype I] [AddCommMonoid E]
    (k : I → I → S → S → E) (y : I → Fin 2 → S) :
    decoupledSum (fun i : Fin 2 ↪ I => fun z : Fin 2 → S => k (i 0) (i 1) (z 0) (z 1)) y =
      ∑ t : I, ∑ s : I, if t ≠ s then k t s (y t 0) (y s 1) else 0 :=
  orderedSum_fin2_eq_offDiag (fun t s => k t s (y t 0) (y s 1))

/-- Order-2 slot centering reduces to zero mean in each argument separately. -/
theorem isSlotCentered_fin2_of_mean_zero [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Fin 2 → Measure S} {k : S → S → E}
    (h0 : ∀ y : S, (∫ x, k x y ∂Q 0) = 0)
    (h1 : ∀ x : S, (∫ y, k x y ∂Q 1) = 0) :
    IsSlotCentered Q (fun z : Fin 2 → S => k (z 0) (z 1)) := by
  intro j
  fin_cases j
  · refine Filter.Eventually.of_forall fun y => ?_
    change (∫ t : S, k ((0 : Fin 2).insertNth (α := fun _ => S) t y 0)
        ((0 : Fin 2).insertNth (α := fun _ => S) t y 1) ∂Q 0) = 0
    have hfun : (fun t : S => k ((0 : Fin 2).insertNth (α := fun _ => S) t y 0)
          ((0 : Fin 2).insertNth (α := fun _ => S) t y 1)) =
        fun t : S => k t (y 0) := by
      funext t
      have ha : (0 : Fin 2).insertNth (α := fun _ => S) t y 0 = t :=
        Fin.insertNth_apply_same (α := fun _ => S) (0 : Fin 2) t y
      have hb : (0 : Fin 2).insertNth (α := fun _ => S) t y 1 = y 0 := by
        rw [show (1 : Fin 2) = (0 : Fin 2).succAbove (0 : Fin 1) by decide]
        exact Fin.insertNth_apply_succAbove (α := fun _ => S) (0 : Fin 2) t y (0 : Fin 1)
      rw [ha, hb]
    rw [hfun]
    exact h0 (y 0)
  · refine Filter.Eventually.of_forall fun y => ?_
    change (∫ t : S, k ((1 : Fin 2).insertNth (α := fun _ => S) t y 0)
        ((1 : Fin 2).insertNth (α := fun _ => S) t y 1) ∂Q 1) = 0
    have hfun : (fun t : S => k ((1 : Fin 2).insertNth (α := fun _ => S) t y 0)
          ((1 : Fin 2).insertNth (α := fun _ => S) t y 1)) =
        fun t : S => k (y 0) t := by
      funext t
      have ha : (1 : Fin 2).insertNth (α := fun _ => S) t y 0 = y 0 := by
        rw [show (0 : Fin 2) = (1 : Fin 2).succAbove (0 : Fin 1) by decide]
        exact Fin.insertNth_apply_succAbove (α := fun _ => S) (1 : Fin 2) t y (0 : Fin 1)
      have hb : (1 : Fin 2).insertNth (α := fun _ => S) t y 1 = t :=
        Fin.insertNth_apply_same (α := fun _ => S) (1 : Fin 2) t y
      rw [ha, hb]
    rw [hfun]
    exact h1 (y 0)

/-- Direct order-2 canonical convex decoupling for an off-diagonal double sum
`∑_{t ≠ s} k t s (X t) (X s)` with constant `2² = 4`. -/
theorem convexDecoupling_offDiag_canonical [Fintype I] [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (P : I → Measure S) [∀ a, IsProbabilityMeasure (P a)]
    (k : I → I → S → S → E)
    (hm_k : ∀ t s, t ≠ s → Measurable (fun p : S × S => k t s p.1 p.2))
    (hi_k : ∀ t s, t ≠ s → Integrable (fun z : Fin 2 → S => k t s (z 0) (z 1))
      (Measure.pi ![P t, P s]))
    (h0 : ∀ t s, t ≠ s → ∀ y : S, (∫ x, k t s x y ∂P t) = 0)
    (h1 : ∀ t s, t ≠ s → ∀ x : S, (∫ y, k t s x y ∂P s) = 0)
    {Φ : ℝ → ℝ} (hp : ∀ x, 0 ≤ x → 0 ≤ Φ x) (hmono : MonotoneOn Φ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) Φ) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖∑ t : I, ∑ s : I, if t ≠ s then k t s (x t) (x s) else 0‖)
        ∂Measure.pi P) ≤
      ∫⁻ y, ENNReal.ofReal (Φ (4 * ‖∑ t : I, ∑ s : I, if t ≠ s then k t s (y t 0) (y s 1) else 0‖))
        ∂copyLaw P 2 := by
  let f : (Fin 2 ↪ I) → (Fin 2 → S) → E := fun i z => k (i 0) (i 1) (z 0) (z 1)
  have hne (i : Fin 2 ↪ I) : i 0 ≠ i 1 := fun h => by
    have := i.injective h; norm_num at this
  have hpi (i : Fin 2 ↪ I) : (fun j : Fin 2 => P (i j)) = ![P (i 0), P (i 1)] := by
    funext j; fin_cases j <;> rfl
  have hpair : Measurable (fun z : Fin 2 → S => (z 0, z 1)) :=
    (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
  have hf_m (i : Fin 2 ↪ I) : Measurable (f i) :=
    (hm_k (i 0) (i 1) (hne i)).comp hpair
  have hf_i (i : Fin 2 ↪ I) : Integrable (f i) (Measure.pi fun j => P (i j)) := by
    rw [hpi i]; exact hi_k (i 0) (i 1) (hne i)
  have hf_z (i : Fin 2 ↪ I) : IsSlotCentered (fun j => P (i j)) (f i) :=
    isSlotCentered_fin2_of_mean_zero (h0 (i 0) (i 1) (hne i)) (h1 (i 0) (i 1) (hne i))
  have hmain := convexDecoupling_canonical (n := 1) P hp hmono hconv f hf_m hf_i hf_z
  have h4 : (((1 + 1 : ℕ) : ℝ) ^ (1 + 1)) = 4 := by norm_num
  rw [h4] at hmain
  have hU (x : I → S) : coupled f x = ∑ t : I, ∑ s : I, if t ≠ s then k t s (x t) (x s) else 0 :=
    uStat_fin2_eq_offDiag k x
  have hD (y : I → Fin 2 → S) :
      decoupled f y = ∑ t : I, ∑ s : I, if t ≠ s then k t s (y t 0) (y s 1) else 0 :=
    decoupledSum_fin2_eq_offDiag k y
  simpa only [hU, hD] using hmain

end SomeBounds.Decoupling
